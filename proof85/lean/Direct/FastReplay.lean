import Direct.Shortcuts

/-!
A checker for the existing selector. A tree stores one label per node, a
subtree length and one reversal bit. Splitting at a rank and rejoining with
the left part reversed implements a prefix flip. The priority only affects
tree shape. If a depth budget runs out, perform one list flip and rebuild.

The last theorem identifies the new answer with the original function for
every input and every list of proposals, including rejected requests.
-/
namespace Pancakes.Direct.FastReplay
open List

inductive Tree where
  | empty
  | node (len : Nat) (key : UInt64) (turn : Bool) (left : Tree) (x : Nat) (right : Tree)

@[inline] def Tree.size : Tree → Nat
  | .empty => 0
  | .node n .. => n

def Tree.values : Tree → Row
  | .empty => []
  | .node _ _ back l x r =>
    let p := l.values ++ x :: r.values
    if back then p.reverse else p

def Tree.Good : Tree → Prop
  | .empty => True
  | .node n _ _ l _ r => l.Good ∧ r.Good ∧ n = l.size + 1 + r.size

@[inline] def Tree.turn : Tree → Tree
  | .empty => .empty
  | .node n w b l x r => .node n w (!b) l x r

@[inline] def fork (w : UInt64) (l : Tree) (x : Nat) (r : Tree) : Tree :=
  .node (l.size+1+r.size) w false l x r

@[simp] theorem turn_values (t : Tree) : t.turn.values = t.values.reverse := by
  cases t with
  | empty => rfl
  | node _ _ b _ _ _ => cases b <;> simp [Tree.turn, Tree.values]

@[simp] theorem turn_good (t : Tree) : t.turn.Good ↔ t.Good := by
  cases t <;> simp [Tree.turn, Tree.Good]

@[simp] theorem fork_values (w : UInt64) (l : Tree) (x : Nat) (r : Tree) :
    (fork w l x r).values = l.values ++ x :: r.values := rfl

@[simp] theorem fork_good (w : UInt64) (l : Tree) (x : Nat) (r : Tree) :
    (fork w l x r).Good ↔ l.Good ∧ r.Good := by
  simp [fork, Tree.Good]

theorem length {t : Tree} (h : t.Good) : t.values.length = t.size := by
  induction t with
  | empty => rfl
  | node n w b l x r il ir =>
    obtain ⟨hl,hr,rfl⟩ := h
    cases b <;> simp [Tree.values, Tree.size, il hl, ir hr] <;> omega

structure Parts where
  w : UInt64
  l : Tree
  x : Nat
  r : Tree

@[inline] def view : Tree → Option Parts
  | .empty => none
  | .node _ w false l x r => some ⟨w,l,x,r⟩
  | .node _ w true l x r => some ⟨w,r.turn,x,l.turn⟩

theorem empty_of_view {t : Tree} (h : view t = none) : t = .empty := by
  cases t with
  | empty => rfl
  | node _ _ b _ _ _ => cases b <;> simp [view] at h

theorem parts {t : Tree} {d : Parts} (ht : t.Good) (hd : view t = some d) :
    d.l.Good ∧ d.r.Good ∧ t.values = d.l.values ++ d.x :: d.r.values := by
  cases t with
  | empty => simp [view] at hd
  | node n w b l x r =>
    obtain ⟨hl,hr,_⟩ := ht
    cases b <;> simp [view] at hd <;> subst d <;> simp [hl,hr,Tree.values]

/-- Inspect priorities before propagating a reversal. Only the root we
descend into needs to expose its children. -/
@[inline] def chooseLeft : Tree → Tree → Bool
  | .empty, _ => true
  | _, .empty => false
  | .node _ i .., .node _ j .. => decide (i ≤ j)

def glue : Nat → Tree → Tree → Option Tree
  | 0, _, _ => none
  | f+1, a, b =>
    if chooseLeft a b then
      match view a with
      | none => some b
      | some u => (glue f u.r b).map (fork u.w u.l u.x)
    else
      match view b with
      | none => some a
      | some v => (glue f a v.l).map (fun c => fork v.w c v.x v.r)

private theorem glue_step (f : Nat) (a b : Tree) :
    glue (f+1) a b =
    match view a, view b with
    | none, _ => some b
    | _, none => some a
    | some u, some v =>
      if u.w ≤ v.w then (glue f u.r b).map (fork u.w u.l u.x)
      else (glue f a v.l).map (fun c => fork v.w c v.x v.r) := by
  rw [glue]
  cases a with
  | empty => rfl
  | node n w back l x r =>
    cases b with
    | empty => cases back <;> rfl
    | node m z flip u y v =>
      cases back <;> cases flip <;> simp only [chooseLeft,view,decide_eq_true_eq]
      all_goals split <;> rfl

theorem glue_ok {f : Nat} {a b t : Tree} (ha : a.Good) (hb : b.Good)
    (h : glue f a b = some t) : t.Good ∧ t.values = a.values ++ b.values := by
  induction f generalizing a b t with
  | zero => simp [glue] at h
  | succ f ih =>
    rw [glue_step] at h
    cases ea : view a with
    | none =>
      obtain rfl := empty_of_view ea
      simp [view] at h
      subst t
      exact ⟨hb,rfl⟩
    | some u =>
      cases eb : view b with
      | none =>
        obtain rfl := empty_of_view eb
        simp only [ea,eb,Option.some.injEq] at h
        subst t
        exact ⟨ha,by simp [Tree.values]⟩
      | some v =>
        obtain ⟨ul,ur,du⟩ := parts ha ea
        obtain ⟨vl,vr,dv⟩ := parts hb eb
        simp only [ea,eb] at h
        split at h
        · obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨gc,wc⟩ := ih ur hb hc
          simp [ul,gc,du,wc]
        · obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨gc,wc⟩ := ih ha vl hc
          simp [vr,gc,dv,wc]

def splitAt : Nat → Tree → Nat → Option (Tree × Tree)
  | 0, _, _ => none
  | f+1, t, k =>
    if k = 0 then some (.empty,t) else if t.size ≤ k then some (t,.empty) else
    match view t with
    | none => some (.empty, .empty)
    | some v =>
      if k ≤ v.l.size then
        (splitAt f v.l k).map fun (a,b) => (a, fork v.w b v.x v.r)
      else
        (splitAt f v.r (k - v.l.size - 1)).map fun (a,b) => (fork v.w v.l v.x a, b)

theorem split_ok {f k : Nat} {t a b : Tree} (ht : t.Good)
    (h : splitAt f t k = some (a,b)) :
    a.Good ∧ b.Good ∧ a.values = t.values.take k ∧ b.values = t.values.drop k := by
  induction f generalizing k t a b with
  | zero => simp [splitAt] at h
  | succ f ih =>
    rw [splitAt] at h
    split at h
    · rename_i eq
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [ht,eq,Tree.Good,Tree.values]
    split at h
    · rename_i le
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have enough : t.values.length ≤ k := by rw [length ht]; exact le
      simp [ht,Tree.Good,Tree.values,take_of_length_le enough,drop_eq_nil_of_le enough]
    cases e : view t with
    | none =>
      obtain rfl := empty_of_view e
      simp [view] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [Tree.Good,Tree.values]
    | some v =>
      obtain ⟨vl,vr,w⟩ := parts ht e
      simp only [e] at h
      have len := length vl
      split at h
      · rename_i le
        obtain ⟨⟨c,d⟩,hd,hcd⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨gc,gd,vc,vd⟩ := ih vl hd
        simp only [Prod.mk.injEq] at hcd
        obtain ⟨rfl,rfl⟩ := hcd
        have lk : k ≤ v.l.values.length := by omega
        simp only [w,take_append_of_le_length lk,drop_append_of_le_length lk]
        simp [gc,gd,vr,vc,vd]
      · rename_i gt
        obtain ⟨⟨c,d⟩,hd,hcd⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨gc,gd,vc,vd⟩ := ih vr hd
        simp only [Prod.mk.injEq] at hcd
        obtain ⟨rfl,rfl⟩ := hcd
        let i := k - v.l.size - 1
        have hk : k = v.l.values.length + (i+1) := by unfold i; omega
        have tk : t.values.take k = v.l.values ++ v.x :: v.r.values.take i := by
          rw [w,hk,take_length_add_append]
          rfl
        have dr : t.values.drop k = v.r.values.drop i := by
          rw [w,hk,drop_length_add_append]
          rfl
        simp [gc,gd,vl,vc,vd,tk,dr,i]

/-- Deterministic priorities come from input positions. No distributional
assumption about them enters the correctness proof. -/
@[inline] def priority (i : Nat) : UInt64 :=
  let x := i.toUInt64 + 0x9e3779b97f4a7c15
  let y := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (y ^^^ (y >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/- Build the same kind of priority tree in one pass. Keep just the open
right spine on a stack. A frame moves from the stack into the tree once. -/
inductive Spine where
  | start
  | more (w : UInt64) (l : Tree) (x : Nat) (prev : Spine)

def Spine.Good : Spine → Prop
  | .start => True
  | .more _ l _ p => l.Good ∧ p.Good

def Spine.values : Spine → Row
  | .start => []
  | .more _ l x p => p.values ++ l.values ++ [x]

def drain : Spine → Tree → Tree
  | .start, t => t
  | .more w l x p, t => drain p (fork w l x t)

theorem drain_ok {s : Spine} {t : Tree} (hs : s.Good) (ht : t.Good) :
    (drain s t).Good ∧ (drain s t).values = s.values ++ t.values := by
  induction s generalizing t with
  | start => simp [drain,ht,Spine.values]
  | more w l x p ih =>
    obtain ⟨hl,hp⟩ := hs
    have d := ih (t:=fork w l x t) hp (by simp [ht,hl])
    simpa [drain,Spine.values] using d

def push (w : UInt64) (x : Nat) : Spine → Tree → Spine
  | .start, t => .more w t x .start
  | .more v l y p, t =>
    if v ≤ w then .more w t x (.more v l y p) else push w x p (fork v l y t)

theorem push_ok {s : Spine} {t : Tree} (hs : s.Good) (ht : t.Good) (w : UInt64) (x : Nat) :
    (push w x s t).Good ∧ (push w x s t).values = s.values ++ t.values ++ [x] := by
  induction s generalizing t with
  | start => simp [push,Spine.Good,Spine.values,ht]
  | more v l y p ih =>
    obtain ⟨hl,hp⟩ := hs
    rw [push]
    split
    · simp [Spine.Good,Spine.values,hl,hp,ht]
    · have d := ih (t:=fork v l y t) hp (by simp [ht,hl])
      simpa [Spine.values] using d

def load (s : Spine) (i : Nat) : Row → Tree
  | [] => drain s .empty
  | x :: xs => load (push (priority i) x s .empty) (i+1) xs

theorem load_ok {s : Spine} (hs : s.Good) (i : Nat) (p : Row) :
    (load s i p).Good ∧ (load s i p).values = s.values ++ p := by
  induction p generalizing s i with
  | nil => simpa [load,Tree.values] using drain_ok (t:=.empty) hs (by trivial)
  | cons x p ih =>
    obtain ⟨g,e⟩ := push_ok (t:=.empty) hs (by trivial) (priority i) x
    simpa [load,e,Tree.values] using ih g (i+1)

/-- Flatten without repeated concatenation or intermediate reversals. -/
def collect : Tree → Bool → Row → Row
  | .empty, _, acc => acc
  | .node _ _ b l x r, rev, acc =>
    if rev == b then collect l false (x :: collect r false acc)
    else collect r true (x :: collect l true acc)

theorem collect_ok (t : Tree) (rev : Bool) (acc : Row) :
    collect t rev acc = (if rev then t.values.reverse else t.values) ++ acc := by
  induction t generalizing rev acc with
  | empty => simp [collect,Tree.values]
  | node n w b l x r il ir =>
    cases rev <;> cases b <;> simp [collect,il,ir,Tree.values]

@[inline] def step (t : Tree) (k : Nat) : Option Tree :=
  if k == t.size then some t.turn
  else
    match splitAt 96 t k with
    | none => none
    | some (a,b) => glue 96 a.turn b

theorem step_ok {k : Nat} {t u : Tree} (ht : t.Good) (h : step t k = some u) :
    u.Good ∧ u.values = flip t.values k := by
  unfold step at h
  split at h
  · rename_i eq
    have e : k = t.values.length := by simpa [length ht] using eq_of_beq eq
    simp only [Option.some.injEq] at h
    subst u
    simp [ht, flip, e]
  · split at h
    · contradiction
    · rename_i a b hab
      obtain ⟨ga,gb,va,vb⟩ := split_ok ht hab
      obtain ⟨gu,vu⟩ := glue_ok (turn_good a |>.mpr ga) gb h
      exact ⟨gu, by simp [vu,va,vb,flip]⟩

def walk : Tree → Row → Tree
  | t, [] => t
  | t, k :: ks =>
    match step t k with
    | some u => walk u ks
    | none => walk (load .start 0 (flip (collect t false []) k)) ks

theorem walk_ok (ks : Row) {t : Tree} (ht : t.Good) :
    (walk t ks).values = play t.values ks := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih =>
    rw [walk]
    split
    · rename_i u hu
      obtain ⟨gu,vu⟩ := step_ok ht hu
      rw [ih gu,vu]
      rfl
    · obtain ⟨gl,vl⟩ := load_ok (s:=.start) (by trivial) 0 (flip (collect t false []) k)
      rw [ih gl,vl]
      simp [Spine.values,collect_ok,play]

def replay (p cs : Row) : Row :=
  if p.length < 128 ∨ cs.length ≤ 6 then play p cs
  else collect (walk (load .start 0 p) cs) false []

theorem replay_eq (p cs : Row) : replay p cs = play p cs := by
  unfold replay
  split
  · rfl
  · obtain ⟨gt,vt⟩ := load_ok (s:=.start) (by trivial) 0 p
    simp [collect_ok,walk_ok cs gt,vt,Spine.values]

-- Pass the length as a value. Computing it inside the predicate
-- would traverse the input list once for every proposed flip.
@[noinline] def legal (n : Nat) (cs : Row) : Bool :=
  cs.all (fun k => decide (2 ≤ k ∧ k ≤ n))

theorem legal_iff (n : Nat) (cs : Row) :
    legal n cs = true ↔ ∀ k ∈ cs, 2 ≤ k ∧ k ≤ n := by
  simp [legal]

def select (p : Row) : List Row → Option Row
  | [] => none
  | cs :: words =>
    let best := select p words
    if cs.length ≤ limit p best ∧ legal p.length cs ∧ replay p cs = range p.length
      then some cs else best

theorem select_eq (p : Row) (words : List Row) : select p words = choose p words := by
  induction words with
  | nil => rfl
  | cons cs words ih =>
    simp only [select,choose,ih,replay_eq,legal_iff,Sorts]
    split <;> simp_all

theorem play_perm (p cs : Row) : (play p cs).Perm p := by
  induction cs generalizing p with
  | nil => exact Perm.refl _
  | cons k ks ih =>
    refine (ih (flip p k)).trans ?_
    have h := (reverse_perm (p.take k)).append_right (p.drop k)
    rw [take_append_drop] at h
    exact h

/-- An accepted word already proves that the input is a permutation.
Only run the original input check and solver if no proposal succeeds. -/
def run (p : Row) (words : List Row) : Option Row :=
  match select p words with
  | some cs => some cs
  | none => runWith p []

theorem run_eq (p : Row) (words : List Row) : run p words = runWith p words := by
  unfold run
  rw [select_eq]
  cases h : choose p words with
  | none => simp [runWith,best,h,choose]
  | some cs =>
    have hv : p.Perm (range p.length) := by
      have hh := (play_perm p cs).symm
      rw [(selected h).2] at hh
      exact hh
    obtain ⟨_,hr,_⟩ := run_correct p hv
    have eq : p.mergeSort = range p.length := by
      by_cases good : p.mergeSort = range p.length
      · exact good
      · simp [Pancakes.Direct.run,good] at hr
    simp [runWith,best,h,eq]

-- Both stride templates start at zero. Avoid constructing two full rows
-- just to compare the first label when a large input has an external word.
def hints (q : Row) (words : List Row) : List Row :=
  if words ≠ [] ∧ q.head? ≠ some 0 ∧ 10 < q.length then words else proposals q words

theorem hints_eq (q : Row) (words : List Row) : hints q words = proposals q words := by
  rw [hints]
  split
  · rename_i h
    obtain ⟨nonempty,nz,big⟩ := h
    have diff : ∀ t d, q ≠ Stride.stride (2*Stride.half t) d := by
      intro t d eq
      apply nz
      have head : ∀ l : Row, l.head? = l[0]? := by intro l; cases l <;> rfl
      rw [eq,Stride.stride,head,getElem?_map,
          getElem?_range (by unfold Stride.half;omega)]
      simp
    have ne : q ≠ [0,1,3,4,2] := fun eq => nz (by rw [eq];rfl)
    have no : suggest q = [] := by
      simp [suggest,diff,ne,show ¬ q.length ≤ 10 by omega]
    simp [proposals,no,nonempty]
  · rfl

def fastAnswer (p : Row) (words : List Row := []) : Option Row :=
  run p (hints (active p) words)

theorem fastAnswer_eq (p : Row) (words : List Row) :
    fastAnswer p words = answer p words := by
  rw [fastAnswer,hints_eq,run_eq]; rfl

theorem fastAnswer_correct (p : Row) (valid : p.Perm (range p.length)) (words : List Row) :
    ∃ cs, fastAnswer p words = some cs ∧ cs.length ≤ cap p.length ∧ Sorts p cs ∧
      ∀ alt ∈ words, Sorts p alt → cs.length ≤ alt.length := by
  rw [fastAnswer_eq]
  exact answer_correct p valid words

#print axioms fastAnswer_eq
#print axioms fastAnswer_correct

end Pancakes.Direct.FastReplay
