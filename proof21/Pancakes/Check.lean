import Pancakes.Branch
namespace Pancakes
open List Tok
variable {n a b i j k w z B x y : Nat} {p q r : Row} {P : Guard}
    {f : Env} {t : Tok} {ts us vs : View} {e : Edges}

/-- Coarsen a view by replacing a group of exposed pieces by a single gap. -/
def hide : List Nat → View → View
| [], ts => ts
| 0::cs, [] => hide cs []
| 0::cs, t::ts => t :: hide cs ts
| (k+1)::cs, ts => gap :: hide cs (ts.drop k)

theorem hideFit (cmd : List Nat) (fit : Fits n f anyVal ts p w) (nd : p.Nodup) :
    ∃ j, Fits n f anyVal (hide cmd ts) p j ∧ weight (hide cmd ts)+j ≤ weight ts+w := by
  induction cmd generalizing p w ts with
  | nil => exact ⟨_,fit,Nat.le_refl _⟩
  | cons c cs ih =>
    cases c with
    | zero =>
      cases ts with
      | nil => exact ih fit nd
      | cons t ts =>
        obtain ⟨a,b,i,j,rfl,rfl,part,tail⟩ := fit.uncons
        obtain ⟨v,h,le⟩ := ih tail (nodup_append.mp nd).2.1
        exact ⟨_,.cons part h,by simp [hide]; omega⟩
    | succ k =>
      obtain ⟨a,b,i,j,ep,ew,lft,rgt⟩ := fit.cut k
      rw [ep] at nd ⊢
      obtain ⟨n1,n2,_⟩ := nodup_append.mp nd
      obtain ⟨u,h,le⟩ := lft.stack n1
      obtain ⟨v,g,lt⟩ := ih rgt n2
      have eq := weight_app (ts.take k) (ts.drop k)
      rw [take_append_drop] at eq
      exact ⟨_,.cons (.hole h (by simp [anyVal])) g,by simp [hide]; omega⟩

theorem hideSound {cmd : List Nat} (ok : Covered B ⟨hide cmd ts,e,z⟩) :
    Covered B ⟨ts,e,z⟩ := by
  intro n f p w he fit pm ih
  change Below n B (weight ts+w) at ih
  obtain ⟨v,hv,le⟩ := hideFit cmd fit (pm.nodup_iff.mpr nodup_range)
  have ih' : Below n B (weight (hide cmd ts)+v) :=
    fun u hu => ih u (Nat.lt_of_lt_of_le hu le)
  obtain ⟨k,g,b⟩ := ok n f p v he hv pm ih'
  change 13*k ≤ weight (hide cmd ts)+v+B at b
  exact ⟨k,g,Nat.le_trans b (Nat.add_le_add_right le _)⟩

inductive Op
| pay (cmd : List Nat)
| empty
| peek (i : Nat) (bot : Bool)
| ask (cmd last : List Nat)
| project (cmd : List Nat)
deriving Repr

/-- All branch answers are derived here. The data provide no list of
permitted answers and no pruning flags. -/
def expand (B : Nat) (s : State) (op : Op) : Option (List State) :=
  let ts := s.ts
  let e := s.e
  let z := s.z
  match op with
  | .pay cmd => if paid ts e cmd then some [] else none
  | .empty => if ts.isEmpty then some [] else none
  | .project cmd => some [⟨hide cmd ts,e,z⟩]
  | .peek i bot =>
    match ts.drop i with
    | gap::us =>
      if small ts z && old e z then some (inspected (ts.take i) us e z bot) else none
    | _ => none
  | .ask cmd last =>
    match execute e ts cmd with
    | some (run x b :: us,_) =>
      if small ts z && old e z && (ports ts).contains x && decide (x < z) &&
          (!onlyGaps us || closing B ts ((x,b)::e) last) then some (choices ts e z x us) else none
    | _ => none

theorem expandSound {s : State} {op : Op} {kids : List State}
    (ok : expand B s op = some kids) (next : ∀ t ∈ kids, Covered B t) : Covered B s := by
  obtain ⟨ts,e,z⟩ := s
  cases op with
  | pay cmd =>
    simp [expand] at ok
    intro n f p w he fit pm ih
    exact paidSound ok.1 he fit pm ih
  | empty =>
    simp [expand] at ok
    obtain ⟨rfl,_⟩ := ok
    intro n f p w he fit pm ih
    change Fits n f anyVal [] p w at fit
    cases fit
    have hn := pm.symm.eq_nil
    unfold Won; rw [hn]
    exact ⟨0,.done _,Nat.zero_le _⟩
  | project cmd =>
    simp [expand] at ok
    subst kids
    exact hideSound (cmd:=cmd) (next _ (by simp))
  | peek i bot =>
    simp only [expand] at ok
    split at ok
    · rename_i us hu
      split at ok
      · rename_i h
        have eq := take_append_drop i ts
        rw [hu] at eq
        cases ok
        rw [← eq]
        rw [Bool.and_eq_true] at h; obtain ⟨m,o⟩ := h
        exact inspectSound bot (by rw [eq];exact m) o next
      · contradiction
    · contradiction
  | ask cmd last =>
    simp only [expand] at ok
    split at ok
    · rename_i a b us k h
      split at ok
      · rename_i test
        cases ok
        simp only [Bool.and_eq_true,contains_iff_mem,decide_eq_true_eq,
          Bool.or_eq_true,Bool.not_eq_true'] at test
        obtain ⟨⟨⟨⟨m,o⟩,hx⟩,xz⟩,en⟩ := test
        apply askSound (last:=last) m o h hx xz _ next
        intro t
        exact en.resolve_left (by simp [t])
      · contradiction
    · contradiction

/-- A proof graph is just a supply of operations and child pointers. -/
abbrev Program := Nat → Op × List Nat

def check (B : Nat) (prog : Program) : Nat → State → Nat → Bool
| 0, _, _ => false
| d+1, s, pc =>
  let (op,ids) := prog pc
  match expand B s op with
  | none => false
  | some kids => kids.length == ids.length &&
      (kids.zip ids).all (fun (t,i) => check B prog d t i)

theorem zipAll {xs : List State} {ys : List Nat} {R : State → Nat → Bool}
    (eq : xs.length = ys.length) (ok : (xs.zip ys).all (fun (t,i) => R t i))
    (t : State) (ht : t ∈ xs) : ∃ i, R t i := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => simp at eq
    | cons b ys =>
      simp only [zip_cons_cons,all_cons,Bool.and_eq_true] at ok
      rcases mem_cons.mp ht with rfl|h
      · exact ⟨b,ok.1⟩
      · exact ih (by simpa using eq) ok.2 h

theorem checkSound {prog : Program} {s : State} {d pc : Nat} (ok : check B prog d s pc) :
    Covered B s := by
  induction d generalizing s pc with
  | zero => contradiction
  | succ d ih =>
    rw [check] at ok
    generalize hp : prog pc = reply at ok
    obtain ⟨op,ids⟩ := reply
    dsimp only at ok
    split at ok
    · contradiction
    · rename_i kids ex
      rw [Bool.and_eq_true] at ok; obtain ⟨len,good⟩ := ok
      apply expandSound ex
      intro t ht
      obtain ⟨i,hi⟩ := zipAll (R:=check B prog d) (eq_of_beq len) good t ht
      exact ih hi

def root : State := ⟨[gap],[],0⟩

theorem universal {prog : Program} {d pc : Nat} (ok : check B prog d root pc)
    (pm : p.Perm (range n)) (st : Stack n p w) : Won n B p w := by
  induction w using Nat.strongRecOn generalizing p with
  | ind w ih =>
    have cv := checkSound ok
    have h : Fits n (fun _ => 0) anyVal [gap] p w :=
      (Piece.hole st (by simp [anyVal])).fit
    have less : Below n B w := fun u hu p hp hs => ih u hu hp hs
    simpa [root] using cv n (fun _ => 0) p w (by simp [root,Holds]) h pm
      (by simpa [root] using less)

theorem fromCertificate {prog : Program} {d pc : Nat} (ok : check B prog d root pc)
    (pm : p.Perm (range n)) :
    ∃ k, Flips p (range n) k ∧ k ≤ (21*n+B)/13 := by
  obtain ⟨k,g,b⟩ := universal ok pm (Stack.start n p)
  have len := pm.length_eq
  rw [length_range] at len
  exact ⟨k,g,by omega⟩
end Pancakes
