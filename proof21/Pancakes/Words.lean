import Pancakes.Model
namespace Pancakes
open List Tok

/-- Even instructions flip a prefix. Odd instructions certify an existing join
at a zero-based offset. The latter spend no flips. -/
def execute (e : Edges) (ts : View) : List Nat → Option (View × Nat)
| [] => some (ts,0)
| c :: w =>
  let i := c / 2
  if c % 2 = 0 then
    (execute e (turnV (ts.take i) ++ ts.drop i) w).map (fun r => (r.1, 1+r.2))
  else
    match ts.drop i with
    | run a b :: run d g :: more =>
      if linked e b d then execute e (ts.take i ++ run a g :: more) w else none
    | _ => none

variable {n a b c d i j k l w z : Nat} {p q r : Row} {P : Guard}
    {f : Env} {t : Tok} {ts us : View} {e : Edges}

theorem execSound (cmd : List Nat) (he : Holds n f e) (h : Fits n f P ts p w)
    (ok : execute e ts cmd = some (us,k)) :
    ∃ q, Flips p q k ∧ Fits n f P us q w := by
  induction cmd generalizing ts p k w with
  | nil =>
    simp [execute] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨_,.done _,h⟩
  | cons c cmd ih =>
    obtain ⟨u,v,x,y,ep,ew,lft,rgt⟩ := h.cut (c/2)
    rw [execute] at ok
    split at ok
    · simp only [Option.map_eq_some_iff] at ok
      obtain ⟨⟨t,m⟩,ht,hk⟩ := ok
      simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      obtain ⟨s,h1,h2⟩ := ih (lft.rev.cat rgt) ht
      exact ⟨_,ep.symm ▸ (Flips.turn u v).seq h1,ew.symm ▸ h2⟩
    · split at ok
      · rename_i a b d g more eq
        split at ok
        · rename_i lnk
          rw [eq] at rgt
          obtain ⟨v1,v2,hv,one,l1⟩ := rgt.runcons
          obtain ⟨v3,v4,hv2,two,l2⟩ := l1.runcons
          have merged : Fits n f P (run a g :: more) v y := by
            rw [hv,hv2,← append_assoc]
            simpa using Fits.cons (Piece.named (one.join (he.link lnk) two)) l2
          exact ih (by rw [ep,ew];exact lft.cat merged) ok
        · contradiction
      · contradiction

/-- The induction hypothesis covers any strictly cheaper concrete stack. -/
def Won (n bound : Nat) (p : Row) (W : Nat) :=
  ∃ k, Flips p (range n) k ∧ 13*k ≤ W + bound
def Below (n bound W : Nat) :=
  ∀ u, u < W → ∀ p : Row, p.Perm (range n) → Stack n p u → Won n bound p u

def paid (ts : View) (e : Edges) (cmd : List Nat) : Bool :=
  match execute e ts cmd with
  | some (us,k) => weight us < weight ts && weight us + 13*k ≤ weight ts
  | none => false

theorem paidSound {B : Nat} {cmd : List Nat} (ok : paid ts e cmd)
    (he : Holds n f e) (h : Fits n f P ts p w) (pm : p.Perm (range n))
    (ih : Below n B (weight ts+w)) : Won n B p (weight ts+w) := by
  unfold paid at ok
  split at ok
  · rename_i us k hu
    simp at ok
    obtain ⟨q,g,hs⟩ := execSound cmd he h hu
    have pq := g.perm.symm.trans pm
    obtain ⟨u,st,le⟩ := hs.stack (pq.nodup_iff.mpr nodup_range)
    obtain ⟨l,fl,bl⟩ := ih u (by omega) q pq st
    exact ⟨_,g.seq fl,by omega⟩
  · contradiction

def onlyGaps (ts : View) := ts.all (fun t => t == gap)
theorem Fits.only (h : Fits n f P ts p w) (hp : p = []) : onlyGaps ts ∧ w = 0 := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    obtain ⟨ep,eq⟩ := append_eq_nil_iff.mp hp
    obtain ⟨g,i⟩ := ih eq
    cases a with
    | hole h _ => exact ⟨by simpa [onlyGaps] using g,by rw [h.zero ep,i]⟩
    | named h => obtain ⟨_,hp⟩ := h.front; simp [hp] at ep

def strip (ts : View) : View := ts.filter (fun t => t != gap)
theorem Fits.stripZero (h : Fits n f P ts p w) (hw : w = 0) : Fits n f P (strip ts) p 0 := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    rw [Nat.add_eq_zero_iff] at hw
    cases a with
    | hole h _ => simpa [strip,h.empty hw.1] using ih hw.2
    | named h => simpa [strip] using Fits.cons (Piece.named h) (ih hw.2)

def finish (B : Nat) (ts : View) (e : Edges) (cmd : List Nat) : Bool :=
  match execute e (strip ts) cmd with
  | some ([run a b],k) => decide (13*(k+4) ≤ weight ts + B) || (a == b && k == 0)
  | _ => false

theorem finishSound {B : Nat} {cmd : List Nat} (ok : finish B ts e cmd)
    (he : Holds n f e) (h : Fits n f P ts p w) (hw : w = 0) (pm : p.Perm (range n)) :
    Won n B p (weight ts+w) := by
  unfold finish at ok
  split at ok
  · rename_i a b k hu
    simp only [Bool.or_eq_true, decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨q,g,hs⟩ := execSound cmd he (h.stripZero hw) hu
    obtain ⟨u,v,hq,chain,rest⟩ := hs.runcons
    cases rest
    simp at hq
    subst q
    rcases ok with budget|⟨ab,hk⟩
    case inr =>
      subst b
      have eq := chain.same ((g.perm.symm.trans pm).nodup_iff.mpr nodup_range)
      have mem : f a ∈ range n := (g.perm.symm.trans pm).subset chain.left
      have ln := (g.perm.symm.trans pm).length_eq
      rw [eq,length_singleton,length_range] at ln
      rw [← ln] at mem
      have zero : f a = 0 := by simpa using mem
      rw [eq,zero] at g
      exact ⟨_,by rw [← ln]; exact g,by omega⟩
    rcases complete chain (r:=[]) (by simpa using g.perm.symm.trans pm) with
      ⟨_,_,l,le,fl⟩|⟨y,hy,_⟩
    · exact ⟨_,g.seq fl,by omega⟩
    · simp at hy
  · contradiction
@[simp] theorem stripWeight (ts : View) : weight (strip ts) = weight ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [strip,weight,Tok.val] at * <;> assumption

def closing (B : Nat) (ts : View) (e : Edges) (cmd : List Nat) : Bool :=
  finish B ts e cmd || paid (strip ts) e cmd
theorem closingSound {B : Nat} {cmd : List Nat} (ok : closing B ts e cmd)
    (he : Holds n f e) (h : Fits n f P ts p w) (hw : w = 0) (pm : p.Perm (range n))
    (ih : Below n B (weight ts+w)) : Won n B p (weight ts+w) := by
  rw [closing,Bool.or_eq_true] at ok
  rcases ok with ok|ok
  · exact finishSound ok he h hw pm
  · have eq : weight ts+w = weight (strip ts)+0 := by simp [hw]
    rw [eq] at ih ⊢
    exact paidSound ok he (h.stripZero hw) pm ih
end Pancakes
