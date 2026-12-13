import Pancakes.Check
namespace Pancakes
open List Tok

/-- Name active ports in stack order. Dropped names carry no constraints. -/
def keyOf (xs : Row) (x : Nat) := xs.idxOf x
def pull (xs : Row) (f : Env) : Env := fun i => f (xs[i]?.getD 0)
def renameT (xs : Row) : Tok → Tok
| gap => gap
| run a b => run (keyOf xs a) (keyOf xs b)
def pairs (xs : Row) (e : Edges) : Edges :=
  e.filterMap fun (a,b) =>
    if xs.contains a && xs.contains b then
      let i := keyOf xs a
      let j := keyOf xs b
      some (min i j,max i j)
    else none

/-- The lists are short. Structural recursion keeps the result reducible
for the kernel even when the certificate contains many distinct edges. -/
def insertEdge (p : Nat × Nat) : Edges → Edges
  | [] => [p]
  | q::qs =>
    if p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 then p::q::qs
    else q::insertEdge p qs

def sortEdges : Edges → Edges
  | [] => []
  | p::ps => insertEdge p (sortEdges ps)

theorem mem_insertEdge {e : Edges} {u p : Nat × Nat} :
    u ∈ insertEdge p e ↔ u = p ∨ u ∈ e := by
  induction e with
  | nil => simp [insertEdge]
  | cons q qs ih =>
    rw [insertEdge]; split <;> simp only [mem_cons,ih] <;> grind

theorem mem_sortEdges {e : Edges} {u : Nat × Nat} :
    u ∈ sortEdges e ↔ u ∈ e := by
  induction e with
  | nil => rfl
  | cons p ps ih => rw [sortEdges,mem_insertEdge,ih,mem_cons]

def normal (s : State) : State :=
  let xs := ports s.ts
  ⟨s.ts.map (renameT xs),sortEdges (pairs xs s.e),xs.length⟩

variable {xs : Row} {n a b i j k w z B x y : Nat} {p q r : Row} {P : Guard}
    {f : Env} {t : Tok} {ts us vs : View} {e : Edges}
theorem atKey (h : x ∈ xs) : xs[keyOf xs x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : a = x
    · subst a; simp [keyOf]
    · have h1 : x ∈ xs := (mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [keyOf,idxOf_cons,show (a == x) = false by simp [eq]] using ih h1

theorem unpull (f : Env) (h : x ∈ xs) : pull xs f (keyOf xs x) = f x := by
  simp [pull,atKey h]
theorem priceEq (ha : a ∈ xs) (hb : b ∈ xs) :
    (renameT xs (run a b)).val = (run a b).val := by
  have eq : keyOf xs a = keyOf xs b ↔ a=b := by
    refine ⟨fun h => ?_,by intro h; rw [h]⟩
    have e := atKey ha
    rw [h,atKey hb] at e
    exact (Option.some.inj e).symm
  simp [renameT,Tok.val,eq]

theorem renameFit (h : Fits n f P ts p w) (sub : ports ts ⊆ xs) :
    Fits n (pull xs f) P (ts.map (renameT xs)) p w ∧
    weight (ts.map (renameT xs)) = weight ts := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @cons t ts u v i j part _ ih =>
    rw [map_cons,weight_cons,weight_cons]
    cases part with
    | hole h g =>
      obtain ⟨fit,eq⟩ := ih sub
      exact ⟨.cons (.hole h g) fit,by rw [eq];rfl⟩
    | @named a b _ h =>
      have ha := sub (portCons.mpr (.inl rfl))
      have hb := sub (portCons.mpr (.inr (.inl rfl)))
      obtain ⟨fit,eq⟩ := ih (fun _ x => sub (portCons.mpr (.inr (.inr x))))
      exact ⟨.cons (.named (by rw [unpull f ha,unpull f hb];exact h)) fit,
        by rw [eq,priceEq ha hb]⟩

theorem normalSound {s : State} (h : Covered B (normal s)) : Covered B s := by
  intro n f p w he fit pm ih
  let xs := ports s.ts
  obtain ⟨hfit,eq⟩ := renameFit (xs:=xs) fit (fun _ h => h)
  have he' : Holds n (pull xs f) (normal s).e := by
    intro a b ab
    rw [normal] at ab
    simp only [mem_sortEdges,pairs,mem_filterMap] at ab
    obtain ⟨⟨u,v⟩,uv,g⟩ := ab
    change (if xs.contains u && xs.contains v then some
      (min (keyOf xs u) (keyOf xs v),max (keyOf xs u) (keyOf xs v)) else none) = some (a,b) at g
    split at g
    · rename_i h
      simp only [Bool.and_eq_true,contains_iff_mem] at h
      simp only [Option.some.injEq,Prod.mk.injEq] at g
      obtain ⟨rfl,rfl⟩ := g
      rcases Nat.le_total (keyOf xs u) (keyOf xs v) with le|le
      · rw [Nat.min_eq_left le,Nat.max_eq_right le,unpull f h.1,unpull f h.2]
        exact he u v uv
      · rw [Nat.min_eq_right le,Nat.max_eq_left le,unpull f h.1,unpull f h.2]
        exact Or.symm (he u v uv)
    · contradiction
  change weight (normal s).ts = weight s.ts at eq
  rw [← eq] at ih ⊢
  exact h n _ p w he' hfit pm ih
end Pancakes
