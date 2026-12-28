import rate.Isolate

/-!
Between two consecutive cut marks the middle interval induces an
outside walk. Any opening of the active block reached along this
walk belongs to the starting row by isolation, so a clean middle
cannot cross such an opening.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Supports

namespace Schedule
variable {xs : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a} {ds : Word}
    {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

namespace Sheet.Display
variable {s : Sheet l g bounds d c} {y : Row} {u : Word}

private theorem right_to_left {P : Nat → Prop} {mid : Word} {j k : Int}
    (first : mid.head? = some j) (last : (flip mid).head? = some k)
    (step : ∀ a b, (a,b) ∈ directed mid → P b.natAbs → P a.natAbs)
    (endPoint : P k.natAbs) : P j.natAbs := by
  induction mid generalizing j with
  | nil => contradiction
  | cons i mid ih =>
    obtain rfl := Option.some.inj first
    cases mid with
    | nil =>
      have eq : -i = k := Option.some.inj last
      simpa [← eq] using endPoint
    | cons b mid =>
      have back : (flip (b::mid)).head? = some k := by
        have ne : flip (b::mid) ≠ [] := by simp [flip]
        rw [show flip (i::b::mid) = flip (b::mid) ++ [-i] by simp [flip]] at last
        cases h : flip (b::mid) with
        | nil => contradiction
        | cons a t => rw [h] at last; exact last
      exact step i b (.head _) (ih rfl back (fun a z m => step a z (.tail _ m)))

private theorem contained {w lft mid rgt : Word}
    (eq : w = lft ++ mid ++ rgt ∨ flip w = lft ++ mid ++ rgt) :
    directed mid ⊆ bonds w := by
  intro e me
  have inside : e ∈ [lft,mid,rgt].flatMap bonds :=
    List.mem_flatMap.mpr ⟨mid,.tail _ (.head _),List.mem_append_left _ me⟩
  have all := List.count_pos_iff.mp
    (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr inside)
      (Register.contains_pieces [lft,mid,rgt] e))
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,← List.append_assoc] at all
  rcases eq with pos|neg
  · rwa [pos]
  · rw [← neg] at all
    simpa only [bonds,flip_flip,List.mem_append,or_comm] using all

theorem middle_path (m : y ∈ s.retained) (mu : u ∈ y.1) {ps : Chain} (ref : Reference s y ps)
    {w lft mid rgt : Word} {j k : Int}
    (mj : j ∈ labelsOf (openings a.out u)) (mk : k ∈ labelsOf (openings a.out u))
    (mw : w ∈ ps) (eq : w = lft ++ mid ++ rgt ∨ flip w = lft ++ mid ++ rgt)
    (first : mid.head? = some j) (last : (flip mid).head? = some k)
    (clean : ∀ e ∈ directed mid, e ∉ openings a.out u) :
    Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
      (vertex (boundary l.pieces) j) (vertex (boundary l.pieces) k) := by
  obtain ⟨node,vertexAt,contract⟩ := Mounting.contracted ref.original
  let P (i : Nat) := Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
    (node i) (vertex (boundary l.pieces) k)
  have tail : P k.natAbs := by
    unfold P
    rw [vertexAt _ (slot_of_row m mu mk)]
    exact .same _
  rw [← vertexAt _ (slot_of_row m mu mj)]
  refine right_to_left (P := P) first last ?_ tail
  intro a' b hit path
  have edge : (a',b) ∈ bare s y :=
    ref.2.2.subset (List.mem_flatMap.mpr ⟨_,mw,contained eq hit⟩)
  have applied := bare_edge (s := s) (y := y) (i := -a') (j := b) (by rwa [Int.neg_neg])
  unfold P at path ⊢
  rcases applied with inner | ⟨n,lt,alive,other,contact⟩ | ⟨v,mv,cut,_,right⟩
  · rw [Int.neg_neg] at inner
    rw [contract _ _ (l.inner.symm.subset inner)]
    exact path
  · obtain ⟨left,right⟩ := Supports.present contact
    have eq := vertexAt _ (supported s lt left)
    rw [Int.natAbs_neg] at eq
    rw [eq]
    rw [vertexAt _ (supported s lt right)] at path
    exact .step lt alive other contact path
  · rw [vertexAt _ (slot_of_row m mv right)] at path
    have same := isolate m mv mu right mk path
    rw [Int.neg_neg,same] at cut
    exact (clean _ hit cut).elim

end Sheet.Display
end Schedule
end BurntLimit.Rate
