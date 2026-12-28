import rate.RowOwners
import rate.RowTrail

/-!
Select one marked item per band consistently within each row.
Two marked items cannot coincide across different bands, since they
belong to distinct pieces of the physical partition.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Splices Schedule.Sheet

variable {ps : Chain} {bands : Row → List Band} {rows : List Row}
    {out : Int → Int} {r h : Nat} {code : List BandEntry} {F : Scan.Ground}

private theorem index_row {y : Row} (m : y ∈ rows) : rows[rows.idxOf y]? = some y := by
  induction rows with
  | nil => contradiction
  | cons x rows ih =>
    by_cases h : x = y
    · simp [h]
    · simp [List.idxOf_cons,show (x == y) = false by simpa using h,
        ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

theorem anchors (real : Scan.Pieces ps) (H : Holders bands rows ps)
    (common : Same bands out r code rows)
    (len : ∀ y ∈ rows, (visit y).length ≤ 2*h)
    (graph : ∀ y ∈ rows, ∀ x z, (x,z) ∈ openings out (visit y) ++ internal out (visit y) →
      F.Route x.natAbs z.natAbs 1 []) :
    ∃ f : Row × Batching.Band → Freezing.Band,
      (∀ p ∈ pairs bands rows, (f p).row = rows.idxOf p.1 ∧
        (f p).item ∈ p.2.word.map Int.natAbs) ∧
      ((pairs bands rows).map f).Nodup ∧ (pairs bands rows).length = r * rows.length ∧
      (∀ a ∈ (pairs bands rows).map f, ∀ b ∈ (pairs bands rows).map f,
        a.row = b.row → ∃ d ≤ 4*h, F.Route a.item b.item d []) := by
  let fits (y : Row) (item : Band → Nat) :=
    (∀ b ∈ bands y, item b ∈ b.word.map Int.natAbs) ∧
      (∀ b ∈ bands y, ∀ c ∈ bands y, ∃ d ≤ 4*h, F.Route (item b) (item c) d [])
  let item (y : Row) := Classical.epsilon (fits y)
  have pick (y : Row) (m : y ∈ rows) : fits y (item y) :=
    Classical.epsilon_spec (near_marks (len y m) (common y m).1 (graph y m))
  let f : Row × Band → Freezing.Band := fun p => ⟨rows.idxOf p.1,item p.1 p.2⟩
  have onBand (p) (m : p ∈ pairs bands rows) :
      (f p).item ∈ p.2.word.map Int.natAbs :=
    (pick p.1 (pair.mp m).1).1 _ (pair.mp m).2
  refine ⟨f,fun p m => ⟨rfl,onBand p m⟩,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp H.distinct)
    intro p q mp mq ne eq
    have same := congrArg Freezing.Band.item eq
    have point := H.point mp (onBand _ mp)
    rw [same] at point
    exact ne (key_of_item real (H.whole _ mp) (H.whole _ mq) point (H.point mq (onBand _ mq)))
  · have count (us : List Row) (sub : us ⊆ rows) : (pairs bands us).length = r * us.length := by
      induction us with
      | nil => simp [pairs]
      | cons y ys ih =>
        have size := (common _ (sub (.head _))).2.1
        have tail := ih (fun _ m => sub (.tail _ m))
        change ((bands y).map (Prod.mk y) ++ pairs bands ys).length = _
        rw [List.length_append,List.length_map,size,tail,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact count _ (List.Subset.refl _)
  · intro a ma b mb same
    obtain ⟨⟨y,u⟩,mu,rfl⟩ := List.mem_map.mp ma
    obtain ⟨⟨z,w⟩,mw,rfl⟩ := List.mem_map.mp mb
    obtain ⟨my,hu⟩ := pair.mp mu
    obtain ⟨mz,hw⟩ := pair.mp mw
    change rows.idxOf y = rows.idxOf z at same
    have index := index_row (y := y) my
    rw [same] at index
    have eq : y = z := Option.some.inj (index.symm.trans (index_row mz))
    subst z
    exact (pick _ my).2 _ hu _ hw

end BurntLimit.Rate.Mounting
