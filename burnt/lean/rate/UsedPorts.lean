import rate.Holders

/-!
The selected seams can only use exposed signed ends. A seam endpoint
on a piece carrying a band therefore belongs to one of at most two
possible ports per band.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Ledger Splices Incidences Schedule.Sheet

variable {ps : Chain} {bands : Row → List Band} {rows : List Row} {a : Int} {w : Word}

private theorem fewer_ports {es fs : Scan.Links} (sub : es.Sublist fs) :
    (Scan.ports es).Sublist (Scan.ports fs) := by
  induction sub with
  | slnil => exact .slnil
  | cons e _ ih => exact .cons _ (.cons _ ih)
  | cons_cons e _ ih => exact .cons_cons _ (.cons_cons _ ih)

private theorem seam_ends (ps : Chain) :
    Scan.ports (Scan.seams ps) ⊆ ps.flatMap Scan.exposed := by
  induction ps with
  | nil => exact List.Subset.refl _
  | cons x ps ih =>
    cases ps with
    | nil => exact List.nil_subset _
    | cons y ys =>
      intro a m
      rcases List.mem_cons.mp m with rfl | m
      · exact List.mem_flatMap.mpr ⟨x,.head _,.head _⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact List.mem_flatMap.mpr ⟨y,.tail _ (.head _),.tail _ (.head _)⟩
      exact List.mem_append_right _ (ih m)

theorem exposed_ports (real : Scan.Pieces ps) (es : Scan.Links)
    (sub : es.Sublist (Scan.seams ps.reverse)) : Scan.ports es ⊆ boundary ps := by
  intro a m
  obtain ⟨u,mu,e⟩ := List.mem_flatMap.mp (seam_ends _ ((fewer_ports sub).subset m))
  have mu := List.mem_reverse.mp mu
  refine List.mem_flatMap.mpr ⟨u,mu,?_⟩
  cases u with
  | nil => exact False.elim (real.nonempty _ mu rfl)
  | cons => exact e

private theorem from_end (hit : a ∈ outside w) : a.natAbs ∈ w.map Int.natAbs := by
  cases w with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp hit with rfl | m
    · exact .head _
    rw [List.mem_singleton.mp m,Int.natAbs_neg]
    exact List.mem_map_of_mem (List.getLast_mem (List.cons_ne_nil x xs))

theorem port_item (real : Scan.Pieces ps) (es : Scan.Links)
    (sub : es.Sublist (Scan.seams ps.reverse)) (m : a ∈ Scan.ports es) :
    a.natAbs ∈ ps.flatten.map Int.natAbs := by
  obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp (exposed_ports real es sub m)
  rw [List.map_flatten]
  exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem mu,from_end hit⟩

theorem used_ports (real : Scan.Pieces ps) (H : Holders bands rows ps) (es : Scan.Links)
    (sub : es.Sublist (Scan.seams ps.reverse)) :
    ∃ used : List Int, used.length ≤ 2*(pairs bands rows).length ∧
      (∀ a ∈ Scan.ports es, ∀ p ∈ pairs bands rows,
        a.natAbs ∈ (H.full p).map Int.natAbs → a ∈ used) := by
  refine ⟨(pairs bands rows).flatMap (outside ∘ H.full),?_,?_⟩
  · have size (xs : List (Row × Band)) :
        (xs.flatMap (outside ∘ H.full)).length ≤ 2*xs.length := by
      induction xs with
      | nil => simp
      | cons p xs ih =>
        rw [List.flatMap_cons,List.length_append,Function.comp_apply,List.length_cons]
        have two (u : Word) : (outside u).length ≤ 2 := by cases u <;> simp [outside]
        have := two (H.full p)
        omega
    exact size _
  · intro a m p mp inPiece
    obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp (exposed_ports real es sub m)
    have eq := key_of_item real (List.mem_map_of_mem mu) (H.whole p mp) (from_end hit) inPiece
    refine List.mem_flatMap.mpr ⟨p,mp,?_⟩
    rcases blockKey_eq.mp eq with rfl | rfl
    · exact hit
    · exact Register.outside_flip _ _ hit

end BurntLimit.Rate.Mounting
