import rate.Realization

/-!
Select the good links incident to the supplied occupied ends. Distinct
links spend different ends, so two departure labels per band suffice to
name every eligible link.
-/
namespace BurntLimit.Rate.Freezing
open Scan

private theorem picked_ports (es : Links) (pick : Int × Int → Int)
    (side : ∀ e, pick e = e.1 ∨ pick e = e.2) :
    (es.map pick).Sublist (ports es) := by
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    rw [List.map_cons]
    rcases side e with eq | eq
    · rw [eq]
      exact .cons_cons _ (.cons _ ih)
    · rw [eq]
      exact .cons _ (.cons_cons _ ih)

theorem nodup_links {es : Scan.Links} (ports : (Scan.ports es).Nodup) : es.Nodup :=
  ((picked_ports es Prod.fst (fun _ => .inl rfl)).nodup ports).of_map _
    (fun _ _ ne eq => ne (by rw [eq]))

private theorem assign_links {ds : List Departure} {es : Links} (nd : ds.Nodup)
    (room : es.length ≤ ds.length) :
    ∃ f : Departure → Option (Int × Int), ∀ e ∈ es, ∃ d ∈ ds, f d = some e := by
  induction es generalizing ds with
  | nil => exact ⟨fun _ => none,by simp⟩
  | cons e es ih =>
    cases ds with
    | nil => simp at room
    | cons d ds =>
      obtain ⟨away,clean⟩ := List.nodup_cons.mp nd
      obtain ⟨f,all⟩ := ih clean (by simpa using room)
      refine ⟨fun x => if x = d then some e else f x,?_⟩
      intro a m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨d,.head _,if_pos rfl⟩
      obtain ⟨x,mx,h⟩ := all a m
      exact ⟨x,.tail _ mx,(if_neg (show x ≠ d by rintro rfl; exact away mx)).trans h⟩

private theorem sides {es : Links} {e : Int × Int} (m : e ∈ es) :
    e.1 ∈ ports es ∧ e.2 ∈ ports es :=
  ⟨(picked_ports es Prod.fst (fun _ => .inl rfl)).subset (List.mem_map_of_mem m),
    (picked_ports es Prod.snd (fun _ => .inr rfl)).subset (List.mem_map_of_mem m)⟩

theorem eligible (bs : List Band) (nd : bs.Nodup) (es : Scan.Links)
    (onBand : Nat → Option Nat) (ports : (Scan.ports es).Nodup)
    (used : List Int) (cap : used.length ≤ 2*bs.length)
    (touches : ∀ a ∈ Scan.ports es, ∀ j, onBand a.natAbs = some j → a ∈ used) :
    ∃ (links : Scan.Links) (adjacent : Departure → Option (Int × Int)),
      links.Nodup ∧ links ⊆ es ∧
      (∀ e ∈ links, ∃ b ∈ bs, ∃ side, adjacent (b,side) = some e) ∧
      (∀ e ∈ es, ∀ a b, Joins e a b → ∀ j, onBand b.1 = some j → e ∈ links) := by
  let pick (e : Int × Int) := if e.1 ∈ used then e.1 else e.2
  let links := es.filter (fun e => decide (pick e ∈ used))
  have sub : links.Sublist es := List.filter_sublist
  have paid : links.map pick ⊆ used := by
    intro x m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    exact of_decide_eq_true (List.mem_filter.mp me).2
  have distinct := ((sub.map pick).trans
    (picked_ports es pick (by intro e; unfold pick; split <;> simp))).nodup ports
  have small := Nat.le_trans (subset_length distinct paid) cap
  rw [List.length_map] at small
  let ds := bs.flatMap (fun b => [(b,false),(b,true)])
  have clean : ds.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨by simp,nd.imp ?_⟩
    intro b c ne x mx y my
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx my
    rcases mx with rfl | rfl <;> rcases my with rfl | rfl <;> simp [ne]
  have len : ds.length = 2*bs.length := by
    simp [ds,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  obtain ⟨adjacent,all⟩ := assign_links clean (Nat.le_trans small (Nat.le_of_eq len.symm))
  refine ⟨links,adjacent,sub.nodup (nodup_links ports),sub.subset,?_,?_⟩
  · intro e me
    obtain ⟨⟨b,side⟩,m,h⟩ := all e me
    obtain ⟨c,mc,mem⟩ := List.mem_flatMap.mp m
    refine ⟨b,?_,side,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact mc
  intro e me a b seam j owned
  apply List.mem_filter.mpr
  refine ⟨me,decide_eq_true ?_⟩
  unfold pick
  split
  · assumption
  next outside =>
    rcases seam with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact touches _ (sides me).2 _ owned
    · exact (outside (touches _ (sides me).1 _ owned)).elim

end BurntLimit.Rate.Freezing
