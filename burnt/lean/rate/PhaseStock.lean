import rate.LocalTests

/-!
Recover the inventory before a request in any ordered prefix of a
selected phase. The common and installed bonds lie on the input side,
whereas all the consumed cuts are residual target bonds. A surviving
target bond can be identified by either signed slot.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Ledger Splices Phases Incidences Orientation Reassembly Tally

variable {xs ys : Word} {N h : Nat} {past : List Phase} {p : Phase}
    {rs : List Request} {e f : Cut} {blue : Edges} {ds : Chain} {i j : Nat}

private theorem reverse_side {w : Word} (m : f ∈ bonds w) (side : e ∈ PhaseRows.both f) :
    e ∈ bonds w := by
  rcases List.mem_cons.mp side with rfl | other
  · exact m
  rw [List.mem_singleton.mp other]
  exact Fragments.swap m

private theorem covers_side (m : present ds f) (side : e ∈ PhaseRows.both f) :
    e ∈ ds.flatMap bonds := by
  obtain ⟨w,mw,b⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨_,mw,reverse_side b side⟩

private theorem valid_cut
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) p)
    (sub : rs ⊆ p.pairs) (m : i ∈ rs.flatMap Phases.cuts) : i ∈ ids (residual ys xs) := by
  obtain ⟨r,mr,hit⟩ := List.mem_flatMap.mp m
  have req := (List.mem_filter.mp (sel.sub.subset (sub mr))).1
  obtain ⟨a,b⟩ := on_live xs ys r req
  have initial : i ∈ Incidences.start (outside xs) (residual ys xs) := by
    rcases List.mem_cons.mp hit with rfl | tail
    · exact a
    · rw [List.mem_singleton.mp tail]
      exact b
  exact (List.mem_filter.mp initial).1

private theorem blue_side (k : i ∈ ids (residual ys xs))
    (side : e ∈ PhaseRows.both (atCut (residual ys xs) i)) : e ∉ bonds xs := by
  have lt := List.mem_range.mp k
  have m : atCut (residual ys xs) i ∈ residual ys xs := by
    rw [atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  have off : atCut (residual ys xs) i ∉ bonds xs := by
    simpa using (List.mem_filter.mp m).2
  intro hit
  apply off
  rcases List.mem_cons.mp side with rfl | other
  · exact hit
  rw [List.mem_singleton.mp other] at hit
  simpa using Fragments.swap hit

private theorem side_slot (m : e ∈ PhaseRows.both (atCut blue i)) :
    ∃ b, endpoint blue (i,b) = -e.1 := by
  rcases List.mem_cons.mp m with rfl | other
  · exact ⟨false,rfl⟩
  rw [List.mem_singleton.mp other]
  exact ⟨true,by simp [endpoint]⟩

theorem prefix_static (vy : Valid ys)
    (trace : Trace (readout xs ys) (requests xs ys) N h past)
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) p)
    (sub : rs ⊆ p.pairs)
    (m : e ∈ common xs ys ∨ e ∈ both (installed xs ys past) ∨
      e ∈ (rs.map (contact (residual ys xs))).flatMap PhaseRows.both) :
    PrefixEdges (residual ys xs) (target xs ys past) rs e := by
  have covered := (realized vy trace).1.covers vy trace
  have data : e ∈ bonds xs ∧ e ∈ (target xs ys past).flatMap bonds ++
      (rs.map (contact (residual ys xs))).flatMap PhaseRows.both := by
    rcases m with shared | old | added
    · obtain ⟨a,ma,side⟩ := List.mem_flatMap.mp shared
      obtain ⟨red,onTarget⟩ := List.mem_filter.mp ma
      exact ⟨reverse_side (List.mem_append_left _ red) side,
        List.mem_append_left _ (covers_side (covered.common a red (of_decide_eq_true onTarget)) side)⟩
    · obtain ⟨a,ma,side⟩ := List.mem_flatMap.mp old
      have red := (List.mem_filter.mp ((installed_spec vy trace).2.1 ma)).1
      exact ⟨reverse_side (List.mem_append_left _ red) side,
        List.mem_append_left _ (covers_side (covered.added a ma) side)⟩
    refine ⟨?_,List.mem_append_right _ added⟩
    obtain ⟨a,ma,side⟩ := List.mem_flatMap.mp added
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp ma
    have req := (List.mem_filter.mp (sel.sub.subset (sub mr))).1
    have red := (List.mem_filter.mp (requests_sound req)).1
    exact reverse_side (List.mem_append_left _ red) side
  refine ⟨data.2,?_⟩
  intro consumed
  obtain ⟨i,mi,side⟩ := List.mem_flatMap.mp consumed
  exact blue_side (valid_cut sel sub mi) side data.1

theorem prefix_live (vy : Valid ys)
    (trace : Trace (readout xs ys) (requests xs ys) N h past)
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) p)
    (sub : rs ⊆ p.pairs) (initial : j ∈ Incidences.initial xs ys) (fresh : j ∉ spent past)
    (unused : j ∉ rs.flatMap Phases.cuts) (m : e ∈ PhaseRows.both (atCut (residual ys xs) j)) :
    PrefixEdges (residual ys xs) (target xs ys past) rs e := by
  have live : j ∈ retained xs ys past := List.mem_filter.mpr ⟨initial,decide_eq_true fresh⟩
  have seen := ((realized vy trace).1.covers vy trace).live j live
  refine ⟨List.mem_append_left _ (covers_side seen m),?_⟩
  intro consumed
  obtain ⟨i,mi,side⟩ := List.mem_flatMap.mp consumed
  obtain ⟨a,left⟩ := side_slot m
  obtain ⟨b,right⟩ := side_slot side
  have nd := (List.nodup_append.mp (unique_ports vy xs)).2.1
  have hj : j ∈ ids (residual ys xs) := (List.mem_filter.mp initial).1
  have eq := endpoint_inj nd (s := (j,a)) (t := (i,b))
    (mem_names.mpr hj) (mem_names.mpr (valid_cut sel sub mi)) (left.trans right.symm)
  exact unused ((Prod.mk.inj eq).1.symm ▸ mi)

end BurntLimit.Rate.Mounting
