import Std

/-!
Size-parametric rank facts for the anchored terminal scan.

The physical target components form one simple cycle.  Once an orientation is
chosen, a nonbacktracking scan from the retained anchor visits a prefix of the
cycle order.  The policy may forget old components from its bounded symbolic
window, but that does not remove them from this ghost prefix.  Every proper
prefix is duplicate-free and excludes the anchor; appending its next component
strictly lowers the number of unvisited components.  At wraparound the next
component is the retained anchor and the controller takes a tracked closure
outcome instead of a fresh edge.
-/

namespace Pancake.AnchoredScan

theorem scan_prefix_nodup (cycle : List α) (distinct : cycle.Nodup)
    (steps : Nat) : (cycle.take steps).Nodup := by
  exact List.Nodup.sublist (List.take_sublist steps cycle) distinct

theorem anchor_not_revisited_before_wrap (anchor : α) (forward : List α)
    (distinct : (anchor :: forward).Nodup) (steps : Nat) :
    anchor ∉ forward.take steps := by
  intro member
  have absent : anchor ∉ forward := (List.nodup_cons.mp distinct).1
  exact absent (List.mem_of_mem_take member)

theorem unvisited_rank_strict (total visited : Nat) (proper : visited < total) :
    total - (visited + 1) < total - visited := by
  omega

end Pancake.AnchoredScan
