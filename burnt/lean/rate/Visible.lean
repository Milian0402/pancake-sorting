import rate.LocalInput

/-!
The component view queries every site in the same periodic group as
any of its vertices. This includes both incoming and outgoing arrows,
whether or not the group is traversed by a single row.
-/
namespace BurntLimit.Rate.Input
open Assembly Wiring Phases Incidences Dependencies

variable {xs ys : List Int} {n h w z k i y : Nat} {b : Dependencies.Board}
    {p : Pool n h} {keep : List Nat} {s : Slot}

/-- Movement along successive board positions costs at most one unit
of query radius per position. -/
theorem linear_ball (b : Dependencies.Board) (l : w ≤ k+h) (r : k ≤ w+h) :
    w ∈ ball b h k := by
  induction h generalizing k with
  | zero =>
    rw [show w = k by omega]
    exact center _ _ _
  | succ h ih =>
    by_cases same : w = k
    · rw [same]
      exact center _ _ _
    rw [ball]
    rcases Nat.lt_or_gt_of_ne same with left | right
    · exact List.mem_flatMap.mpr ⟨k-1,.tail _ (.head _),ih (by omega) (by omega)⟩
    · exact List.mem_flatMap.mpr ⟨k+1,.tail _ (.tail _ (.head _)),ih (by omega) (by omega)⟩

theorem group_ball (b : Dependencies.Board) (hp : 0 < h) (same : w/h = k/h) :
    w ∈ ball b h k := by
  have lw := Nat.div_add_mod w h
  have lk := Nat.div_add_mod k h
  rw [same] at lw
  have := Nat.mod_lt w hp
  have := Nat.mod_lt k hp
  exact linear_ball _ (by omega) (by omega)

theorem visible_near (m : k ∈ ComponentOrder.nodes p keep z)
    (near : w ∈ ball b h k) (site : At b w s) :
    s.1 ∈ (ComponentOrder.view b p keep z).selected ↔ s.1 ∈ keep := by
  refine ⟨fun hit => selected_sub _ _ _ _ hit,fun hit => List.mem_filter.mpr ⟨?_,decide_eq_true hit⟩⟩
  exact List.mem_flatMap.mpr ⟨w,List.mem_flatMap.mpr ⟨k,m,near⟩,
    List.mem_map_of_mem (at_iff.mp site)⟩

theorem visible_at (hp : 0 < h) (m : k ∈ ComponentOrder.nodes p keep z)
    (same : w/h = k/h) (site : At b w s) :
    s.1 ∈ (ComponentOrder.view b p keep z).selected ↔ s.1 ∈ keep :=
  visible_near m (group_ball _ hp same) site

theorem visible_edge (hp : 0 < h) (m : k ∈ ComponentOrder.nodes p keep z)
    (same : w/h = k/h) :
    Edge b (ComponentOrder.view b p keep z).selected w i y ↔ Edge b keep w i y := by
  constructor
  · intro e
    exact ⟨selected_sub _ _ _ _ e.1,e.2⟩
  · intro e
    exact ⟨(visible_at hp m same e.2.1).mpr e.1,e.2⟩

theorem visible_terminal (hp : 0 < h) (m : k ∈ ComponentOrder.nodes p keep z)
    (same : w/h = k/h) :
    Terminal b (ComponentOrder.view b p keep z).selected w ↔ Terminal b keep w := by
  simp only [Terminal,Next,visible_edge hp m same]

variable (sys : Schedule.System xs ys h)
local notation "A" => Dependencies.input xs ys sys.past (Reassembly.readout xs ys sys.past)

/-- The center need not be the terminal whose group contains the site.
Any member of its dependency component suffices. -/
theorem visible_component (lt : k < (A).vs.length)
    (con : Trimming.Connected (sys.pool.graph keep) z k) (same : w/h = k/h)
    (site : At A w s) :
    s.1 ∈ (ComponentOrder.view A sys.pool keep z).selected ↔ s.1 ∈ keep :=
  visible_at sys.wire.pos (ComponentOrder.mem.mpr
    ⟨Nat.lt_of_lt_of_le lt sys.wire.inside,con⟩) same site

theorem visible (lt : z < (A).vs.length) (same : w/h = z/h) (site : At A w s) :
    s.1 ∈ (ComponentOrder.view A sys.pool keep z).selected ↔ s.1 ∈ keep :=
  visible_component sys lt (.refl _) same site

end BurntLimit.Rate.Input
