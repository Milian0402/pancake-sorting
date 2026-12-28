import rate.WholeRow

/-!
The selected arrows visible at a component determine the entire input
row ending at any one of its terminals. Every source of an arrow on
that row is within the radius of the query about the terminal.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Assembly Wiring Timing Phases Dependencies
open scoped Classical

variable {b : Dependencies.Board} {n h x y z : Nat} {keep : List Nat}
    {qs rs : List Timing.Link}

/-- The unique forward row ending at a terminal, with an empty default
for views admitting no entire row at that vertex. -/
noncomputable def canonical (b : Dependencies.Board) (dir : Nat → Bool)
    (d : ComponentOrder.View) (z : Nat) : Word :=
  if has : ∃ qs, ∃ x, Whole b d.selected ⟨x,z,qs⟩ then
    (Wiring.red has.choose z).map (senderName dir)
  else []

private theorem first_vertex (walk : StringOf b keep x z qs)
    (start : Starts b keep y) (m : y ∈ Wiring.red qs z) : y = x := by
  induction walk with
  | point => exact List.mem_singleton.mp m
  | next e _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · exact (start ⟨_,_,(ih m).symm ▸ e⟩).elim

private theorem fixed_start (sound : Sound b keep h) (endHere : Terminal b keep z)
    (walk : StringOf b keep x z qs) (other : StringOf b keep x z rs) : qs = rs := by
  induction walk generalizing rs with
  | point =>
    cases other with
    | point => rfl
    | next e _ => exact (endHere ⟨_,_,e⟩).elim
  | next e _ ih =>
    cases other with
    | point => exact (endHere ⟨_,_,e⟩).elim
    | next f next =>
      obtain ⟨rfl,rfl⟩ := forward sound e f
      exact congrArg (List.cons _) (ih endHere next)

theorem whole_unique (sound : Sound b keep h)
    (l : Whole b keep ⟨x,z,qs⟩) (r : Whole b keep ⟨y,z,rs⟩) :
    x = y ∧ qs = rs := by
  have eq : x = y := first_vertex r.walk l.root (r.walk.covered sound r.root l.walk.route)
  subst y
  exact ⟨rfl,fixed_start sound l.sink l.walk r.walk⟩

private theorem restrict_path {small : List Nat} (walk : StringOf b keep x z qs)
    (see : ∀ q ∈ qs, q.blue ∈ keep → q.blue ∈ small) :
    StringOf b small x z qs := by
  induction walk with
  | point => exact .point _
  | next e _ ih =>
    exact .next ⟨see _ (.head _) e.1,e.2⟩ (ih (fun q m => see q (.tail _ m)))

private theorem expand {r : Nat} (m : x ∈ ball b r z) (le : r ≤ h) :
    x ∈ ball b h z := by
  induction le with
  | refl => exact m
  | step _ ih => rw [ball]; exact List.mem_flatMap.mpr ⟨_,.head _,ih⟩

theorem selected_sub (b : Dependencies.Board) (p : Pool n h) (keep : List Nat) (z : Nat) :
    (ComponentOrder.view b p keep z).selected ⊆ keep :=
  fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

theorem selected_whole (hp : 0 < h) (sound : Sound b keep h) (p : Pool n h)
    (lt : z < n) (whole : Whole b keep ⟨x,z,qs⟩) :
    Whole b (ComponentOrder.view b p keep z).selected ⟨x,z,qs⟩ := by
  have sub := selected_sub b p keep z
  refine ⟨whole.inside,?_,?_,restrict_path whole.walk ?_⟩
  · rintro ⟨u,i,e⟩
    exact whole.root ⟨u,i,sub e.1,e.2⟩
  · rintro ⟨v,i,e⟩
    exact whole.sink ⟨v,i,sub e.1,e.2⟩
  · intro q mq picked
    obtain ⟨near,src⟩ := (whole.walk.listed.1.located sound.nd).2 q mq
    have reach : q.src ∈ ball b h z :=
      expand near (Nat.le_of_lt (whole.walk.route.short hp sound))
    have inside : z ∈ ComponentOrder.nodes p keep z := ComponentOrder.mem.mpr ⟨lt,.refl _⟩
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true picked⟩
    exact List.mem_flatMap.mpr ⟨q.src,List.mem_flatMap.mpr ⟨z,inside,reach⟩,
      List.mem_map_of_mem (at_iff.mp src)⟩

theorem canonical_eq (hp : 0 < h) (sound : Sound b keep h) (p : Pool n h)
    (lt : z < n) (dir : Nat → Bool) (whole : Whole b keep ⟨x,z,qs⟩) :
    canonical b dir (ComponentOrder.view b p keep z) z =
      (Wiring.red qs z).map (senderName dir) := by
  have loc := selected_whole hp sound p lt whole
  unfold canonical
  split
  · rename_i has
    obtain ⟨y,chosen⟩ := has.choose_spec
    rw [(whole_unique (sound.sub (selected_sub b p keep z)) chosen loc).2]
  · rename_i no
    exact (no ⟨qs,x,loc⟩).elim

end BurntLimit.Rate.Input
