import rate.Mountains
import rate.DoubleSite
import rate.EarlySites
import rate.Spacing

/-!
The pending input intervals are measured in the original order of
the active red cuts. Exclude the actual splits and the early sites
of the localized clocks, without imposing any condition on the
coins or on the traversal signs.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

namespace Input
open Dependencies Reassembly

variable {b : Dependencies.Board} {ps : List Piece} {keep : List Nat}
    {dir : Nat → Bool} {lo hi z : Nat} {i : Int} {d : Centers.Dir}

variable {xs ys : Word} {h : Nat} {past : List Phase} {bad : Nat → Bool}
    {p : Pool xs.length h} {us : List Wiring.Interval}

local notation "D" => Reassembly.readout xs ys past
local notation "B" => Dependencies.input xs ys past D
local notation "R" => Dependencies.direction xs ys past D

def Early (b : Dependencies.Board) {n : Nat} (p : Pool n h) (us : List Wiring.Interval)
    (f : Instructions) (v : State) (x : Nat) : Prop :=
  ∃ u ∈ us, u.start = x ∧
    let s := ComponentOrder.segment b h f u
    (s.early (s.view p v)).isSome

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys (Reassembly.readout xs ys) h past bad ps p)
    (r : Wiring.Local (Dependencies.input xs ys past (Reassembly.readout xs ys past)) p ps
      (Dependencies.direction xs ys past (Reassembly.readout xs ys past)))
    (part : Partition (Dependencies.input xs ys past (Reassembly.readout xs ys past)) (available p) us)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)

include vx vy labels pre r part in
theorem pending (f : Instructions) (v : State) (lt : z < (B).vs.length)
    (live : z ∉ IdealRows.changes xs ys past D h)
    (late : ¬ Early B p us f v z) :
    Late B z ∨ sends B (Timing.arrows p v) z := by
  apply Classical.byContradiction
  intro no
  apply late
  obtain ⟨u,m,inside⟩ := List.mem_flatMap.mp (part.vertices.symm.subset (List.mem_range.mpr lt))
  have pureTail : ¬ Late B z := fun q => no (.inl q)
  have term : Terminal B (Timing.arrows p v) z := by
    rintro ⟨y,i,mi,loc,_⟩
    exact no (.inr ⟨i,mi,loc⟩)
  exact ⟨u,m,early_site_view vx vy labels pre r u (part.paths u m) f v z inside live pureTail term⟩

include vx vy ok in
theorem surviving (lt : z < (B).vs.length) (live : z ∉ IdealRows.changes xs ys past D h) :
    ¬ h ∣ z+1 ∧ normal D (siteAt B z) := by
  have idx : z ∈ ids (active xs ys past) := by
    simpa [Dependencies.input,sites,ids] using lt
  have m : ¬ IdealRows.dummy h B z = true :=
    fun cut => live (IdealRows.dummy_split vx vy (Reassembly.positioned vy xs past) ok idx cut)
  simpa [IdealRows.dummy] using m

include vx vy pre ok in
theorem across (lt : z+1 < (B).vs.length)
    (live : z ∉ IdealRows.changes xs ys past D h)
    (next : z+1 ∉ IdealRows.changes xs ys past D h) :
    Fit ps z 2 := by
  obtain ⟨l,n⟩ := surviving vx vy ok (z := z) (by omega) live
  obtain ⟨m,r⟩ := surviving vx vy ok lt next
  exact pre.adjacent z lt l m n r

include vx vy labels pre r part ok in
theorem physical_interval (f : Instructions) (v : State)
    (lt : hi < (B).vs.length)
    (alive : ∀ z, lo ≤ z → z ≤ hi → z ∉ IdealRows.changes xs ys past D h)
    (late : ∀ z, lo ≤ z → z ≤ hi → ¬ Early B p us f v z) :
    Centers.Interval (board B R (Timing.arrows p v)) lo hi := by
  have fits : ∀ z, lo ≤ z → z < hi → Fit ps z 2 :=
    fun z l t => across vx vy pre ok (by omega) (alive z l (by omega))
      (alive (z+1) (by omega) (by omega))
  apply interval (Dependencies.aligned (Reassembly.coherent vy ok.trace ps)) fits
  · intro z l t
    exact pending vx vy labels pre r part f v (by omega) (alive z l t) (late z l t)
  · rintro x y l q t gap ⟨i,mi,ax⟩ ⟨j,mj,ay⟩
    exact Input.spaced (r.trimmed v) (ComponentOrder.separated r v) mi mj ax ay q
      (fun z a c => fits z (by omega) (by omega)) gap
  · intro x y l t a c has head face
    apply head_neighbor vx vy labels ok (surviving vx vy ok (by omega) (alive x l t)).2
      (surviving vx vy ok (by omega) (alive y a c)).2 has head
    rcases face with ⟨q,e⟩ | ⟨q,e⟩
    · exact .inl ⟨q,e,fits y a (by omega)⟩
    · exact .inr ⟨q,e,fits x l (by omega)⟩

end Input
end BurntLimit.Rate
