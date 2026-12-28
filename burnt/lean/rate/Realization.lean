import rate.GroupStarts
import rate.TargetTrail

/-!
Interface left after compiling the dependency policy and deriving the
signed layouts, class assignments and group protocol. Keep the original
Geometry proposition unchanged. All new implications are conditional
on the remaining geometric presentations.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs ys : Word} {h i j N : Nat} {red blue E F base more kept : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {x : Trim a} {y : Trim b} {ds la lb : Word}
    {hs : History} {c : Int → Nat} {gs : List Group}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

def Sheet.Shown (s : Sheet l g bounds d c) : Prop :=
  ∀ fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst),
    ∃ p : Sheet.Display s, p.GroupStarts fixed

end Schedule

open Assembly Phases Wiring Timing FinalSteps Readings Clocks
namespace Schedule
variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {p : Pool xs.length h} {right : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}
    {w : Work r part (clocks h) W}

def Draft.Presented (t : Draft w i) : Prop :=
  ∀ l r gear,
    (∀ s : Sequence.LeftSheet t.book l r gear, s.Shown) ∧
    (∀ s : Sequence.RightSheet t.book l r gear, s.Shown)

theorem Sheet.shown_stages {red E base more kept : Edges} {a : Roster red E h}
    {x : Trim a} {ds : Word} {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)} {s : Sheet l g bounds d c}
    (play : s.Shown) (scale : ScaleOK xs.length h (groupLimit h)) :
    Stages a.out xs.length h s.retained s.color s.layout.before := by
  apply Sheet.Display.stages scale
  intro fixed
  obtain ⟨p,hp⟩ := play fixed
  exact ⟨p,hp.places.physical.exhibits⟩

theorem Draft.physical (t : Draft w i) (hh : 4 ≤ h)
    (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2) (len : xs.length = ys.length)
    (play : t.Presented) :
    PhysicalTrial xs ys past (p.kept w.trials i) (disp past) h (clocks h)
      (w.wheels ++ w.prior) (eventsFor w) i (w.fired i) (flags w i) := by
  apply t.rows.physical t.book
  apply Sequence.directions
  have scale := scale_ok hh (groupLimit_pos hh) (groupLimit_fits hh room)
  intro l r gear
  obtain ⟨red,blue⟩ := play l r gear
  exact ⟨fun s => Sheet.shown_stages (red s) scale,
    fun s => Sheet.shown_stages (blue s) (len ▸ scale)⟩

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)

noncomputable def System.policy (s : System xs ys h) (test : ComponentOrder.Test) :=
  Overlap.policy vx vy hh (Reassembly.readout xs ys) s.past s.pool s.intervals
    (facing s.wire.ok).choose test

theorem prepared (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2) :
    ∃ s : System xs ys h, ∀ test : ComponentOrder.Test,
      let plan := s.policy vx vy hh test
      ∃ i, let w := s.work vx vy labels ne hh hn plan
           s.Good vx vy labels ne hh hn plan i ∧ s.Small w.trials i ∧
           ∃ t : Draft w i, t.LaidOut := by
  obtain ⟨s,all⟩ := universal vx vy labels ne hh hn room
  exact ⟨s,fun test => all (s.policy vx vy hh test)⟩

def Presentations : Prop :=
  ∀ s : System xs ys h, ∃ test : ComponentOrder.Test,
    let plan := s.policy vx vy hh test
    let w := s.work vx vy labels ne hh hn plan
    ∀ i, ∀ good : s.Good vx vy labels ne hh hn plan i, s.Small w.trials i →
      (layouts vx vy labels ne hh hn s plan good).choose.Presented

theorem implement (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2)
    (play : Presentations vx vy labels ne hh hn) : Implements vx vy labels ne hh hn := by
  intro past bad ps pool pre active wire us part
  let s : System xs ys h := ⟨past,bad,ps,pool,pre,active,wire,us,part⟩
  obtain ⟨test,work⟩ := play s
  refine ⟨s.policy vx vy hh test,?_⟩
  intro i w clock good small
  have eq : xs.length = ys.length := by simpa using labels.length_eq
  exact Draft.physical _ hh room eq (work i good small)

end Schedule

def StaticPresentations : Prop :=
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → 20000*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [], Schedule.Presentations (valid_of_labels perm) vy labels ne hh le

theorem geometry_of_presentations (play : StaticPresentations) : Geometry := by
  intro h hh n xs perm N cap bound hn vy labels ne
  have le : N ≤ xs.length := by
    have length : xs.length = n := by simpa using perm.length_eq
    unfold N
    omega
  have mono (x y : Nat) (l : x ≤ y) : x.log2 ≤ y.log2 := by
    by_cases z : x = 0
    · simp [z]
    exact (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le z) l)
  exact Schedule.implement _ _ _ _ _ _ (Nat.le_trans bound (mono _ _ (mono _ _ le)))
    (play h hh n xs perm cap bound hn vy labels ne)

theorem rate_of_presentations (play : StaticPresentations) : Cubic :=
  rate_of_geometry (geometry_of_presentations play)

theorem limit_of_presentations (play : StaticPresentations) : TendsToThreeHalves diameter :=
  limit_of_geometry (geometry_of_presentations play)

end BurntLimit.Rate
