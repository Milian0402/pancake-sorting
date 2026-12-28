import rate.Visible

/-!
Two trials with the same component view agree on the sender marks
throughout each unbroken group at the terminal. The surviving left
and right intervals therefore form one mountain in the first trial.
-/
namespace BurntLimit.Rate.Input
open Assembly Wiring Timing Phases Incidences Dependencies Clocks

variable {xs ys : List Int} {h lo hi z k : Nat} {keep keep' : List Nat}

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hh : 4 ≤ h) (sys : Schedule.System xs ys h)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

theorem sender_agreement
    (same : ComponentOrder.view A sys.pool keep z = ComponentOrder.view A sys.pool keep' z)
    (lt : z < (A).vs.length) (group : k/h = z/h) :
    sends A keep k ↔ sends A keep' k := by
  have eq {s : Slot} (site : At A k s) : s.1 ∈ keep ↔ s.1 ∈ keep' := by
    rw [← visible (keep := keep) sys lt group site,← visible (keep := keep') sys lt group site,same]
  constructor
  · rintro ⟨i,m,site⟩
    exact ⟨i,(eq site).mp m,site⟩
  · rintro ⟨i,m,site⟩
    exact ⟨i,(eq site).mpr m,site⟩

include vx vy labels hh in
theorem shared_mountain
    (ok : Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces keep)
    (f g : Instructions) (v t : State)
    (same : ComponentOrder.view A sys.pool (arrows sys.pool v) z =
      ComponentOrder.view A sys.pool (arrows sys.pool t) z)
    (left : lo ≤ z) (right : z ≤ hi) (lt : hi < (A).vs.length)
    (alive : ∀ k, lo ≤ k → k ≤ hi → k ∉ IdealRows.changes xs ys sys.past D h)
    (first : ∀ k, lo ≤ k → k ≤ z → ¬ Early A sys.pool sys.intervals f v k)
    (second : ∀ k, z ≤ k → k ≤ hi → ¬ Early A sys.pool sys.intervals g t k) :
    Centers.Interval (board A R (arrows sys.pool v)) lo hi := by
  have fits : ∀ k, lo ≤ k → k < hi → Fit sys.pieces k 2 :=
    fun k l r => across vx vy sys.pre ok (by omega) (alive k l (by omega))
      (alive (k+1) (by omega) (by omega))
  apply interval sys.wire.direction fits
  · intro k l r
    rcases Nat.le_total k z with before|after
    · exact pending vx vy labels sys.pre sys.wire sys.part f v (by omega) (alive k l r)
        (first k l before)
    have group : z/h = k/h := by
      apply Overlap.same_group hh after
      intro i zi ik
      exact (surviving vx vy ok (by omega) (alive i (by omega) (by omega))).1
    rw [sender_agreement sys same (by omega) group.symm]
    exact pending vx vy labels sys.pre sys.wire sys.part g t (by omega) (alive k l r)
      (second k after r)
  · rintro x y l q r gap ⟨i,mi,ax⟩ ⟨j,mj,ay⟩
    exact spaced (sys.wire.trimmed v) (ComponentOrder.separated sys.wire v) mi mj ax ay q
      (fun a b c => fits a (by omega) (by omega)) gap
  · intro x y l r a c has head face
    apply head_neighbor vx vy labels ok (surviving vx vy ok (by omega) (alive x l r)).2
      (surviving vx vy ok (by omega) (alive y a c)).2 has head
    rcases face with ⟨q,e⟩ | ⟨q,e⟩
    · exact .inl ⟨q,e,fits y a (by omega)⟩
    · exact .inr ⟨q,e,fits x l (by omega)⟩

end BurntLimit.Rate.Input
