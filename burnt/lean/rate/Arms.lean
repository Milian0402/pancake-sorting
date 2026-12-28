import rate.EdgeCenter

/-!
Comparison of the sender ends of two stretches at a common visit.
The local view suffices to recover the marked tails in both stretches.
For an earlier visit use the same physical side in both trials. For
a current visit the comparison works on opposite sides as well.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Batching Ledger Splices Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies Trimming FinalSteps Mounting

variable {xs ys : Word} {h z x y t k : Nat} {τ : Word → Nat}
    {d : ComponentOrder.View} {u : Word} {fired : List Nat}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

structure Arm (d : ComponentOrder.View) (z x : Nat) : Prop where
  diff : x ≠ z
  valid : ∃ kept,
    Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces kept ∧
    d = ComponentOrder.view A sys.pool kept z
  sender : sends A d.selected x
  zone : ∀ k, min x z ≤ k → k ≤ max x z →
    k < (A).vs.length ∧ k ∉ IdealRows.changes xs ys sys.past D h ∧
      (Late A k ∨ sends A d.selected k)
  clear : ∀ k, min x z < k → k < max x z → FacesNext R x k → ¬ Has A k

structure CurrentArm (d : ComponentOrder.View) (z x : Nat) : Prop extends Arm sys d z x where
  tip : FacesNext R x z → ¬ Has A z

def InwardIf (dir : Nat → Bool) (x y z : Nat) : Prop :=
  min y z < x → x < max y z → (dir x = true ∧ x < z) ∨ (dir x = false ∧ z < x)

theorem arm (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      let live := (s.x fired).live
      Refined s.a.out live s.left.time τ → d = ComponentOrder.view A sys.pool kept z →
      Used live τ t z → Used live τ t x → sends A kept x → x ≠ z →
      (∀ k, min x z < k → k < max x z → Later live τ t k) →
      Arm sys d z x := by
  intro plan w kept good s live ref seen uz ux send diff interior
  let v := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool v = kept := Thinning.selected w good.mem
  obtain ⟨a,ma,la,ta,mz⟩ := uz
  obtain ⟨u,mu,len,le,mx⟩ := ux
  have data (k) (l : min x z ≤ k) (r : k ≤ max x z) :
      k < (A).vs.length ∧ k ∉ IdealRows.changes xs ys sys.past D h ∧
      (Late A k ∨ sends A kept k) := by
    obtain ⟨row,m,hit,late⟩ : ∃ row ∈ live, k ∈ row.map visitIndex ∧
        ¬ Early A sys.pool sys.intervals w.f v k := by
      by_cases atX : k = x
      · subst k
        exact ⟨u,mu,mx,fun e => Nat.lt_irrefl _
          (early_before_all vx vy labels ne hh hn sys test i good.mem s ref mu mx e mu len)⟩
      by_cases atZ : k = z
      · subst k
        exact ⟨a,ma,mz,fun e => Nat.lt_irrefl _
          (early_before_all vx vy labels ne hh hn sys test i good.mem s ref ma mz e ma la)⟩
      obtain ⟨b,mb,after,mk⟩ := interior k (by omega) (by omega)
      exact ⟨b,mb,mk,fun e => Nat.not_lt_of_le (Nat.le_trans le (Nat.le_of_lt after))
        (early_before_all vx vy labels ne hh hn sys test i good.mem s ref mb mk e mu len)⟩
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp hit
    have real := (s.input_sites vx vy good.contacts _ m j mj).2
    have bound : visitIndex j < (A).vs.length := by simpa [Dependencies.input,sites,ids] using real.1
    exact ⟨bound,real.2,read ▸ pending vx vy labels sys.pre sys.wire sys.part w.f v bound real.2 late⟩
  have endlt := (data z (by omega) (by omega)).1
  have observed (k : Nat) (l : min x z ≤ k) (r : k ≤ max x z) :
      sends A kept k → sends A d.selected k := by
    rintro ⟨j,mj,site⟩
    have group := unsplit_group hh good.contacts (data _ l r).1 endlt
      (fun i a b => (data _ (by omega) (by omega)).2.1)
    rw [seen]
    exact ⟨j,(visible sys endlt group site).mpr mj,site⟩
  refine ⟨diff,⟨kept,good.contacts,seen⟩,observed _ (by omega) (by omega) send,?_,?_⟩
  · intro k l r
    obtain ⟨lt,openCut,pure⟩ := data k l r
    exact ⟨lt,openCut,pure.imp_right (observed k l r)⟩
  · intro k l r face
    obtain ⟨b,mb,after,mk⟩ := interior k l r
    obtain ⟨_,_,_,_,_,_,_,_,_,none,_⟩ :=
      live_order vx vy labels ne hh hn sys test order i good s ref mu len mx mb mk send face
        (Nat.le_trans le (Nat.le_of_lt after))
    exact none

theorem current_arm (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      let live := (s.x fired).live
      Refined s.a.out live s.left.time τ → d = ComponentOrder.view A sys.pool kept z →
      u ∈ live → 2 ≤ u.length → z ∈ u.map visitIndex →
      Used live τ (τ u) x → sends A kept x → x ≠ z →
      (∀ k, min x z < k → k < max x z → Later live τ (τ u) k) →
      CurrentArm sys d z x := by
  intro plan w kept good s live ref seen mu len mz ux send diff interior
  refine ⟨arm vx vy labels ne hh hn sys test order i good s ref seen
    ⟨_,mu,len,Nat.le_refl _,mz⟩ ux send diff interior,?_⟩
  intro face
  obtain ⟨a,ma,la,le,mx⟩ := ux
  obtain ⟨_,_,_,_,_,_,_,_,_,none,_⟩ :=
    live_order vx vy labels ne hh hn sys test order i good s ref ma la mx mu mz send face le
  exact none

include vx vy labels in
theorem Arm.interval (m : Arm sys d z x) (n : Arm sys d z y) :
    Centers.Interval (board A R d.selected) (min x y : Nat) (max x y : Nat) := by
  obtain ⟨keep,ok,seen⟩ := m.valid
  have data (k : Nat) (l : min x y ≤ k) (r : k ≤ max x y) :
      k < (A).vs.length ∧ k ∉ IdealRows.changes xs ys sys.past D h ∧
      (Late A k ∨ sends A d.selected k) := by
    by_cases test : min x z ≤ k ∧ k ≤ max x z
    · exact m.zone k test.1 test.2
    exact n.zone k (by omega) (by omega)
  have fits : ∀ k, min x y ≤ k → k < max x y → Fit sys.pieces k 2 :=
    fun k l r => across vx vy sys.pre ok (data _ (by omega) r).1
      (data k l (by omega)).2.1 (data _ (by omega) r).2.1
  have sub : d.selected ⊆ keep := by rw [seen]; exact selected_sub _ _ _ _
  apply Input.interval sys.wire.direction fits
  · exact fun k l r => (data k l r).2.2
  · rintro a b l q r gap ⟨i,mi,ax⟩ ⟨j,mj,ay⟩
    exact spaced (sound_input vx vy labels ok (Reassembly.positioned vy _ _))
      ⟨ok.partition.symm,ok.spacing⟩ (sub mi) (sub mj) ax ay q
      (fun a b c => fits a (by omega) (by omega)) gap
  · intro a b l r x y has head face
    apply head_neighbor vx vy labels ok (surviving vx vy ok (data a l r).1 (data a l r).2.1).2
      (surviving vx vy ok (data b x y).1 (data b x y).2.1).2 has head
    rcases face with ⟨q,e⟩ | ⟨q,e⟩
    · exact .inl ⟨q,e,fits b x (by omega)⟩
    · exact .inr ⟨q,e,fits a l (by omega)⟩

private theorem Arm.center (m : Arm sys d z x) (other : y ≠ z)
    (inner : InwardIf R x y z)
    (limit : (x < z ↔ y < z) ∨ (FacesNext R x z → ¬Has A z)) :
    Centers.Center (board A R d.selected) (min x y : Nat) (max x y : Nat) x := by
  have diff := m.diff
  have live : Has A x := by
    obtain ⟨j,_,hj⟩ := m.sender
    exact ⟨_,hj⟩
  have clear (k : Nat) (l : min x y ≤ k) (r : k ≤ max x y) (face : FacesNext R x k) :
      ¬Has A k := by
    by_cases tip : k = z
    · subst k
      rcases limit with side|tip
      · omega
      exact tip face
    have bet : min x z < k ∧ k < max x z := by
      by_cases point : min y z < x ∧ x < max y z
      · have forward := inner point.1 point.2
        rcases face with ⟨d,_⟩|⟨d,_⟩ <;> simp [d] at forward <;> omega
      rcases face with ⟨_,_⟩|⟨_,_⟩ <;> omega
    exact m.clear k bet.1 bet.2 face
  refine ⟨by omega,by omega,marked.mpr (by simpa using m.sender),?_⟩
  cases dir : R x
  · right
    refine ⟨to_left.mpr (by simpa using And.intro live dir),?_⟩
    by_cases start : x = min x y
    · exact .inl (by omega)
    have no := clear (x-1) (by omega) (by omega) (.inr ⟨dir,by omega⟩)
    exact .inr (by simp [board,show ((x : Int)-1).toNat = x-1 by omega,no])
  · left
    refine ⟨to_right.mpr (by simpa using And.intro live dir),?_⟩
    by_cases fin : x = max x y
    · exact .inl (by omega)
    have no := clear (x+1) (by omega) (by omega) (.inl ⟨dir,rfl⟩)
    exact .inr (by simp [board,show ((x : Int)+1).toNat = x+1 by omega,no])

include vx vy labels in
theorem Arm.same_side (m : Arm sys d z x) (n : Arm sys d z y)
    (side : x < z ↔ y < z) (first : InwardIf R x y z) (second : InwardIf R y x z) :
    x = y := by
  have left := Arm.center sys m n.diff first (.inl side)
  have right := Arm.center sys n m.diff second (.inl side.symm)
  rw [Nat.min_comm y x,Nat.max_comm y x] at right
  exact Int.ofNat_inj.mp (Centers.uniqueCenter (Arm.interval vx vy labels sys m n) left right)

include vx vy labels in
theorem CurrentArm.unique (m : CurrentArm sys d z x) (n : CurrentArm sys d z y)
    (first : InwardIf R x y z) (second : InwardIf R y x z) :
    x = y := by
  have left := Arm.center sys m.toArm n.diff first (.inr m.tip)
  have right := Arm.center sys n.toArm m.diff second (.inr n.tip)
  rw [Nat.min_comm y x,Nat.max_comm y x] at right
  exact Int.ofNat_inj.mp
    (Centers.uniqueCenter (Arm.interval vx vy labels sys m.toArm n.toArm) left right)

end BurntLimit.Rate.Input
