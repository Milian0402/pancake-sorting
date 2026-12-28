import rate.Follow

/-!
A link within a live input row has the terminal at one end. Starting
at a second sender would either meet another sender on the same
segment or reuse a sender from an earlier row.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies FinalSteps Mounting

variable {ws : Splices.Chain} {t : Nat} {τ : Word → Nat} {p q : Int}

theorem Passage.reverse (pass : Passage ws τ t p q) : Passage ws τ t (-q) (-p) := by
  intro P later before seed
  rw [Int.neg_neg] at seed
  apply Classical.byContradiction
  intro no
  exact pass (fun k => ¬P k) (fun _ m after _ hit => not_congr (later _ m after _ hit))
    (fun _ m old _ _ pair => not_congr (before _ m old _ _ pair)) no seed

variable {xs ys : Word} {h z : Nat} {u : Word} {d : ComponentOrder.View}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "U" => forwardWord sys d z

theorem orient_pass (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    d = ComponentOrder.view A sys.pool kept z → (∃ x qs, Whole A kept ⟨x,z,qs⟩) →
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    u = (if (ComponentOrder.choose test d).sign z then U else turn U) →
    p.natAbs ∈ u.map Int.natAbs → q.natAbs ∈ u.map Int.natAbs →
    p.natAbs ≠ q.natAbs → Passage live τ (τ u) p q →
      (visitIndex p = z ∧ sends A kept (visitIndex q)) ∨
      (visitIndex q = z ∧ sends A kept (visitIndex p)) := by
  intro plan w kept good s seen run live ref mu len eq mp mq diff pass
  obtain ⟨x,qs,whole⟩ := run
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have sound := sys.wire.ok.sub sub
  have eqU : U = (Wiring.red qs z).map (senderName (facing sys.wire.ok).choose) := by
    rw [seen,forwardWord]
    exact canonical_eq sys.wire.pos sound _ (Nat.lt_of_lt_of_le whole.inside sys.wire.inside) _ whole
  have info (a : Int) (m : a.natAbs ∈ u.map Int.natAbs) :
      a ≠ 0 ∧ visitIndex a ∈ u.map visitIndex := by
    obtain ⟨b,mb,e⟩ := List.mem_map.mp m
    have nz := (s.input_sites vx vy good.contacts _ mu b mb).1
    exact ⟨by omega,List.mem_map.mpr ⟨b,mb,by simp [visitIndex,e]⟩⟩
  obtain ⟨np,ip⟩ := info p mp
  obtain ⟨nq,iq⟩ := info q mq
  have distinct : visitIndex p ≠ visitIndex q := by unfold visitIndex; omega
  have neg (k : Int) : visitIndex (-k) = visitIndex k := by simp [visitIndex]
  have send (k : Nat) (m : k ∈ u.map visitIndex) (nz : k ≠ z) : sends A kept k := by
    have present : k ∈ Wiring.red qs z := by
      rw [eq,eqU] at m
      split at m <;> simpa [turn,List.map_reverse,Function.comp_def,neg] using m
    have lastAt := ((whole.member sound sys.wire.pos).mp present).2
    exact sends_of_last_ne sys.wire.pos sound (by rwa [lastAt])
  by_cases left : visitIndex p = z
  · exact .inl ⟨left,send _ iq (by omega)⟩
  have sp := send _ ip left
  by_cases right : visitIndex q = z
  · exact .inr ⟨right,sp⟩
  have sq := send _ iq right
  have walk := follows vx vy labels ne hh hn sys test order i good s ref mu len iq sq pass
  have front : visitIndex (-p) ∈ u.map visitIndex := by rwa [neg]
  have source : sends A kept (visitIndex (-p)) := by rwa [neg]
  cases walk with
  | stop seg =>
    have same := separated_senders vx vy labels ne hh hn sys test order i good s ref
      ⟨u,mu,len,Nat.le_refl _,front⟩ source ⟨u,mu,len,Nat.le_refl _,iq⟩ sq
      (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2 seg
    exact (distinct ((neg p).symm.trans same)).elim
  | step seg jump _ =>
    obtain ⟨a,j,_,edge,⟨v,mv,long,old,ma,_⟩,rfl,_⟩ := jump
    have same := separated_senders vx vy labels ne hh hn sys test order i good s ref
      ⟨u,mu,len,Nat.le_refl _,front⟩ source ⟨v,mv,long,Nat.le_of_lt old,ma⟩ ⟨j,edge.1,edge.2.1⟩
      (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2 seg
    subst a
    have valid := s.a.single_use (active_ports vx vy good.contacts)
    have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
      ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
    exact (past_disjoint nd ⟨v,mv,long,old,ma⟩ ⟨u,mu,Nat.le_refl _,front⟩).elim

end BurntLimit.Rate.Input
