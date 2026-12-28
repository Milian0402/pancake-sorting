import rate.EdgeCenter

/-!
A previously executed sender facing a later terminal must have started
a cycle if the intervening cuts are still pending. The terminal cannot
present its selected head toward that sender, even when the head
belongs to a different contact.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies FinalSteps Mounting Trimming
open scoped Classical

variable {xs ys : Word} {h x y z i j lo hi a t : Nat} {u v : Word} {τ : Word → Nat}
    {fired keep : List Nat} {B : Board} {right : Nat → Bool} {ps : List Piece}

private theorem after {rows : List Nat} (nd : rows.Nodup) (mz : z ∈ rows)
    (le : rows.idxOf y ≤ rows.idxOf z) : z ∈ rows.drop (rows.idxOf y) := by
  obtain ⟨k,atZ⟩ := List.mem_iff_getElem?.mp mz
  rw [ComponentOrder.rank nd atZ] at le
  apply List.mem_of_getElem? (i := k-rows.idxOf y)
  rw [List.getElem?_drop,Nat.add_sub_of_le le,atZ]

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

theorem suffix_member (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let y := Dependencies.last A kept x
    let rows := (ComponentOrder.choose test (ComponentOrder.view A sys.pool kept y)).rows
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      let live := (s.x fired).live
      Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
      z ∈ u.map visitIndex → Terminal A kept z → Past live τ (τ u) x →
      Connected (sys.pool.graph kept) y z →
      z ∈ rows.drop (rows.idxOf y) := by
  intro plan w kept y rows good s live ref mu len mz term past conn
  obtain ⟨v,mv,long,lt,mx⟩ := past
  obtain ⟨my,ty,_⟩ := row_terminal vx vy labels ne hh hn sys test i good s mv long mx
  have inside : z < (A).vs.length := by
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mz
    simpa [Dependencies.input,sites,ids] using (s.input_sites vx vy good.contacts fired mu a ma).2.1
  let chosen := ComponentOrder.choose test (ComponentOrder.view A sys.pool kept y)
  have nd : rows.Nodup := chosen.perm.symm.nodup (ComponentOrder.clean _ _ _)
  have inRows : z ∈ rows := chosen.perm.symm.subset (ComponentOrder.mem.mpr
    ⟨Nat.lt_of_lt_of_le inside sys.wire.inside,conn⟩)
  apply after nd inRows
  by_cases eq : y = z
  · rw [eq]; exact Nat.le_refl _
  exact Nat.le_of_lt ((chronology vx vy labels ne hh hn sys test i good s ref mv long my ty
    mu len mz term conn eq).mp lt)

theorem jump_safety (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      let live := (s.x fired).live
      Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
      z ∈ u.map visitIndex → Terminal A kept z → Past live τ (τ u) x → sends A kept x →
      ((R x = true ∧ x < z) ∨ (R x = false ∧ z < x)) →
      (∀ k, min x z < k → k < max x z → Later live τ (τ u) k) →
      Connected (sys.pool.graph kept) (Dependencies.last A kept x) z →
      j ∈ kept → At A z (headSlot D j) →
      Dependencies.side xs ys sys.past z (!(R x)) ≠ some (headSlot D j) := by
  intro plan w kept good s live ref mu len mz term past send toward span conn sel atZ receive
  have sound : Sound A kept h := sound_input vx vy labels good.contacts (Reassembly.positioned vy _ _)
  have current := suffix_member vx vy labels ne hh hn sys test i good s ref mu len mz term past conn
  obtain ⟨a,ma,la,earlier,mx⟩ := past
  let t := neighbor R x
  have face : (R x = true ∧ t = x+1) ∨ (R x = false ∧ x = t+1) := by
    rcases toward with l|r
    · exact .inl ⟨l.1,by simp [t,neighbor,l.1]⟩
    exact .inr ⟨r.1,by simp [t,neighbor,r.1];omega⟩
  have range : min x z ≤ t ∧ t ≤ max x z := by
    rcases toward with ⟨d,l⟩|⟨d,l⟩ <;> simp [t,neighbor,d] <;> omega
  have step (k) (l : min x z ≤ k) (r : k ≤ max x z) : Remaining live τ (τ a) k := by
    by_cases first : x = k
    · exact ⟨a,ma,Nat.le_refl _,first ▸ mx⟩
    by_cases last : z = k
    · exact ⟨u,mu,Nat.le_of_lt earlier,last ▸ mz⟩
    obtain ⟨v,mv,le,mk⟩ := span k (by omega) (by omega)
    exact ⟨v,mv,by omega,mk⟩
  obtain ⟨v,mv,le,mt⟩ := step t range.1 range.2
  obtain ⟨k,rest,block,arc,suffix,hit,none,_,_,pure,unused,_⟩ :=
    live_order vx vy labels ne hh hn sys test order i good s ref ma la mx mv mt send face le
  have distinct : z ≠ t := by
    intro eq
    rw [eq] at receive
    cases receive.symm.trans unused
  have noTail : ¬ Has A z := by
    rintro ⟨l,tail⟩
    have norm : normal D (siteAt A z) := by
      obtain ⟨c,mc,m⟩ := atZ
      rw [siteAt,mc]
      exact sound.normal c (List.mem_of_getElem? mc) _ m sel
    have dir := (double_data norm atZ tail).2.1
    have opposite : R z = R x := by
      by_cases eq : R z = R x
      · exact eq
      have diff : R z = !(R x) := by
        cases a : R z <;> cases b : R x <;> first | rfl | exact (eq (a.trans b.symm)).elim
      rw [diff,receive] at dir
      have clash := Option.some.inj dir
      simp [headSlot,tailSlot] at clash
      exact False.elim (by simp [clash.1] at clash)
    have iv := trial_interval vx vy labels ne hh hn sys test i good s ref ma la
      (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)) step
    have center := center_of_block (lo := min x z) (hi := max x z) block pure (by omega) (by omega)
    have into := Centers.pointIn iv center
    rcases toward with ⟨d,r⟩|⟨d,r⟩
    · exact into.2 z (by omega) (by omega)
        (to_right.mpr (by simpa using And.intro (show Has A z from ⟨_,tail⟩) (opposite.trans d)))
    exact into.1 z (by omega) (by omega)
      (to_left.mpr (by simpa using And.intro (show Has A z from ⟨_,tail⟩) (opposite.trans d)))
  have nd := (suffix_ranked sys test order suffix).2
  rw [suffix] at current
  obtain ⟨arc,hit,_,_⟩ := successor_of_blocked nd none current
  rw [sys.pre.graph] at hit
  obtain ⟨b,partner,_⟩ := Dependencies.edge hit
  let l := min (min x z) b
  let r := max (max x z) b
  have iv : Centers.Interval (board A R kept) l r := by
    apply extend_sender vx vy labels ne hh hn sys test i good s ref ma la
    intro v lb br
    by_cases eq : b = v
    · subst v
      exact .inr ⟨_,partner.picked,partner.loc⟩
    left
    rcases partner.face with ⟨_,e,_⟩|⟨_,e,_⟩ <;> apply step <;> omega
  have first := center_of_block (lo := l) (hi := r) block pure (by unfold l;omega) (by unfold r;omega)
  have last := center_of_block (lo := l) (hi := r) partner noTail (by unfold l;omega) (by unfold r;omega)
  have same : x = b := Int.ofNat_inj.mp (Centers.uniqueCenter iv first last)
  subst b
  apply distinct
  rcases partner.face with ⟨a,e,_⟩|⟨a,e,_⟩ <;>
    rcases face with ⟨q,f⟩|⟨q,f⟩ <;> first | omega | contradiction

end BurntLimit.Rate.Input
