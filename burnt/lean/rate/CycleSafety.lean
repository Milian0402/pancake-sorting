import rate.LiveOrder
import rate.FreeTrial

/-!
A link running straight through pending cuts cannot realize a row
contact, even for the first row of a dependency cycle. An attempted
contact points into the interval from a center. A double receiving
site would point outwards. A pure receiving site has a blocking
partner of its own, giving a second center unless it is the very
partner whose unused slot faces the sender.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies FinalSteps Mounting
open scoped Classical

variable {xs ys : Word} {h x y z i j lo hi a t : Nat} {u : Word} {τ : Word → Nat}
    {fired keep : List Nat} {B : Board} {right : Nat → Bool} {ps : List Piece}

theorem center_of_block (block : Dependencies.Blocks B ps right keep y x j)
    (pure : ¬ Has B y) (l : lo ≤ x) (r : x ≤ hi) :
    Centers.Center (board B right keep) lo hi x := by
  have sender : sends B keep x := ⟨j,block.picked,block.loc⟩
  have live : Has B x := ⟨_,block.loc⟩
  have missing : (board B right keep).tail y = none := by simp [board,pure]
  refine ⟨by omega,by omega,marked.mpr (by simpa),?_⟩
  rcases block.face with ⟨dir,eq,_⟩|⟨dir,eq,_⟩
  · exact .inl ⟨to_right.mpr (by simpa using And.intro live dir),.inr (by rwa [← show (y:Int) = x+1 by omega])⟩
  exact .inr ⟨to_left.mpr (by simpa using And.intro live dir),.inr (by rwa [← show (y:Int) = (x:Int)-1 by omega])⟩

private theorem target_terminal (sound : Sound B keep h) (hp : 0 < h)
    (send : Edge B keep x i y) (pure : ¬Has B y) :
    Dependencies.last B keep x = y := by
  obtain ⟨term,n,path⟩ := stops hp sound x
  generalize Dependencies.last B keep x = v at term path ⊢
  cases path with
  | done => exact (term ⟨_,_,send⟩).elim
  | step edge tail =>
    have eq := (forward sound send edge).2
    subst y
    cases tail with
    | done => rfl
    | step e _ => exact (pure ⟨_,e.2.1⟩).elim

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

/-- Include a neighboring sender, whether or not its row survived
thinning. Its own marked tail witnesses the interval condition. -/
theorem extend_sender (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      let live := (s.x fired).live
      Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
      ∀ lo hi, (∀ k, lo ≤ k → k ≤ hi → Remaining live τ (τ u) k ∨ sends A kept k) →
      Centers.Interval (board A R kept) lo hi := by
  intro plan w kept good s live ref mu len lo hi pendingOr
  let v := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool v = kept := Thinning.selected w good.mem
  have sound : Sound A kept h := sound_input vx vy labels good.contacts (Reassembly.positioned vy _ _)
  have data (k) (l : lo ≤ k) (r : k ≤ hi) :
      k < (A).vs.length ∧ k ∉ IdealRows.changes xs ys sys.past D h ∧
        (Late A k ∨ sends A kept k) := by
    rcases pendingOr k l r with ⟨row,m,after,hit⟩|sender
    · have saved := hit
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hit
      have real := (s.input_sites vx vy good.contacts fired m a ma).2
      have lt : visitIndex a < (A).vs.length := by simpa [Dependencies.input,sites,ids] using real.1
      refine ⟨lt,real.2,?_⟩
      rw [← read]
      exact pending vx vy labels sys.pre sys.wire sys.part w.f v lt real.2
        (fun early => Nat.not_lt_of_le after
          (early_before_all vx vy labels ne hh hn sys test i good.mem s ref m saved early mu len))
    · refine ⟨?_,?_,.inr sender⟩
      · obtain ⟨_,_,_,hit,_⟩ := sender
        exact (List.getElem?_eq_some_iff.mp hit).choose
      obtain ⟨j,mj,atJ⟩ := sender
      rw [IdealRows.changes_eq good.contacts]
      exact fun m => Bool.noConfusion ((IdealRows.real good.contacts atJ mj).symm.trans
        (List.mem_filter.mp m).2)
  have fits : ∀ k, lo ≤ k → k < hi → Fit sys.pieces k 2 :=
    fun k l r => across vx vy sys.pre good.contacts (data _ (by omega) r).1
      (data k l (by omega)).2.1 (data _ (by omega) r).2.1
  apply interval sys.wire.direction fits
  · exact fun k l r => (data k l r).2.2
  · rintro a b l q r gap ⟨i,mi,ax⟩ ⟨j,mj,ay⟩
    exact spaced sound ⟨good.contacts.partition.symm,good.contacts.spacing⟩ mi mj ax ay q
      (fun a b c => fits a (by omega) (by omega)) gap
  · intro a b l r x y has head face
    apply head_neighbor vx vy labels good.contacts
      (surviving vx vy good.contacts (data a l r).1 (data a l r).2.1).2
      (surviving vx vy good.contacts (data b x y).1 (data b x y).2.1).2 has head
    rcases face with ⟨q,e⟩ | ⟨q,e⟩
    · exact .inl ⟨q,e,fits b x (by omega)⟩
    · exact .inr ⟨q,e,fits a l (by omega)⟩

private theorem contact_impossible (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      let live := (s.x fired).live
      Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
      x ∈ u.map visitIndex → Edge A kept x j y →
      ((R x = true ∧ x < y) ∨ (R x = false ∧ y < x)) →
      Dependencies.side xs ys sys.past y (!(R x)) = some (headSlot D j) →
      (∀ k, min x y ≤ k → k ≤ max x y → Remaining live τ (τ u) k) → False := by
  intro plan w kept good s live ref mu len mx edge toward receive span
  have sound : Sound A kept h := sound_input vx vy labels good.contacts (Reassembly.positioned vy _ _)
  let t := neighbor R x
  have face : (R x = true ∧ t = x+1) ∨ (R x = false ∧ x = t+1) := by
    rcases toward with l|r
    · exact .inl ⟨l.1,by simp [t,neighbor,l.1]⟩
    exact .inr ⟨r.1,by simp [t,neighbor,r.1];omega⟩
  have range : min x y ≤ t ∧ t ≤ max x y := by
    rcases toward with ⟨d,l⟩|⟨d,l⟩ <;> simp [t,neighbor,d] <;> omega
  obtain ⟨v,mv,le,mt⟩ := span t range.1 range.2
  obtain ⟨k,rest,block,arc,suffix,hit,none,_,_,pure,unused,_⟩ :=
    live_order vx vy labels ne hh hn sys test order i good s ref mu len mx mv mt
      ⟨j,edge.1,edge.2.1⟩ face le
  have distinct : y ≠ t := by
    intro eq
    rw [eq] at receive
    cases receive.symm.trans unused
  have noTail : ¬ Has A y := by
    rintro ⟨l,tail⟩
    have norm : normal D (siteAt A y) := by
      obtain ⟨a,ma,m⟩ := edge.2.2
      rw [siteAt,ma]
      exact sound.normal a (List.mem_of_getElem? ma) _ m edge.1
    have dir := (double_data norm edge.2.2 tail).2.1
    have opposite : R y = R x := by
      by_cases eq : R y = R x
      · exact eq
      have diff : R y = !(R x) := by
        cases a : R y <;> cases b : R x <;> first | rfl | exact (eq (a.trans b.symm)).elim
      rw [diff,receive] at dir
      have clash := Option.some.inj dir
      simp [headSlot,tailSlot] at clash
      exact False.elim (by simp [clash.1] at clash)
    have iv := trial_interval vx vy labels ne hh hn sys test i good s ref mu len
      (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)) span
    have center := center_of_block (lo := min x y) (hi := max x y) block pure (by omega) (by omega)
    have into := Centers.pointIn iv center
    rcases toward with ⟨d,r⟩|⟨d,r⟩
    · exact into.2 y (by omega) (by omega)
        (to_right.mpr (by simpa using And.intro (show Has A y from ⟨_,tail⟩) (opposite.trans d)))
    exact into.1 y (by omega) (by omega)
      (to_left.mpr (by simpa using And.intro (show Has A y from ⟨_,tail⟩) (opposite.trans d)))
  have sink := target_terminal sound sys.wire.pos edge noTail
  have nd := (suffix_ranked sys test order suffix).2
  obtain ⟨arc,hit,_,_⟩ := successor_of_blocked nd none (List.mem_cons_self ..)
  rw [sink,sys.pre.graph] at hit
  obtain ⟨a,partner,_⟩ := Dependencies.edge hit
  let l := min (min x y) a
  let r := max (max x y) a
  have iv : Centers.Interval (board A R kept) l r := by
    apply extend_sender vx vy labels ne hh hn sys test i good s ref mu len
    intro b lb br
    by_cases eq : a = b
    · subst b
      exact .inr ⟨_,partner.picked,partner.loc⟩
    left
    rcases partner.face with ⟨_,e,_⟩|⟨_,e,_⟩ <;> apply span <;> omega
  have first := center_of_block (lo := l) (hi := r) block pure (by unfold l;omega) (by unfold r;omega)
  have last := center_of_block (lo := l) (hi := r) partner noTail (by unfold l;omega) (by unfold r;omega)
  have same : x = a := Int.ofNat_inj.mp (Centers.uniqueCenter iv first last)
  subst a
  apply distinct
  rcases partner.face with ⟨a,e,_⟩|⟨a,e,_⟩ <;>
    rcases face with ⟨q,f⟩|⟨q,f⟩ <;> first | omega | contradiction

variable {d : ComponentOrder.View} {p q : Int}
local notation "U" => forwardWord sys d z

theorem next_contact {dir : Nat → Bool} {qs : List Link}
    (path : StringOf B keep x z qs)
    (adj : (p,q) ∈ directed ((Wiring.red qs z).map (senderName dir))) :
    ∃ j, Edge B keep (visitIndex p) j (visitIndex q) ∧
      dir (visitIndex p) = decide (p < 0) ∧ dir (visitIndex q) = decide (q < 0) := by
  have sign (k : Nat) : dir k = decide (senderName dir k < 0) := by
    cases e : dir k <;> simp [senderName,PhaseRows.name,e] <;> omega
  induction path with
  | point => contradiction
  | @next x i y z qs edge tail ih =>
    have front : ∃ rest, (Wiring.red qs z).map (senderName dir) = senderName dir y :: rest := by
      cases tail <;> exact ⟨_,rfl⟩
    obtain ⟨rest,h⟩ := front
    change (p,q) ∈ directed (senderName dir x :: (Wiring.red qs z).map (senderName dir)) at adj
    rw [h,directed] at adj
    rcases List.mem_cons.mp adj with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [sender_index,sender_index]
      exact ⟨i,edge,sign _,sign _⟩
    exact ih (by rwa [h])

theorem safe_straight (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    d = ComponentOrder.view A sys.pool kept z → (∃ x qs, Whole A kept ⟨x,z,qs⟩) →
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    u = (if (ComponentOrder.choose test d).sign z then U else turn U) →
    p.natAbs ∈ u.map Int.natAbs → q.natAbs ∈ u.map Int.natAbs →
    visitIndex p < visitIndex q → Straight live τ (τ u) p q →
    (-p,-q) ∉ directed U ∧ (q,p) ∉ directed U := by
  intro plan w kept good s seen run live ref mu len _ mp mq lt pass
  obtain ⟨x,qs,whole⟩ := run
  have valid := s.a.single_use (active_ports vx vy good.contacts)
  have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
    ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
  have info (a : Int) (m : a.natAbs ∈ u.map Int.natAbs) :
      a ≠ 0 ∧ visitIndex a ∈ u.map visitIndex := by
    obtain ⟨b,mb,e⟩ := List.mem_map.mp m
    have nz := (s.input_sites vx vy good.contacts _ mu b mb).1
    exact ⟨by omega,List.mem_map.mpr ⟨b,mb,by simp [visitIndex,e]⟩⟩
  obtain ⟨_,ip⟩ := info p mp
  obtain ⟨nq,iq⟩ := info q mq
  obtain ⟨pos,lt',_,span⟩ := pass.ordered nd mu mp mq nq lt
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  let dir := (facing sys.wire.ok).choose
  have eqU : U = (Wiring.red qs z).map (senderName dir) := by
    rw [seen,forwardWord]
    exact canonical_eq sys.wire.pos (sys.wire.ok.sub sub) _ (Nat.lt_of_lt_of_le whole.inside sys.wire.inside) _ whole
  have deny (a b : Int) (mx : visitIndex a ∈ u.map visitIndex)
      (toward : (a < 0 ∧ b < 0 ∧ visitIndex a < visitIndex b) ∨
        (0 < a ∧ 0 < b ∧ visitIndex b < visitIndex a))
      (range : ∀ k, min (visitIndex a) (visitIndex b) ≤ k →
        k ≤ max (visitIndex a) (visitIndex b) → Remaining live τ (τ u) k)
      (adj : (a,b) ∈ directed U) : False := by
    rw [eqU] at adj
    obtain ⟨j,edge,left,right⟩ := next_contact whole.walk adj
    have sel : Edge A (available sys.pool) (visitIndex a) j (visitIndex b) := ⟨sub edge.1,edge.2⟩
    have send := (facing sys.wire.ok).choose_spec.out _ _ _ sel
    have head := (facing sys.wire.ok).choose_spec.incoming _ _ _ sel
    have norm : normal D (siteAt A (visitIndex a)) := by
      obtain ⟨site,hit,m⟩ := sel.2.1
      rw [siteAt,hit]
      exact sys.wire.ok.normal site (List.mem_of_getElem? hit) _ m sel.1
    have dir' : R (visitIndex a) = dir (visitIndex a) :=
      (tail_direction norm send (by simp [tailSlot,onRight])).2
    apply contact_impossible vx vy labels ne hh hn sys test order i good s ref mu len mx edge _ _ range
    · rw [dir',left]
      rcases toward with l|r
      · exact .inl ⟨decide_eq_true l.1,l.2.2⟩
      exact .inr ⟨decide_eq_false (by omega),r.2.2⟩
    · have eq : dir (visitIndex a) = dir (visitIndex b) := by
        rw [left,right]
        rcases toward with l|r
        · rw [decide_eq_true l.1,decide_eq_true l.2.1]
        rw [decide_eq_false (by omega),decide_eq_false (by omega)]
      rw [dir',eq]
      exact head
  have neg (k : Int) : visitIndex (-k) = visitIndex k := by simp [visitIndex]
  constructor
  · exact deny _ _ (by rwa [neg]) (.inl ⟨by omega,by omega,by rwa [neg,neg]⟩)
      (fun k a b => span k (by rw [neg,neg] at a;omega) (by rw [neg,neg] at b;omega))
  exact deny _ _ iq (.inr ⟨by omega,pos,lt⟩) (fun k a b => span k (by omega) (by omega))

end BurntLimit.Rate.Input
