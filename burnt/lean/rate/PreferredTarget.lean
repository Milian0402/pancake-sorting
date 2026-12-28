import rate.TimedTests
import rate.ClearSlots
import rate.PhaseSplit
import rate.Transit
import rate.PhasePrefix

/-!
The second input of a preferred pair cannot be reached from either
side of the first cut in the unjoined inventory. Use an arbitrary
prefix of that phase, with the current cuts exposed.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Ledger Splices Phases Incidences Reassembly
open Tally Payment Batching
variable {blue base : Edges} {out : Int → Int} {ws ds ts : Chain} {τ : Word → Nat}
    {n : Nat} {p q : Int} {s t : Slot} {w : Phases.Setting} {k : Phases.Kind}

theorem preferred_target (stable : PhaseRows.Stable blue ds w k ts) (real : Scan.Pieces ts)
    (left : Live blue ds s) (right : Live blue ds t)
    (ne : s.1 ≠ t.1) (nd : (blue.flatMap ports).Nodup)
    (seen : Orientation.present ts (atCut blue s.1)) (seen' : Orientation.present ts (atCut blue t.1))
    (pref : PhaseRows.Preferred (Orientation.display blue ds) w k s t)
    (inside : ∀ a b, EdgeAt base (PhaseRows.out blue) ws τ n (a,b) → (a,b) ∈ ts.flatMap bonds)
    (clear : ∀ e, EdgeAt base (PhaseRows.out blue) ws τ n e →
      e ∉ Tally.both [atCut blue s.1,atCut blue t.1])
    (hp : p.natAbs = (PhaseRows.name s).natAbs) :
    ¬LinkedAt base (PhaseRows.out blue) ws τ n p (PhaseRows.name t) := by
  intro path
  obtain ⟨us,ok,r,perm,bounds⟩ := phase_split stable real left right ne nd seen seen'
  have sub : ∀ a b, EdgeAt base (PhaseRows.out blue) ws τ n (a,b) → (a,b) ∈ us.flatMap bonds :=
    fun a b m => (List.mem_append.mp (perm.subset (inside _ _ m))).resolve_left (clear _ m)
  obtain ⟨u,first,eq⟩ : ∃ u : Slot, u.1 = s.1 ∧ PhaseRows.name u = -p := by
    rcases Int.natAbs_eq_natAbs_iff.mp hp with rfl|rfl
    · exact ⟨PhaseRows.opposite s,rfl,PhaseRows.name_opp s⟩
    · exact ⟨s,rfl,by simp⟩
  have x : Live blue ds u := by unfold Live;rw [first];exact left
  have e : endpoint blue u = -PhaseRows.out blue (-p) := by
    rw [← eq,PhaseRows.output,Int.neg_neg]
  have z : endpoint blue t = -PhaseRows.out blue (PhaseRows.name t) := by
    rw [PhaseRows.output,Int.neg_neg]
  have link := linked_transit path ok r sub x right e z (first ▸ ne) nd
    (bounds _ (.inl first)) (bounds _ (.inr rfl))
  exact pref.output first link rfl

variable {xs ys : Word} {N h : Nat} {past : List Phase} {phase : Phase}
    {rs rest : List Request} {r : Request} {i j : Int}

def PrefixEdges (blue : Edges) (ds : Chain) (rs : List Request) (e : Int × Int) :=
  e ∈ ds.flatMap bonds ++ (rs.map (contact blue)).flatMap PhaseRows.both ∧
  e ∉ (rs.flatMap Phases.cuts).flatMap (fun n => PhaseRows.both (atCut blue n))

theorem prefix_target (vy : Valid ys) (ne : ys ≠ [])
    (trace : Trace (readout xs ys) (requests xs ys) N h past)
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) phase)
    (order : (rs ++ r::rest).Perm phase.pairs)
    (plan : [i,j] = PhaseRows.plan (readout xs ys past) phase r)
    (inside : ∀ e, EdgeAt base (PhaseRows.out (residual ys xs)) ws τ n e →
      PrefixEdges (residual ys xs) (target xs ys past) rs e)
    (clear : ∀ e, EdgeAt base (PhaseRows.out (residual ys xs)) ws τ n e →
      e ∉ openings (PhaseRows.out (residual ys xs)) [i,j]) (hp : p.natAbs = i.natAbs) :
    ¬LinkedAt base (PhaseRows.out (residual ys xs)) ws τ n p (-j) := by
  let blue := residual ys xs
  have nd : (blue.flatMap ports).Nodup := (List.nodup_append.mp (unique_ports vy xs)).2.1
  obtain ⟨ts,mo,stable,real,lft,rgt,u,v⟩ := phase_prefix vy ne trace sel order
  have sub : ∀ a b, EdgeAt base (PhaseRows.out blue) ws τ n (a,b) → (a,b) ∈ ts.flatMap bonds := by
    intro a b e
    have m := inside _ e
    exact (List.mem_append.mp ((PhaseRows.conservation mo).symm.subset m.1)).resolve_right m.2
  have fresh : ∀ e, EdgeAt base (PhaseRows.out blue) ws τ n e →
      e ∉ Tally.both [atCut blue r.a.1,atCut blue r.b.1] := by
    intro e edge m
    apply clear e edge
    rw [plan]
    exact (PhaseRows.plan_open _ _ _ _).symm.subset m
  have mr := order.subset (List.mem_append_right _ (.head _))
  have distinct : r.a.1 ≠ r.b.1 := (List.nodup_cons.mp
    ((List.pairwise_flatMap.mp sel.disjoint).1 _ mr)).1 ∘ List.mem_singleton.mpr
  have allowed := classify (Orientation.ordered nd (target xs ys past)) sel.good (sel.uniform r mr)
  rw [PhaseRows.plan] at plan
  split at plan
  · rename_i pref
    obtain ⟨rfl,jj⟩ := List.cons.inj plan
    rw [List.singleton_inj.mp jj,Int.neg_neg]
    exact preferred_target stable real lft rgt distinct nd u v pref sub fresh hp
  · rename_i other
    obtain ⟨rfl,jj⟩ := List.cons.inj plan
    rw [List.singleton_inj.mp jj,Int.neg_neg]
    have pref := (PhaseRows.preferred (positioned vy xs past) allowed distinct).resolve_left other
    apply preferred_target stable real rgt lft distinct.symm nd v u pref sub _ hp
    intro e me m
    exact fresh e me ((List.Perm.swap _ _ []).flatMap_right PhaseRows.both |>.subset <| m)

/-- Check membership against the initial bonds of a phase, the cuts
already consumed in it, and its installed requests. -/
def ByPhase (xs ys : Word) (fixed : Edges) (ws : Chain) (c : Int → Nat) : Prop :=
  let out := PhaseRows.out (residual ys xs)
  ∀ τ, Refined out ws c τ → ∀ i j, [i,j] ∈ ws →
    ∃ (N h : Nat) (past : List Phase) (phase : Phase) (rs : List Request)
      (r : Request) (rest : List Request),
      Trace (readout xs ys) (requests xs ys) N h past ∧
      Selected (readout xs ys past) (remaining (requests xs ys) past) phase ∧
      (rs ++ r::rest).Perm phase.pairs ∧
      [i,j] = PhaseRows.plan (readout xs ys past) phase r ∧
      ∀ e, EdgeAt fixed out ws τ (τ [i,j]) e → PrefixEdges (residual ys xs) (target xs ys past) rs e

theorem ByPhase.target {free goal more kept : Edges}
    {a : Roster free goal h} {x : Trim a} {c : Int → Nat}
    (check : ByPhase xs ys (base ++ Tally.both kept) x.live c)
    (vy : Valid ys) (ne : ys ≠ []) (l : Displayed ys x more base kept)
    (out : a.out = PhaseRows.out (residual ys xs)) :
    TargetsOK (base ++ Tally.both kept) a.out x.live c := by
  rw [out]
  intro τ ord i j mem p hp
  obtain ⟨N,h,past,phase,rs,r,rest,trace,sel,perm,plan,sub⟩ := check τ ord i j mem
  apply prefix_target vy ne trace sel perm plan sub _ hp
  have clear := clear_slots l vy mem τ
  rw [out] at clear
  exact clear

end BurntLimit.Rate.Mounting
