import rate.Unjoined
import rate.PhaseSplit

/-!
Run any ordered prefix of a selected phase. Its contacts respect the
same initial display, and both cuts of the next request survive.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Ledger Splices Phases Incidences Orientation Reassembly

variable {xs ys : Word} {N h : Nat} {past : List Phase} {p : Phase}
    {rs rest : List Request} {r : Request} {blue : Edges} {ds ts : Chain}

theorem split_order {plan : Request → Word}
    (run : PhaseRows.Schedule blue plan ds (rs ++ rest) ts) :
    ∃ ms, PhaseRows.Schedule blue plan ds rs ms ∧ PhaseRows.Schedule blue plan ms rest ts := by
  induction rs generalizing ds with
  | nil => exact ⟨ds,.done,run⟩
  | cons r rs ih =>
    cases run with
    | step ready move more =>
      obtain ⟨ms,first,last⟩ := ih more
      exact ⟨ms,.step ready move first,last⟩

theorem present_after {is : List Nat} {es : Edges} {i : Nat}
    (m : Motion blue ds is es ts) (nd : (blue.flatMap ports).Nodup)
    (hi : i ∈ ids blue) (fresh : i ∉ is) (old : present ds (atCut blue i)) :
    present ts (atCut blue i) := by
  refine m.keeps ?_ (.inl old)
  intro j mj hj
  have ne : i ≠ j := fun eq => fresh (eq.symm ▸ mj)
  constructor
  · intro eq
    exact ne (congrArg Prod.fst (endpoint_inj nd (s := (i,true)) (t := (j,true))
      (mem_names.mpr hi) (mem_names.mpr hj) (by simp [endpoint,eq])))
  · intro eq
    exact ne (congrArg Prod.fst (endpoint_inj nd (s := (i,true)) (t := (j,false))
      (mem_names.mpr hi) (mem_names.mpr hj) (by simp [endpoint,eq,Orientation.turn])))

theorem target_pieces (vy : Valid ys) (ne : ys ≠ [])
    (trace : Trace (readout xs ys) (requests xs ys) N h past) :
    Scan.Pieces (target xs ys past) := by
  obtain ⟨_,_,m⟩ := (realized vy trace).1.account
  exact after_motion m ⟨by simpa using vy,by simpa using ne⟩

theorem selected_live (vy : Valid ys)
    (trace : Trace (readout xs ys) (requests xs ys) N h past)
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) p)
    {s : Slot} (mem : s ∈ p.pairs.flatMap slots) :
    Live (residual ys xs) (target xs ys past) s := by
  have alive := phase_live sel mem
  exact ⟨(List.mem_filter.mp (List.mem_filter.mp alive).1).1,
    ((realized vy trace).1.covers vy trace).live _ alive⟩

theorem phase_prefix (vy : Valid ys) (ne : ys ≠ [])
    (trace : Trace (readout xs ys) (requests xs ys) N h past)
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) p)
    (order : (rs ++ r::rest).Perm p.pairs) :
    let blue := residual ys xs
    let ds := target xs ys past
    ∃ ts, Motion blue ds (rs.flatMap Phases.cuts) (rs.map (contact blue)) ts ∧
      PhaseRows.Stable blue ds p.turn p.style ts ∧ Scan.Pieces ts ∧
      Live blue ds r.a ∧ Live blue ds r.b ∧
      present ts (atCut blue r.a.1) ∧ present ts (atCut blue r.b.1) := by
  intro blue ds
  have nd : (blue.flatMap ports).Nodup := (List.nodup_append.mp (unique_ports vy xs)).2.1
  obtain ⟨vs,sched,_⟩ := PhaseRows.admissible_order vy trace sel order
  obtain ⟨ts,first,_⟩ := split_order sched
  have pieces := target_pieces vy ne trace
  have motion := first.motion
  have pair (q : Request) (mq : q ∈ p.pairs) : Live blue ds q.a ∧ Live blue ds q.b :=
    ⟨selected_live vy trace sel (List.mem_flatMap.mpr ⟨q,mq,.head _⟩),
     selected_live vy trace sel (List.mem_flatMap.mpr ⟨q,mq,.tail _ (.head _)⟩)⟩
  obtain ⟨l,r'⟩ := pair r (order.subset (List.mem_append_right _ (.head _)))
  have fresh := (order.symm.flatMap_right Phases.cuts).nodup sel.disjoint
  rw [List.flatMap_append,List.nodup_append] at fresh
  refine ⟨ts,motion,?_,after_motion motion pieces,l,r',
    present_after motion nd l.1 (fun m => fresh.2.2 _ m _ (.head _) rfl) l.2,
    present_after motion nd r'.1 (fun m => fresh.2.2 _ m _ (.tail _ (.head _)) rfl) r'.2⟩
  apply (PhaseRows.initial _ pieces.valid _ _).after motion
  intro e m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  have act := order.subset (List.mem_append_left _ mq)
  obtain ⟨a,b⟩ := pair q act
  exact ⟨q.a,q.b,a,b,classify (ordered nd ds) sel.good (sel.uniform q act),rfl⟩

end BurntLimit.Rate.Mounting
