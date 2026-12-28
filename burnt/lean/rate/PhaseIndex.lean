import rate.LocalTests

namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

/-!
A consumed cut has a unique phase. Recover the presentation and
chronological window directly from its stored port, even when the
execution reorders the pairs inside that window.
-/
namespace PhaseIndex

variable {disp : List Phase → Display} {newer older past : List Phase}
    {p : Phase} {r : Request} {es : List Request} {N h : Nat}

noncomputable def row (disp : List Phase → Display) (past : List Phase) (r : Request) :=
  if (phasePort disp past r.a.1).dir then PhaseRows.visits r.b r.a
  else PhaseRows.visits r.a r.b

noncomputable def win (disp : List Phase → Display) (past : List Phase) (r : Request) :=
  (phasePort disp past r.a.1).win

theorem locate (m : r ∈ chosen past) :
    ∃ newer p older, past = newer ++ p :: older ∧ r ∈ p.pairs := by
  obtain ⟨q,mq,u⟩ := List.mem_flatMap.mp m
  obtain ⟨a,b,h⟩ := List.append_of_mem mq
  exact ⟨a,q,b,h,u⟩

theorem split_trace (hist : Trace disp es N h (newer ++ p :: older)) :
    Trace disp es N h older ∧ Selected (disp older) (remaining es older) p := by
  induction newer with
  | nil =>
    cases hist with | next prev _ sel => exact ⟨prev,sel⟩
  | cons q tail ih =>
    cases hist with | next prev => exact ih prev

theorem index (disp : List Phase → Display)
    (nd : (spent (newer ++ p :: older)).Nodup) (m : r ∈ p.pairs) :
    win disp (newer ++ p :: older) r = older.length ∧
    row disp (newer ++ p :: older) r = PhaseRows.plan (disp older) p r := by
  unfold win row
  induction newer with
  | nil =>
    change (p.used ++ spent older).Nodup at nd
    have hit : ∃ u ∈ p.pairs, u.a.1 = r.a.1 := ⟨r,m,rfl⟩
    have eq := Mounting.unique_part (f := Phases.cuts) (List.nodup_append.mp nd).1
      hit.choose_spec.1 m (z := r.a.1) (by simp [Phases.cuts,hit.choose_spec.2]) (.head _)
    simp only [List.nil_append,phasePort,dif_pos hit,eq,PhaseRows.plan]
    split <;> simp_all
  | cons q tail ih =>
    change (q.used ++ spent (tail ++ p :: older)).Nodup at nd
    obtain ⟨_,tailnd,dis⟩ := List.nodup_append.mp nd
    have miss : ¬ ∃ u ∈ q.pairs, u.a.1 = r.a.1 := by
      rintro ⟨u,mu,e⟩
      have a : r.a.1 ∈ q.used := List.mem_flatMap.mpr ⟨u,mu,by simp [Phases.cuts,e]⟩
      have b : r.a.1 ∈ p.used := List.mem_flatMap.mpr ⟨r,m,.head _⟩
      exact dis _ a _ (show r.a.1 ∈ spent (tail ++ p :: older) from
        List.mem_flatMap.mpr ⟨p,by simp,b⟩) rfl
    simp only [List.cons_append,phasePort,dif_neg miss]
    exact ih tailnd

theorem old_lt (disp : List Phase → Display)
    (nd : (spent (newer ++ p :: older)).Nodup) (m : r ∈ chosen older) :
    win disp (newer ++ p :: older) r < older.length := by
  obtain ⟨x,q,y,e,mq⟩ := locate m
  subst older
  have eq : newer ++ p :: (x ++ q :: y) = (newer ++ p :: x) ++ q :: y := by simp
  rw [eq] at nd ⊢
  rw [(index disp nd mq).1,List.length_append,List.length_cons]
  omega

theorem order (disp : List Phase → Display)
    (nd : (spent (newer ++ p :: older)).Nodup) (m : r ∈ chosen (newer ++ p :: older)) :
    let k := win disp (newer ++ p :: older) r
    (r ∈ chosen older ∧ k < older.length) ∨ (r ∈ p.pairs ∧ k = older.length) ∨
      older.length < k := by
  simp only [chosen,List.flatMap_append,List.flatMap_cons,List.mem_append] at m
  rcases m with fresh | here | old
  · right; right
    obtain ⟨x,q,y,e,mq⟩ := locate (past := newer) fresh
    subst newer
    rw [List.append_assoc,List.cons_append] at nd ⊢
    rw [(index disp nd mq).1,List.length_append,List.length_cons]
    omega
  · exact .inr (.inl ⟨here,(index disp nd here).1⟩)
  · exact .inl ⟨old,old_lt disp nd old⟩

theorem effects (disp : List Phase → Display) (blue : Edges)
    (nd : (spent past).Nodup) (m : r ∈ chosen past) :
    (internal (PhaseRows.out blue) (row disp past r)).Perm (PhaseRows.both (contact blue r)) ∧
    (openings (PhaseRows.out blue) (row disp past r)).Perm
      ((Phases.cuts r).flatMap (fun j => PhaseRows.both (atCut blue j))) := by
  obtain ⟨x,q,y,e,mq⟩ := locate m
  subst past
  rw [(index disp nd mq).2]
  exact ⟨PhaseRows.plan_make _ _ _ _,PhaseRows.plan_open _ _ _ _⟩

theorem before {τ : Word → Nat} (m : r ∈ p.pairs) (u : Word) (eq : u = row disp past r) :
    ∃ rest, ((p.pairs.filter (fun v => decide (τ (row disp past v) < τ u))) ++
      r :: rest).Perm p.pairs := by
  let early := fun v => decide (τ (row disp past v) < τ u)
  have t : r ∈ p.pairs.filter (fun v => !early v) := by simp [early,m,eq]
  exact ⟨_, ((List.perm_cons_erase t).symm.append_left _).trans
    (List.filter_append_perm early p.pairs)⟩

end PhaseIndex
end BurntLimit.Rate
