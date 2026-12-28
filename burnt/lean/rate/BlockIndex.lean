import rate.LocalTests

/-!
Index the blocks left by the active input cuts. The two sides of
cut j have indices j and j+1 even when either block contains a
chain of contracted contacts. This gives a projection of the
physical reachability test using only the original input order.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Batching Splices Incidences Tally Phases

variable {xs ys : Word} {past : List Phase} {e : Cut} {x y : Int}

private theorem items (m : e ∈ directed xs) : e.1 ∈ xs ∧ e.2 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => contradiction
    | cons b xs =>
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨.head _,.tail _ (.head _)⟩
      · exact ⟨.tail _ (ih m).1,.tail _ (ih m).2⟩

private theorem number (valid : Valid xs) (take : Cut → Bool) :
    ∃ pos : Nat → Nat,
    (∀ a, xs.head? = some a → pos a.natAbs = 0) ∧
    (∀ e ∈ directed xs, take e = false → pos e.1.natAbs = pos e.2.natAbs) ∧
    (∀ (i : Nat) (e : Cut), ((directed xs).filter take)[i]? = some e →
      pos e.1.natAbs = i ∧ pos e.2.natAbs = i+1) := by
  induction xs with
  | nil => exact ⟨fun _ => 0,by simp,by simp [directed],by simp [directed]⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨fun _ => 0,by simp,by simp [directed],by simp [directed]⟩
    | cons b xs =>
      simp only [Valid,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at valid

      obtain ⟨pos,first,skip,cut⟩ := ih (by simp only
        [Valid,List.map_cons,List.nodup_cons,List.mem_cons,not_or];exact ⟨valid.1.2,valid.2.2⟩)
      have start := first b rfl
      let p (z : Nat) := if z = a.natAbs then 0 else pos z + (take (a,b)).toNat
      have old {z : Int} (m : z ∈ b :: xs) :
          p z.natAbs = pos z.natAbs + (take (a,b)).toNat := by
        have ne : z.natAbs ≠ a.natAbs := by
          intro eq
          have t := List.mem_map_of_mem (f := Int.natAbs) m
          rw [eq,List.map_cons] at t
          exact (not_or.mpr valid.1.1) (List.mem_cons.mp t)
        exact if_neg ne
      have begin' : p a.natAbs = 0 := if_pos rfl
      have second := old (z := b) (.head _)
      refine ⟨p,by simpa using begin',?_,?_⟩
      · intro e m n
        rcases List.mem_cons.mp m with rfl | m
        · change p a.natAbs = p b.natAbs
          rw [begin',second,start,n];rfl
        · rw [old (items m).1,old (items m).2,skip _ m n]

      · intro i e hit
        rw [directed,List.filter_cons] at hit
        cases step : take (a,b) with
        | false =>
          simp only [step,Bool.false_eq_true,↓reduceIte] at hit
          have seen := (List.mem_filter.mp (List.mem_of_getElem? hit)).1
          rw [old (items seen).1,old (items seen).2,step]
          exact cut _ _ hit
        | true =>
          simp only [step,↓reduceIte] at hit
          cases i with
          | zero =>
            obtain rfl := Option.some.inj hit
            exact ⟨begin',by rw [second,start,step];rfl⟩
          | succ i =>
            rw [List.getElem?_cons_succ] at hit
            have seen := (List.mem_filter.mp (List.mem_of_getElem? hit)).1
            obtain ⟨l,r⟩ := cut _ _ hit
            rw [old (items seen).1,old (items seen).2,l,r,step]
            exact ⟨rfl,rfl⟩

private theorem sides {p : Nat → Nat} {es : Edges}
    (same : ∀ e ∈ es, p e.1.natAbs = p e.2.natAbs)
    (m : (x,y) ∈ Tally.both es) : p x.natAbs = p y.natAbs := by
  obtain ⟨⟨a,b⟩,mem,hit⟩ := List.mem_flatMap.mp m
  have eq := same (a,b) mem
  simp [PhaseRows.both,bond] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  · simpa using eq.symm

structure Numbered (xs ys : Word) (past : List Phase) (p : Nat → Nat) : Prop where
  fixed : ∀ x y : Int, (x,y) ∈ common xs ys ++ Tally.both (installed xs ys past) →
    p x.natAbs = p y.natAbs
  ends : ∀ i ∈ ids (active xs ys past), ∀ r : Bool,
    p (endpoint (active xs ys past) (i,r)).natAbs = i + r.toNat

theorem numbered {disp : List Phase → Display} {N h : Nat}
    (vx : Valid xs) (vy : Valid ys) (t : Trace disp (requests xs ys) N h past) :
    ∃ p, Numbered xs ys past p := by
  let take := fun e : Cut => decide (e ∉ installed xs ys past) && !(decide (e ∈ bonds ys))
  have eq : active xs ys past = (directed xs).filter take := by
    rw [active,residual,List.filter_filter]
  obtain ⟨p,_,same,ends⟩ := number vx take
  refine ⟨p,?_,?_⟩
  · intro a b m
    rcases List.mem_append.mp m with c|c
    · apply sides (es := shared xs ys) _ c
      intro e me
      obtain ⟨l,r⟩ := List.mem_filter.mp me
      exact same e l (by simp [take,of_decide_eq_true r])
    · apply sides _ c
      intro e me
      exact same e (List.mem_filter.mp ((installed_spec vy t).2.1 me)).1
        (by simp [take,me])
  · intro i m r
    have hit := List.getElem?_eq_getElem (List.mem_range.mp m)
    have find := hit
    conv at find => lhs; rw [eq]
    obtain ⟨l,s⟩ := ends _ _ find
    cases r
    · simpa [endpoint,atCut,List.getD_eq_getElem?_getD,hit] using l
    · simpa [endpoint,atCut,List.getD_eq_getElem?_getD,hit] using s

end BurntLimit.Rate.Input
