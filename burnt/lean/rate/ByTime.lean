import rate.Sites

/-!
Group the rows by increasing execution time, omitting unused times.
At every group boundary the processed and unprocessed inventories
are the corresponding time filters of the original list.
-/
namespace BurntLimit.Rate.Mounting
open Schedule.Sheet

private theorem split_last {α : Type} {xs ys zs : List α} {x y : α}
    (eq : xs ++ [x] = ys ++ y :: zs) :
    (xs = ys ∧ x = y) ∨ ∃ us, xs = ys ++ y :: us := by
  rcases List.append_eq_append_iff.mp eq with ⟨us,left,right⟩|⟨us,left,right⟩
  · rcases List.singleton_eq_append_iff.mp right with ⟨rfl,h⟩|⟨_,h⟩
    · exact .inl ⟨by simpa using left.symm,(List.cons.inj h.symm).1⟩
    · contradiction
  · cases us with
    | nil =>
      exact .inl ⟨by simpa using left,(List.cons.inj right).1.symm⟩
    | cons u us =>
      obtain rfl := (List.cons.inj right).1
      exact .inr ⟨us,left⟩

private theorem advance (τ : Row → Nat) (rows : List Row) (t : Nat) :
    ((rows.filter (fun y => decide (τ y < t))) ++
      rows.filter (fun y => decide (τ y = t))).Perm
      (rows.filter (fun y => decide (τ y < t+1))) := by
  refine List.Perm.trans ?_ (List.filter_append_perm (fun y => decide (τ y < t)) _)
  rw [List.filter_filter,List.filter_filter]
  apply List.Perm.append <;> apply List.Perm.of_eq <;> apply List.filter_congr <;>
    intro y _ <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem groups (τ : Row → Nat) (rows : List Row) (T : Nat) :
    ∃ parts : List (List Row), parts.flatten.Perm (rows.filter (fun y => decide (τ y < T))) ∧
      parts.length ≤ T ∧ ∀ prior now later, parts = prior ++ now :: later →
      now ≠ [] ∧ ∃ t < T, now = rows.filter (fun y => decide (τ y = t)) ∧
        prior.flatten.Perm (rows.filter (fun y => decide (τ y < t))) := by
  induction T with
  | zero => exact ⟨[],by simp,by simp,by simp⟩
  | succ T ih =>
    obtain ⟨parts,perm,size,view⟩ := ih
    let block := rows.filter (fun y => decide (τ y = T))
    have inv : (parts.flatten ++ block).Perm (rows.filter (fun y => decide (τ y < T+1))) :=
      (perm.append_right _).trans (advance τ rows T)
    have old (prior : List (List Row)) (now : List Row) (later : List (List Row))
        (eq : parts = prior ++ now :: later) :
        now ≠ [] ∧ ∃ t < T+1, now = rows.filter (fun y => decide (τ y = t)) ∧
          prior.flatten.Perm (rows.filter (fun y => decide (τ y < t))) := by
      obtain ⟨live,t,lt,h⟩ := view _ _ _ eq
      exact ⟨live,t,by omega,h⟩
    by_cases empty : block = []
    · rw [empty,List.append_nil] at inv
      exact ⟨parts,inv,by omega,old⟩
    refine ⟨parts ++ [block],by simpa only [List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil] using inv,by simpa using size,?_⟩
    intro prior now later eq
    rcases split_last eq with ⟨rfl,rfl⟩|⟨us,e⟩
    · exact ⟨empty,T,by omega,rfl,perm⟩
    · exact old _ _ us e

theorem by_time (τ : Row → Nat) (rows : List Row) {T : Nat}
    (cap : ∀ y ∈ rows, τ y < T) :
    ∃ parts : List (List Row), parts.flatten.Perm rows ∧ parts.length ≤ T ∧
      ∀ prior now later, parts = prior ++ now :: later → now ≠ [] ∧
      ∃ t < T, now = rows.filter (fun y => decide (τ y = t)) ∧
        prior.flatten.Perm (rows.filter (fun y => decide (τ y < t))) ∧
        (now::later).flatten.Perm (rows.filter (fun y => decide (t ≤ τ y))) := by
  obtain ⟨parts,perm,size,view⟩ := groups τ rows T
  rw [List.filter_eq_self.mpr (fun y m => decide_eq_true (cap y m))] at perm
  refine ⟨parts,perm,size,?_⟩
  intro prior now later eq
  obtain ⟨live,t,lt,hit,before⟩ := view _ _ _ eq
  refine ⟨live,t,lt,hit,before,?_⟩
  rw [eq,List.flatten_append] at perm
  have split := List.filter_append_perm (fun y => decide (τ y < t)) rows
  have rest := (List.perm_append_left_iff _).mp
    ((before.symm.append_right _).trans (perm.trans split.symm))
  simpa only [← decide_not,Nat.not_lt] using rest

end BurntLimit.Rate.Mounting
