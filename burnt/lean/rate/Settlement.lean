import rate.Series

/-!
For each subround the cuts opened and contacts installed account
exactly for the change in the multiset of internal bonds. The
intermediate ledgers cancel across the entire series.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

variable {Q : Layer} {n k r t m j : Nat} {s : Snapshot} {H : List Nat}
    {B : Book} {p q z : Point} {xs ys zs : Chain}

def Settled (before after : Chain) (p q : Point) (m : Nat) : Prop :=
  Scan.Pieces after ∧ after.length = before.length + m ∧
    (after.flatten.map Int.natAbs).Perm (before.flatten.map Int.natAbs) ∧
    (after.flatMap bonds ++ p.cuts ++ q.made).Perm
      (before.flatMap bonds ++ p.made ++ q.cuts)

theorem Settled.trans (u : Settled xs ys p q m) (v : Settled ys zs q z j) :
    Settled xs zs p z (m+j) := by
  refine ⟨v.1,by rw [v.2.1,u.2.1,Nat.add_assoc],v.2.2.1.trans u.2.2.1,?_⟩
  apply List.perm_iff_count.mpr
  intro e
  have a := List.perm_iff_count.mp u.2.2.2 e
  have b := List.perm_iff_count.mp v.2.2.2 e
  simp only [List.count_append] at a b ⊢
  omega

private theorem close (part : Presented n k r H B)
    (owed : Due B p.visits p.cuts p.made) (fit : B.Fits B.ids ys)
    (size : ys.length = B.origin.length + B.ids.length)
    (cuts : q.cuts = B.cuts) (made : q.made = B.made) :
    Settled B.origin ys p q B.ids.length := by
  refine ⟨fit.1,size,fit.2.1.trans part.first.2.1.symm,?_⟩
  have empty : B.pending B.ids = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨m,ne⟩ := List.mem_filter.mp h
    exact of_decide_eq_true ne m
  have zero : B.pending [] = B.ids := by simp [Book.pending]
  have noCuts : B.opened [] = [] := rfl
  have noMade : B.created [] = [] := rfl
  rw [cuts,made]
  apply List.perm_iff_count.mpr
  intro e
  have a := List.perm_iff_count.mp part.first.2.2 e
  have b := List.perm_iff_count.mp fit.2.2 e
  have c := List.perm_iff_count.mp owed.openCuts e
  have d := List.perm_iff_count.mp owed.contacts e
  simp only [Book.stock,empty,zero,noCuts,noMade,List.count_append,List.count_nil] at a b c d ⊢
  omega

theorem Presented.last (part : Presented n k r H B) (owed : Due B p.visits p.cuts p.made)
    (ms : s ∈ (finish H B).states) :
    let q := (finish H B).atState s
    Settled B.origin (arrange (B.pieces B.ids) s) p q B.ids.length ∧
      q.visits = B.later ∧ q.cuts = B.cuts ∧ q.made = B.made := by
  have old := (Carry.member H ms).1
  have endID := B.completed old
  obtain ⟨_,ok,_,ord⟩ := B.member.mp old
  have no := List.eq_nil_of_length_eq_zero ok.1
  have fit := B.physical old
  have count := (equivalent _ ord).length_eq
  rw [List.length_map,List.length_map,ok.2.2] at count
  rw [endID] at fit count
  have rest : ((finish H B).atState s).visits = B.later ∧
      ((finish H B).atState s).cuts = B.cuts ∧ ((finish H B).atState s).made = B.made := by
    change ((B.pending (Carry.peel H s).done).map B.row).flatten.length+B.later = _ ∧
      B.opened (B.pending (Carry.peel H s).done) ++ B.cuts = _ ∧
      B.created (B.pending (Carry.peel H s).done) ++ B.made = _
    rw [no]
    simp [Book.opened,Book.created]
  exact ⟨close part owed fit count.symm rest.2.1 rest.2.2,rest⟩

theorem Series.settlement (plan : Series n k r H B t m Q)
    (owed : Due B p.visits p.cuts p.made) :
    ∃ ps done, Scan.Pieces ps ∧ Scan.Registered Q ps done ∧
      ∀ s ∈ Q.states, Settled B.origin (arrange ps s) p (Q.atState s) m := by
  induction plan generalizing p with
  | last part =>
    obtain ⟨a,b⟩ := Carry.final_registered _ part.nonempty
    exact ⟨_,_,a,b,fun _ ms => (part.last owed ms).1⟩
  | @more H B C t m Q part follow _ ih =>
    let x : Point := ⟨(B.pieces B.ids).flatten,B.later,B.cuts,B.made⟩
    obtain ⟨ps,d,v,reg,next⟩ := ih (p := x) follow.owed
    obtain ⟨s,ms⟩ := part.nonempty
    have old := (Carry.member H ms).1
    have ok := (B.member.mp old).2.1
    rw [B.completed old] at ok
    have prior : Settled B.origin C.origin p x B.ids.length := by
      rw [follow.pieces]
      exact close part owed ok.2.1 ok.2.2 rfl rfl
    exact ⟨ps,d,v,reg,fun s ms => prior.trans (next s ms)⟩

end BurntLimit.Rate.Register
