import mean.MeanLive
import mean.MeanSafe

/-! Count the successful setup flips by passing rows, allowing one
full reversal and at most l cuts on the path from the exposed top. -/
namespace BurntMean.Coins
open Classical

variable {w : Stack} {n s l : Nat}

private theorem subchain (hw : w ∈ sample n) {x : Int} {u v : Row}
    (a : ∀ m ∈ u, 1 ≤ m.1 ∧ m.1 < w.length)
    (b : ∀ m ∈ v, 1 ≤ m.1 ∧ m.1 < w.length)
    (p : Linked w x u) (q : Linked w x v) (le : u.length ≤ v.length) :
    u ⊆ v := by
  induction u generalizing x v with
  | nil => simp
  | cons m u ih =>
    cases v with
    | nil => simp at le
    | cons r v =>
      rw [Linked] at p q
      have eq := input_unique hw (a _ (.head _)) (b _ (.head _)) (by omega)
      subst r
      have h := ih (fun _ mem => a _ (.tail _ mem)) (fun _ mem => b _ (.tail _ mem))
        p.2 q.2 (by simpa using le)
      intro t ht
      exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (fun mem => h mem))

private theorem exceptions (hw : w ∈ sample n) (l : Nat) :
    ∃ xs : List Nat, xs.length ≤ l ∧ ∀ j, j ∉ xs → Away w l j := by
  induction l with
  | zero => exact ⟨[],by simp,fun i _ => Away.zero w i⟩
  | succ l ih =>
    by_cases h : ∃ u, Rooted w (l+1) u
    · obtain ⟨u,root⟩ := h
      refine ⟨u.map Prod.fst,by simp [root.length],?_⟩
      intro j hj k v le old mem
      have sub := subchain hw old.bounds root.bounds old.top root.top
        (by rw [old.length,root.length]; exact le)
      exact hj (List.map_subset _ sub mem)
    · obtain ⟨xs,small,ok⟩ := ih
      refine ⟨xs,by omega,?_⟩
      intro j hj k v le old
      by_cases eq : k = l+1
      · subst k; exact False.elim (h ⟨v,old⟩)
      exact ok j hj _ _ (by omega) old

private def atCut (w : Stack) (j : Nat) :=
  BurntLimit.flip (w.take j) ++ w.drop j

private theorem cut_eq (p q : Stack) :
    atCut (p ++ q) p.length = BurntLimit.flip p ++ q := by simp [atCut]

theorem ways_passing (hw : w ∈ sample (s+l)) (acyclic : NoShort w l) :
    ways s l w ≤ passing (windows w (l+1)) + (l+1) := by
  let good := (windows w (l+1)).filter (fun u => decide (Test u ∧ ∀ m ∈ u, 1 ≤ m.1))
  obtain ⟨xs,small,away⟩ := exceptions hw l
  let codes := w.length :: xs ++ (good.map fun u => (u.headD (0,true)).1)
  rw [ways_eq hw]
  let Y := (children w).filter (fun y => decide (y ∈ productive s l))
  have nd : Y.Nodup := (children_nodup ((mem_sample.mp hw).symm.nodup List.nodup_range')).filter _
  have sub : Y ⊆ codes.map (atCut w) := by
    intro y hy
    obtain ⟨hc,hp⟩ := List.mem_filter.mp hy
    have success := of_decide_eq_true hp
    obtain ⟨p,q,ne,eq,rfl⟩ := mem_children hc
    refine List.mem_map.mpr ⟨p.length,?_,by rw [eq,cut_eq]⟩
    simp only [codes,List.mem_append,List.mem_cons]
    by_cases hq : q = []
    · left; left; simp [eq,hq]
    by_cases old : p.length ∈ xs
    · exact .inl (.inr old)
    have ac : NoShort (p ++ q) l := eq ▸ acyclic
    have out : Away (p ++ q) l p.length := eq ▸ away _ old
    obtain ⟨u,trail⟩ := productive_trail success
    have miss := (trail.rooted.before_setup ne hq ac out (Nat.le_refl _)).1
    have trial := pull_trial ne hq trail miss
    right
    refine List.mem_map.mpr ⟨(p.length,true) :: u.map (setupMark p.length),?_,rfl⟩
    exact List.mem_filter.mpr ⟨mem_windows.mpr (by rw [eq]; exact trial.window),
      decide_eq_true ⟨trial.test,fun _ mem => (trial.bounds _ mem).1⟩⟩
  have count := mass_subset nd sub (fun _ => 1)
  simp only [mass_const,Nat.mul_one,codes,List.length_cons,List.length_append,List.length_map] at count
  change Y.length ≤ good.length + (l+1)
  omega

end BurntMean.Coins
