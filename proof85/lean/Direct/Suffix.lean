import Direct.Strides

/-!
Removing a suffix that is already in its final position preserves the optimal
number of prefix reversals. Even a competing path that flips into the suffix
projects to a path of at most the same length.
-/
namespace Pancakes.Direct.Stride
open List
variable {n m k : Nat} {p q cs : Row}

noncomputable def retain (test : Nat → Bool) (p cs : Row) :
    Script (p.filter test) ((play p cs).filter test) cs.length := by
  induction cs generalizing p with
  | nil => exact Script.nil _
  | cons k ks ih =>
    let front := (p.take k).filter test
    let tail := (p.drop k).filter test
    have old : p.filter test = front ++ tail := by
      unfold front tail
      rw [← filter_append,take_append_drop]
    have new : (flip p k).filter test = front.reverse ++ tail := by
      simp only [flip,filter_append,filter_reverse,front,tail]
    have step : Script (p.filter test) ((flip p k).filter test) 1 := by
      rw [old,new];exact turn _ _
    exact (step.seq (ih (flip p k))).loosen (by simp;omega)

theorem preserve (cs q : Row) (ok : Legal p.length cs) :
    play (p++q) cs = play p cs ++ q := by
  induction cs generalizing p with
  | nil => rfl
  | cons k ks ih =>
    have h := (ok _ (mem_cons_self ..)).2
    have f : flip (p++q) k = flip p k ++ q := by
      simp only [flip,take_append_of_le_length h,drop_append_of_le_length h,append_assoc]
    change play (flip (p++q) k) ks = play (flip p k) ks ++ q
    rw [f]
    apply ih
    rw [(flipPerm p k).length_eq]
    exact fun _ a => ok _ (mem_cons_of_mem k a)

def suffix (n m : Nat) := (range m).map fun i => n+i

def Shortest (p cs : Row) (n : Nat) : Prop :=
  p.Perm (range n) ∧ Legal n cs ∧ play p cs = range n ∧
  ∀ ks, Legal n ks → play p ks = range n → cs.length ≤ ks.length

theorem trim (pm : p.Perm (range n)) (m : Nat) :
    (p++suffix n m).filter (fun x => decide (x<n)) = p := by
  rw [filter_append,filter_eq_self.mpr,filter_eq_nil_iff.mpr,append_nil]
  · simp [suffix]
  · intro a ha
    exact decide_eq_true (mem_range.mp (pm.mem_iff.mp ha))

theorem extend (proofP : Shortest p cs n) (m : Nat) :
    Shortest (p++suffix n m) cs (n+m) := by
  obtain ⟨pm,leg,act,best⟩ := proofP
  have sz : p.length=n := pm.length_eq.trans length_range
  have target : range (n+m) = range n ++ suffix n m := range_add
  refine ⟨by rw [target];exact pm.append_right _,
    fun k hk => ⟨(leg k hk).1,Nat.le_trans (leg k hk).2 (by omega)⟩,?_,?_⟩
  · rw [preserve cs _ (by rw [sz];exact leg),act,target]
  · intro ks _ eq
    have w := retain (fun x => decide (x<n)) (p++suffix n m) ks
    rw [trim pm,eq,target,trim (Perm.refl _)] at w
    have ok : Legal n w.cuts := by simpa only [sz] using w.legal
    exact Nat.le_trans (best w.cuts ok w.moves) w.len

def atMost (n : Nat) (p : Row) : Nat → Bool
  | 0 => p == range n
  | d+1 => p == range n || (range (n+1)).any (fun k => atMost n (flip p k) d)

theorem detects (ok : Legal n cs) (done : play p cs = range n) (lim : cs.length ≤ m) :
    atMost n p m = true := by
  induction m generalizing p cs with
  | zero =>
    have emp : cs = [] := by simpa using lim
    subst cs
    exact beq_iff_eq.mpr done
  | succ m ih =>
    simp only [atMost,Bool.or_eq_true,beq_iff_eq,any_eq_true,mem_range]
    cases cs with
    | nil => exact Or.inl done
    | cons k ks =>
      exact Or.inr ⟨k,Nat.lt_succ_of_le (ok _ (mem_cons_self ..)).2,
        ih (cs:=ks) (fun _ a => ok _ (mem_cons_of_mem k a)) done (by simpa using lim)⟩

theorem five : Shortest [0,1,3,4,2] [4,5,3,2] 5 := by
  refine ⟨?_,?_,rfl,?_⟩
  · exact (playPerm [0,1,3,4,2] [4,5,3,2]).symm
  · simp [Legal]
  · intro ks leg done
    have bad : atMost 5 [0,1,3,4,2] 3 = false := by decide
    by_cases small : ks.length ≤ 3
    · have eq := detects leg done small;rw [bad] at eq;contradiction
    · simp;omega

theorem five_extended (m : Nat) :
    Shortest ([0,1,3,4,2] ++ suffix 5 m) [4,5,3,2] (5+m) := extend five m

theorem Optimal.shortest (h : Optimal p cs n) : Shortest p cs n :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩

example : Shortest ([0,1,3,4,2] ++ suffix 5 195) [4,5,3,2] 200 := five_extended 195
#print axioms extend
#print axioms five_extended
end Pancakes.Direct.Stride
