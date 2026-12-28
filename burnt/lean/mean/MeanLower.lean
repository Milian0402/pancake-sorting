import mean.MeanBall
import mean.MeanDistance
import mean.MeanScale

/-!
# The first correction to the uniform burnt pancake mean, lower bound

The sample lists every signed permutation once. Its exact mean sorting
distance is total n / (2^n * fac n). No independence assumption is made
about the successive cuts of a shortest path.
-/
namespace BurntMean

/-- The two exceptional sets are stacks with too many existing contacts
and stacks with few contacts reachable within the given budget. -/
theorem finite_lower {n k t q N : Nat}
    (hk : 0 < k) (hn : 0 < n) (qt : q ≤ t)
    (small : q * (n*k+n+1)^N ≤ (n*k)^(n-1-t) * 2^n) :
    (sample n).length * N * q ≤ total n * q + (sample n).length * N * 2 := by
  let S := sample n
  let few := S.filter fun x => decide (contacts x ≤ t)
  let many := S.filter fun x => !(decide (contacts x ≤ t))
  let fast := few.filter fun x => decide (distance x ≤ N)
  let slow := few.filter fun x => !(decide (distance x ≤ N))
  have splitA : (few ++ many).Perm S := List.filter_append_perm _ _
  have splitB : (fast ++ slow).Perm few := List.filter_append_perm _ _
  have ma : many ⊆ S := fun _ h => (List.mem_filter.mp h).1
  have fe : few ⊆ S := fun _ h => (List.mem_filter.mp h).1
  have sl : slow ⊆ S := fun _ h => fe (List.mem_filter.mp h).1
  have nd : S.Nodup := sample_nodup n
  have d : few.Nodup := nd.filter _
  have mBound : many.length * q ≤ S.length := by
    refine Nat.le_trans (mass_lower (f := contacts) ?_) ?_
    · intro x hx
      have h := (List.mem_filter.mp hx).2
      simp at h
      omega
    · exact Nat.le_trans (mass_subset (nd.filter _) ma contacts) (sum_contacts n)
  have fBound : fast.length * q ≤ S.length := by
    have bound := ball_bound (k := k) (t := t) (N := N) (S := fast) hn hk (d.filter _) (by
      intro x hx
      obtain ⟨m,b⟩ := List.mem_filter.mp hx
      exact ⟨of_decide_eq_true (List.mem_filter.mp m).2, distance x, of_decide_eq_true b,
        (distance_spec (fe m)).1⟩)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n-1-t) (Nat.mul_pos hn hk))
    rw [show S.length = _ from sample_length n]
    calc
      _ = q * (fast.length * (n*k)^(n-1-t)) := by ac_rfl
      _ ≤ q * ((n*k+n+1)^N * fac n) := Nat.mul_le_mul_left _ bound
      _ ≤ _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ small
  have sBound : slow.length * N ≤ total n := by
    refine Nat.le_trans (mass_lower (f := distance) ?_) (mass_subset (d.filter _) sl _)
    intro x hx
    have h := (List.mem_filter.mp hx).2
    simp at h
    omega
  have e : S.length = fast.length + slow.length + many.length := by
    rw [← splitA.length_eq, List.length_append, ← splitB.length_eq, List.length_append]
  change S.length * N * q ≤ total n * q + S.length * N * 2
  calc
    _ = (slow.length * N) * q + (fast.length * q + many.length * q) * N := by
      conv => lhs; rw [e]
      simp only [Nat.add_mul]
      ac_rfl
    _ ≤ total n * q + (S.length + S.length) * N :=
      Nat.add_le_add (Nat.mul_le_mul_right q sBound)
        (Nat.mul_le_mul_right _ (Nat.add_le_add fBound mBound))
    _ = _ := by rw [Nat.add_mul, Nat.mul_two]

/-- For each positive r, eventually
E[d_s] ≥ n + (1 − 1/r) n / ⌊log₂ n⌋. -/
theorem signed_mean_lower (r : Nat) (hr : 0 < r) :
    ∃ M : Nat, ∀ n ≥ M,
      2^n * fac n * (r*n.log2*n + (r-1)*n) ≤ r*n.log2*total n := by
  obtain ⟨M,h⟩ := scale r hr
  refine ⟨M, ?_⟩
  intro n hM
  obtain ⟨k,t,N,q,hk,hn,hq,qt,_,small,pay⟩ := h n hM
  have bound := finite_lower hk hn qt small
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [← sample_length]
  have price := Nat.mul_le_mul_left (sample n).length pay
  have cost := Nat.mul_le_mul_left (r*n.log2) bound
  rw [Nat.mul_add] at price cost
  apply Nat.le_of_add_le_add_right (b := (sample n).length * (r*n.log2*N*2))
  calc
    _ = _ := by rw [Nat.mul_assoc (sample n).length (r*n.log2*n + (r-1)*n) q]
    _ ≤ _ := price
    _ = r*n.log2*((sample n).length*N*q) := by ac_rfl
    _ ≤ _ := cost
    _ = _ := by congr 1 <;> ac_rfl

end BurntMean
