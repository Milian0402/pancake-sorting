import mean.MeanFibre

/-!
# Restricting the signed history estimate

A set of retained histories may occupy only a fraction of the experiment.
Its average price suffices for the lower bound on total ticket mass, while
the original pointwise bound still applies to all histories. If the fraction
is at least 2^(-f), this restriction costs at most f extra bits of support.
-/
namespace BurntMean

/-- K is the number of retained histories, H is the original count,
S is the whole sample size, D counts distinct outputs and X sums tickets.
The excess price e is measured above the reference price a*j. -/
theorem restricted_support_arithmetic {a j b f e S K H D X : Nat}
    (ha : 0 < a) (pos : 0 < K) (budget : 2*e ≤ a*b) (frac : H ≤ K*2^f)
    (low : K*((a+1)^a * a^(a*j+e)) ≤ X)
    (high : S*(a+1)^(a*j)*X ≤ D*(H*(a+1)^(a*j+e+a)*a^(a*j))) :
    S ≤ D * 2^(b+f) := by
  let c := K*(a+1)^(a*j+a)*a^(a*j)
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos pos (Nat.pow_pos (by omega))) (Nat.pow_pos ha)
  have scaled := Nat.le_trans (Nat.mul_le_mul_left _ low) high
  have le := Nat.le_trans scaled
    (Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ frac)))
  rw [Nat.pow_add a, show a*j+e+a = a*j+a+e by omega, Nat.pow_add (a+1) (a*j+a)] at le
  have step : S*a^e ≤ D*2^f*(a+1)^e := by
    apply Nat.le_of_mul_le_mul_right _ hc
    unfold c
    rw [Nat.pow_add (a+1) (a*j)] at le ⊢
    apply Nat.le_trans _ (Nat.le_trans le _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := e) ha)
  apply Nat.le_trans step
  apply Nat.le_trans (Nat.mul_le_mul_left _ (price_power ha budget))
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

/-- It suffices to control the average price on a subcollection V.
The domination condition accounts for multiplicity of repeated traces. -/
theorem restricted_outputs {a seed l j b f e : Nat} (hs : 0 < seed) (ha : 0 < a)
    (V : List Trace) (pos : 0 < V.length) (budget : 2*e ≤ a*b)
    (sub : ∀ g : Trace → Nat, mass V g ≤ mass (history a seed l j) g)
    (frac : (history a seed l j).length ≤ V.length * 2^f)
    (avg : mass V Prod.snd ≤ V.length*(a*j+e)) :
    ∃ us : List Stack, us.Nodup ∧ us ⊆ sample (seed+j*l) ∧
      (∀ x ∈ us, distance x ≤ 3*seed+j*(l+1)) ∧
      (sample (seed+j*l)).length ≤ us.length * 2^(b+f) := by
  let W := history a seed l j
  let us := (sample (seed+j*l)).filter (fun y => decide (y ∈ W.map Prod.fst))
  have nd : us.Nodup := (sample_nodup _).filter _
  have inside : ∀ t ∈ W, t.1 ∈ us := by
    intro t ht
    exact List.mem_filter.mpr ⟨history_sample ht,
      decide_eq_true (List.mem_map.mpr ⟨_,ht,rfl⟩)⟩
  refine ⟨us,nd,fun _ h => (List.mem_filter.mp h).1,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.mem_filter.mp hx).2)
    exact history_distance ht
  · let g := ticket a (a*j+e+a)
    have low := Nat.le_trans (mean_ticket ha V Prod.snd avg) (sub _)
    refine restricted_support_arithmetic ha pos budget frac low ?_
    have sum := disintegrate nd inside g (fun _ => 1)
    simp only [Nat.one_mul] at sum
    rw [sum, ← mass_mul]
    exact mass_upper fun x _ => fibre_bound hs ha l j _ x

end BurntMean

