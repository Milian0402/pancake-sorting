import mean.MeanSupport
import mean.MeanPlan
import mean.MeanLower

/-!
# Sharp mean distance for uniform burnt pancakes

For every positive integer r and all sufficiently large n, the
normalized correction lies between 1-1/r and 1+1/r. All inequalities
are stated using integers. L is the floor of the binary logarithm.
-/
namespace BurntMean

theorem signed_coverage : Tilts.Coverage := by
  intro r hr
  obtain ⟨M,ok⟩ := plan r hr
  refine ⟨M,?_⟩
  intro n hn
  obtain ⟨s,l,j,b,P,d,u,eq,hs,hl,room,log,pp,seed,res,small,ds,ud,speed,pay,price,loss⟩ :=
    ok n hn
  have ha : 0 < n.log2^3 := Nat.pow_pos log
  obtain ⟨parts,_,credit⟩ := Named.credit_all hs hl room log ha pp seed res small ds ud speed
    (Nat.le_of_eq eq.symm)
  obtain ⟨us,nd,sub,cost,many⟩ := Named.many_cheap hs (by omega) ha pay credit
  rw [← eq] at sub many
  exact ⟨us,_,_,nd,sub,cost,many,price,loss⟩

theorem signed_mean_upper (r : Nat) (hr : 0 < r) :
    ∃ M : Nat, ∀ n ≥ M,
      r*n.log2*total n ≤ 2^n * fac n * (r*n.log2*n+(r+1)*n) :=
  Tilts.upper_of_coverage signed_coverage r hr

/-- For a uniform signed permutation, E D = n + (1+o(1)) n/log₂ n. -/
theorem signed_mean (r : Nat) (hr : 0 < r) :
    ∃ M : Nat, ∀ n ≥ M,
      2^n * fac n * (r*n.log2*n + (r-1)*n) ≤ r*n.log2*total n ∧
      r*n.log2*total n ≤ 2^n * fac n * (r*n.log2*n + (r+1)*n) := by
  obtain ⟨M,lo⟩ := signed_mean_lower r hr
  obtain ⟨N,hi⟩ := signed_mean_upper r hr
  exact ⟨max M N,fun n hn => ⟨lo n (Nat.max_le.mp hn).1,hi n (Nat.max_le.mp hn).2⟩⟩

end BurntMean
