import mean.MeanGrowth

/-!
# Joint parameter choice for the reverse experiment

A seed near n/L⁴ pays for startup. At length l just below L, the
factor 2^l leaves enough room for the fixed powers of L arising in
the counting argument. The integer u just above n/L⁵⁵ controls the
length scale of the rank neighborhoods, so P = L¹⁶⁵ absorbs a cubic
loss. The remaining charge budget is of order n/L³.
-/
namespace BurntMean

variable {n L s l j r : Nat}

private theorem square_block (pos : 0 < L) (le : l ≤ L) : (l+1)^2 ≤ 4*L^2 := by
  have h := Nat.pow_le_pow_left (show l+1 ≤ 2*L by omega) 2
  rw [Nat.mul_pow] at h
  exact h

private theorem pay_names (pos : 0 < L) (le : l ≤ L) (fit : n ≤ s*L^4)
    (room : 8000*L^174*2^l ≤ n) :
    1000*L^3*L^165*2^(l+1)*(l+1)^2 ≤ s := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L^4 from Nat.pow_pos pos)
  apply Nat.le_trans _ fit
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (square_block pos le)))
  apply Nat.le_trans _ room
  apply Nat.le_of_eq
  rw [Nat.pow_succ 2 l,show (8000 : Nat) = 1000*2*4 by decide,
    show L^174 = L^3 * L^165 * L^2 * L^4 by rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]]
  ac_rfl

private theorem pay_gaps (large : 5242880 ≤ L) (le : l ≤ L) (fit : n ≤ s*L^4)
    (room : L^55 ≤ n) :
    let d := 20*(n/L^55+1)
    8*L^3*(4096*(l+1)^2*d)*L^36 ≤ s ∧ d ≤ s := by
  let u := n/L^55+1
  let d := 20*u
  have pos : 0 < L := by omega
  have budget : L^55*u ≤ 2*n := by
    unfold u
    rw [Nat.mul_succ]
    have := Nat.mul_div_le n (L^55)
    omega
  have power : 2*(2621440*L^45) ≤ L^55 := by
    rw [←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ large)
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact Nat.pow_le_pow_right pos (by decide)
  have bill : 2621440*L^45*u ≤ n := by
    have h := Nat.le_trans (Nat.mul_le_mul_right u power) budget
    rw [Nat.mul_assoc 2] at h
    omega
  have total : 8*L^3*(4096*(l+1)^2*d)*L^36 ≤ s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L^4 from Nat.pow_pos pos)
    apply Nat.le_trans _ fit
    apply Nat.le_trans _ bill
    have square := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 4096 (square_block pos le))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ square)))
    apply Nat.le_of_eq
    unfold d
    rw [show (2621440 : Nat) = 8*4096*4*20 by decide,
      show L^45 = L^3 * L^2 * L^36 * L^4 by rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]]
    ac_rfl
  refine ⟨total,Nat.le_trans ?_ total⟩
  apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))
  apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos pos)))
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))


private theorem cubic_cost (pos : 0 < L) (n : Nat) :
    n^3 ≤ L^165*(n/L^55+1)^3 := by
  have h : n ≤ L^55*(n/L^55+1) :=
    Nat.le_of_lt (Nat.lt_mul_div_succ n (Nat.pow_pos pos))
  have cube := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow,←Nat.pow_mul] at cube
  exact cube

private theorem budget_size (pos : 0 < L) (parts : n = s + j*l) (pl : 0 < l)
    (names : 1000*L^3*L^165*2^(l+1)*(l+1)^2 ≤ s) :
    2*(3*j+L^3*L^165*2^(l+1)) ≤ L^3 * (8*(n/L^3+1)) := by
  have steps : j ≤ n := Nat.le_trans (Nat.le_mul_of_pos_right _ pl) (by omega)
  have setup : L^3*L^165*2^(l+1) ≤ s := by
    rw [Nat.mul_assoc 1000,Nat.mul_assoc 1000,Nat.mul_assoc 1000] at names
    apply Nat.le_trans _ names
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < 1000 by decide))
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have h : n < L^3*(n/L^3+1) := Nat.lt_mul_div_succ _ (Nat.pow_pos pos)
  rw [Nat.mul_left_comm _ 8]
  omega

private theorem budget_loss (pos : 0 < L) (room : L^4 ≤ n) (high : s ≤ n/L^4+1+L)
    (bits : 32*(Tilts.penalty*r^2) ≤ L) :
    Tilts.penalty*r^2*L^2*(8*(n/L^3+1)+(s+5*(L+1))+2) ≤ n := by
  have le : L^3 ≤ L^4 := Nat.pow_le_pow_right pos (by decide)
  have h₁ : L^3*(n/L^3) ≤ n := Nat.mul_div_le ..
  have h₂ : L^3*(n/L^4) ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.mul_div_le ..)
  have bitsPay : L^3*L ≤ n := by rwa [←Nat.pow_succ]
  have h₃ : L^3*s ≤ 3*n := by
    have q := Nat.mul_le_mul_left (L^3) high
    rw [Nat.mul_add,Nat.mul_succ] at q
    omega
  have pay : L^3*(8*(n/L^3+1)+(s+5*(L+1))+2) ≤ 32*n := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add (L^3) s, Nat.mul_left_comm _ 8,
      Nat.mul_left_comm _ 5,Nat.mul_succ (L^3),Nat.mul_succ (L^3),Nat.mul_comm (L^3) 2]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 32 by decide)
  apply Nat.le_trans _ pay
  rw [←Nat.mul_assoc 32,←Nat.mul_assoc 32]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.mul_le_mul_right _ bits)
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.le_refl _


/-- Choose every integer parameter of generation, counting and transfer
simultaneously, for each prescribed precision r and sufficiently large n. -/
theorem plan (r : Nat) (hr : 0 < r) :
    ∃ M : Nat, ∀ n ≥ M, ∃ s l j b P d u : Nat,
      let L := n.log2
      let a := L^3
      n = s+j*l ∧ 2 ≤ s ∧ 3 ≤ l ∧ l ≤ s ∧ 1 ≤ L ∧ 0 < P ∧ n ≤ s*L^4 ∧
      1000*a*P*2^(l+1)*(l+1)^2 ≤ s ∧ 8*a*(4096*(l+1)^2*d)*L^36 ≤ s ∧
      d ≤ s ∧ 20*u ≤ d ∧ n^3 ≤ P*u^3 ∧ 2*(3*j+a*P*2^(l+1)) ≤ a*b ∧
      2*r*L*(3*s+j*(l+1)) ≤ 2*r*L*n+(2*r+1)*n ∧
      Tilts.penalty*r^2*L^2*(b+(s+5*(L+1))+2) ≤ n := by
  obtain ⟨B,save⟩ := poly_saving 8000 174 (8*r) (by omega)
  let T := B + 5242880 + 32*r + 32*(Tilts.penalty*r^2)
  refine ⟨2^T,?_⟩
  intro n large
  let L := n.log2
  have pn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) large
  have bits : T ≤ L := (Nat.le_log2 (Nat.ne_of_gt pn)).mpr large
  unfold T at bits
  have pos : 0 < L := by omega
  let l := ((8*r-1)*L)/(8*r)
  obtain ⟨pl,le,hi,lo,wide⟩ := plan_width hr (show 8*r ≤ L by omega)
  have enough : 8000*L^174*2^l ≤ n :=
    Nat.le_trans (save L l (by omega) hi) (Nat.log2_self_le (Nat.ne_of_gt pn))
  have room (q : Nat) (hq : q ≤ 174) : L^q ≤ n := by
    apply Nat.le_trans (Nat.pow_le_pow_right pos hq)
    apply Nat.le_trans _ enough
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    exact Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨s,j,parts,_,fit,seed,high⟩ := plan_partition hr (by omega) (room 4 (by decide)) pl le
  have enoughSeed : L ≤ s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L^4 from Nat.pow_pos pos)
    apply Nat.le_trans _ fit
    rw [Nat.mul_comm,←Nat.pow_succ]
    exact room 5 (by decide)
  have names := pay_names pos le fit enough
  obtain ⟨gap,small⟩ := pay_gaps (by omega) le fit (room 55 (by decide))
  let u := n/L^55+1
  exact ⟨s,l,j,8*(n/L^3+1),L^165,20*u,u,parts,by omega,by omega,by omega,
    pos,Nat.pow_pos pos,fit,names,gap,small,Nat.le_refl _,cubic_cost pos n,
    budget_size pos parts pl names,plan_cost parts lo seed,
    budget_loss pos (room 4 (by decide)) high (by omega)⟩

end BurntMean
