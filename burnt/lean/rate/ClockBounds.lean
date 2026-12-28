import rate.Quantitative

/-!
Quantitative choice of clock parameters. The neighborhood radius
covers an entire trimmed component. The number of cells is singly
exponential in the precision scale, while a ball of the requisite
radius can be doubly exponential.
-/
namespace BurntLimit.Rate

open Wiring FinalSteps Timing Clocks Incidences

variable {h C x y a b i j : Nat}

def windows (h : Nat) : List Balance.Key :=
  let ids := List.range (6*h+1)
  ids.map (Prod.mk false) ++ ids.map (Prod.mk true)

theorem window_mem (h : Nat) (early : Bool) (win : Nat) :
    (early,win) ∈ windows h ↔ win ≤ 6*h := by
  cases early <;> simp [windows,Nat.lt_succ_iff]

theorem windows_unique (h : Nat) : (windows h).Nodup := by
  have unique (side : Bool) : ((List.range (6*h+1)).map (Prod.mk side)).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (Prod.mk.inj e).2) List.nodup_range
  refine List.nodup_append.mpr ⟨unique _,unique _,?_⟩
  intro u m v n e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp n
  exact Bool.false_ne_true (Prod.mk.inj e).1

def clockCapacity (h : Nat) := 2^(16*h^2*(h.log2+1))

def clocks (h : Nat) : Parameters h :=
  ⟨componentSize h,extent h,clockCapacity h,clockCapacity h,windows h,
    by unfold extent distance; omega,windows_unique h⟩

private theorem grow (ha : x ≤ 2^a) (hab : a ≤ b) : x ≤ 2^b :=
  Nat.le_trans ha (Nat.pow_le_pow_right (by decide) hab)

private theorem times (ha : x ≤ 2^a) (hb : y ≤ 2^b) : x*y ≤ 2^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem plus (ha : x ≤ 2^a) (hb : y ≤ 2^b) : x+y ≤ 2^(a+b+1) := by
  have h1 := grow ha (Nat.le_add_right a b)
  have h2 := grow hb (Nat.le_add_left b a)
  rw [Nat.pow_succ]
  omega

private theorem five (r : Nat) : 5^r ≤ 2^(3*r) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem power (h : Nat) : h ≤ 2^h := Nat.le_of_lt Nat.lt_two_pow_self

private theorem component (hh : 4 ≤ h) :
    componentSize h ≤ 2^(5*(h^2*(h.log2+1))) := by
  have hm := Nat.lt_log2_self (n := h)
  have size : h+2 ≤ 2^(2*(h.log2+1)) := by
    refine grow (a := h.log2+1+1) ?_ (by omega)
    rw [Nat.pow_succ]
    omega
  have high := Nat.pow_le_pow_left size (h*h+h*h)
  rw [← Nat.pow_mul] at high
  refine grow (times high (power h)) ?_
  have small := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) h)
    (Nat.le_mul_of_pos_right _ (show 0 < h.log2+1 by omega))
  rw [show 2*(h.log2+1)*(h*h+h*h) = 4*(h^2*(h.log2+1)) by
    simp only [Nat.pow_two]; grind]
  omega

private theorem watches (hh : 4 ≤ h) (k : Nat) :
    watchBound h k ≤ 2^((8*h)*(k+1)) ∧ watchBackBound h k ≤ 2^((8*h)*(k+1)) := by
  have front : readBound h + 1 ≤ 2^(8*h) :=
    grow (plus (times (five h) (by decide : 2 ≤ 2^1)) (by decide : 1 ≤ 2^0)) (by omega)
  have back : readBackBound h + 1 ≤ 2^(8*h) :=
    grow (plus (times (times (times (by decide : 2 ≤ 2^1) (power h))
      (by decide : 2 ≤ 2^1)) (five h)) (by decide : 1 ≤ 2^0)) (by omega)
  induction k with
  | zero =>
    rw [Nat.mul_one,watchBound,watchBackBound]
    exact ⟨front,back⟩
  | succ k ih =>
    let q := (8*h)*(k+1)
    have fit : 8*h ≤ q := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have up := grow front fit
    have dn := grow back fit
    have a := grow (times (five h) ih.1) (by omega : 3*h+q ≤ q+(8*h-1))
    have b := grow (times ih.2 (five h)) (by omega : q+3*h ≤ q+(8*h-1))
    have c := grow up (Nat.le_add_right q (8*h-1))
    have d := grow dn (Nat.le_add_right q (8*h-1))
    rw [Nat.mul_succ,show 8*h*(k+1)+8*h = q+(8*h-1)+1 by omega,Nat.pow_succ,
      watchBound,watchBackBound]
    omega

private theorem growth (hh : 4 ≤ h) :
    let x := h^3*(h.log2+1)
    h ≤ x ∧ clockCapacity h ≤ 2^(16*x) ∧ componentSize h ≤ 2^(5*x) ∧
    extent h ≤ 2^(9*x) ∧ scopeBound h ≤ 2^(17*x) ∧ scopeBackBound h ≤ 2^(18*x) := by
  let x := h^3*(h.log2+1)
  have base : h^3 ≤ x := Nat.le_mul_of_pos_right _ (show 0 < h.log2+1 by omega)
  have small : h ≤ x := Nat.le_trans (Nat.le_self_pow (by decide) _) base
  have k : componentSize h ≤ 2^(5*x) := grow (component hh) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))))
  have len : extent h ≤ 2^(9*x) :=
    grow (plus (plus (power h) (times k (power h))) (power h)) (by omega)
  have lim : 8*h*(h*h+1) ≤ 16*x := by
    rw [show 8*h*(h*h+1) = 8*h^3+8*h by simp only [Nat.pow_succ,Nat.pow_zero]; grind]
    omega
  obtain ⟨front,back⟩ := watches hh (h*h)
  refine ⟨small,?_,k,len,?_,?_⟩
  · unfold clockCapacity
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (by decide)))
  · exact grow (plus (by decide : 1 ≤ 2^0) (times (by decide : 2 ≤ 2^1) front)) (by omega)
  · exact grow (plus (times (by decide : 2 ≤ 2^1) (power h))
      (times back (by decide : 4 ≤ 2^2))) (by omega)

private theorem ticks {K F U : Nat} (hh : 4 ≤ h) (hx : h ≤ x)
    (k : K ≤ 2^(5*x)) (f : F ≤ 2^(16*x)) (u : U ≤ 2^(16*x)) :
    span h K F U ≤ 2^(45*x) :=
  grow (plus (plus (times (power h) k)
    (times (power h) (times (times f u) (times (by decide : 2 ≤ 2^1) k))))
    (by decide : 1 ≤ 2^0)) (by omega)

theorem cells_bound (hh : 4 ≤ h) (hc : 128 ≤ C) :
    (clocks h).cells ≤ 2^(C*h^3*(h.log2+1)) := by
  let x := h^3*(h.log2+1)
  obtain ⟨le,cap,k,_⟩ := growth hh
  have t : (clocks h).ticks ≤ 2^(45*x) := ticks hh le k cap cap
  have key : (clocks h).keys.length ≤ 2^(3*x+10) := by
    change (windows h).length ≤ _
    rw [show (windows h).length = 2*(6*h+1) by simp [windows];omega]
    exact grow (times (by decide : 2 ≤ 2^1)
      (plus (times (by decide : 6 ≤ 2^3) (power h)) (by decide : 1 ≤ 2^0))) (by omega)
  have both : (clocks h).ticks+(clocks h).K ≤ 2^(45*x+1) := by
    have q : (clocks h).K ≤ 2^(45*x) := grow k (by omega)
    rw [Nat.pow_succ]
    omega
  have count := times key both
  have all := times t (times (by decide : 2 ≤ 2^1) count)
  unfold Parameters.cells
  rw [board_size,Nat.mul_assoc C]
  have budget := Nat.mul_le_mul_right x hc
  exact grow all (Nat.le_trans (by omega) budget)

private theorem dependencies {R : Nat} (hh : 4 ≤ h) (le : h ≤ x)
    (len : R ≤ 2^(9*x)) (front : scopeBound h ≤ 2^(17*x))
    (back : scopeBackBound h ≤ 2^(18*x)) :
    (width h R + 2*h*width h R) * (2*h*load h R) ≤ 2^(2^(128*x)) := by
  have two : 2 ≤ 2^1 := by decide
  have one : 1 ≤ 2^0 := by decide
  have b := five R
  have sm := power h
  have span := plus (plus one (plus (times (plus sm (times b two)) front) one))
    (plus (plus sm b) (plus sm two))
  have traffic := plus (plus (plus two b) (times (plus back one) (times two b))) two
  have full := times (plus span (times (times two sm) span)) (times (times two sm) traffic)
  have room : 2^(9*x+8) ≤ 2^(128*x) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at room
  have size := grow (power x) (by omega : x ≤ 9*x)
  exact grow full (by omega)

theorem degree_bound (hh : 4 ≤ h) (hc : 128 ≤ C) :
    (clocks h).degree ≤ 2^(2^(C*h^3*(h.log2+1))) := by
  obtain ⟨le,_,_,rad,fr,bk⟩ := growth hh
  refine grow (dependencies hh le rad fr bk) (Nat.pow_le_pow_right (by decide) ?_)
  rw [Nat.mul_assoc C]
  exact Nat.mul_le_mul_right _ hc

/-- Sufficient construction with no free clock sizes or degree bounds. -/
theorem fixed_construction {A W : Nat} (budget : factor A ≤ W) (hc : 128 ≤ C)
    (run : ∀ h : Nat, 4 ≤ h → ∀ n : Nat, ∀ xs : List Int,
      (xs.map Int.natAbs).Perm (List.range' 1 n) →
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → C*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, Connect xs (sorted n) (clocks h) A budget le) :
    Construction :=
  ⟨A,W,C,budget,by omega,fun h hh =>
    ⟨clocks h,cells_bound hh hc,degree_bound hh hc,run h hh⟩⟩

/-- The same capacity covers the number of vertices tested by one
component and the number of jobs that test any particular vertex. -/
theorem capacity_bound (hh : 4 ≤ h) :
    componentSize h * h * (2 * 5^(2*h*h+2)) ≤ clockCapacity h ∧
    5^(2*h*h+2) * (4*h) ≤ clockCapacity h := by
  have sm := Nat.le_self_pow (by decide : 2 ≠ 0) h
  have le : h^2 ≤ h^2*(h.log2+1) :=
    Nat.le_mul_of_pos_right _ (show 0 < h.log2+1 by omega)
  have size := five (2*h*h+2)
  have eq : 2*h*h = 2*h^2 := by rw [Nat.pow_two,Nat.mul_assoc]
  unfold clockCapacity
  rw [Nat.mul_assoc 16]
  exact ⟨grow (times (times (component hh) (power h)) (times (by decide : 2 ≤ 2^1) size))
      (by omega),
    grow (times size (times (by decide : 4 ≤ 2^2) (power h))) (by omega)⟩

end BurntLimit.Rate
