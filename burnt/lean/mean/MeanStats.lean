import mean.MeanPass
import mean.MeanFraction

/-! Sum the window estimates over histories, including their multiplicities. -/
namespace BurntMean.Named
open Coins
variable {zs : List State} {parts : List Cell} {t k s l j a d n : Nat}

private theorem length_as_mass {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = mass xs (fun x => (f x).length) := by
  induction xs <;> simp_all

theorem cells_le (h : ∀ z ∈ zs, Valid t z) (hk : 0 < k)
    (part : Partition (ws k zs) parts) : parts.length ≤ 2*t*zs.length := by
  have nonempty : parts.length ≤ parts.flatten.length := by
    rw [List.flatten_eq_flatMap,length_as_mass]
    simpa only [Nat.mul_one] using
      (mass_lower (f := fun c : Cell => c.length) (a := 1) (xs := parts) (by
        intro c hc
        obtain ⟨i,F⟩ := part.2 _ hc
        change 1 ≤ c.length
        rw [F.size]
        exact Nat.pow_pos (by decide)))
  rw [← part.1.length_eq,ws,length_as_mass] at nonempty
  rw [Nat.mul_comm _ zs.length]
  apply Nat.le_trans nonempty
  apply mass_upper
  intro z hz
  have ok := h _ hz
  rw [← ok.len]
  exact window_count ok.stack hk (windows_nd _ _) (fun _ m => mem_windows.mp m)

theorem cost_sum (h : ∀ z ∈ zs, Valid (t+l) z) (no : ∀ z ∈ zs, NoShort z.word l)
    (part : Partition (ws (l+1) zs) parts) (a : Nat) :
    2*t*mass zs (fun z => charge a t l z.word) ≤
      a*2^(l+1)*(parts.length + zs.length*(l+1)) + 2*t*zs.length := by
  have bound : mass zs (fun z => ways t l z.word) ≤ parts.length + zs.length*(l+1) := by
    have pay := mass_le (xs := zs) (fun z hz => ways_passing (s := t) (l := l)
      (h z hz).stack (no z hz))
    rw [mass_add,mass_const] at pay
    refine Nat.le_trans pay (Nat.add_le_add_right ?_ _)
    have eq : mass zs (fun z => passing (windows z.word (l+1))) = passing (ws (l+1) zs) := by
      clear part h no pay
      induction zs with
      | nil => simp [passing,ws]
      | cons z zs ih =>
        unfold ws passing at *
        rw [mass_cons,List.flatMap_cons,List.filter_append,List.length_append,ih]
    rw [eq]
    exact part.passing_le
  have point (z : State) : 2*t*charge a t l z.word ≤ a*2^(l+1)*ways t l z.word + 2*t := by
    unfold charge
    have := Nat.mul_div_le (a*2^l*ways t l z.word) t
    rw [Nat.pow_succ 2 l]
    grind
  have total := mass_le (xs := zs) (fun z _ => point z)
  rw [mass_mul,mass_add,mass_mul,mass_const,Nat.mul_comm zs.length] at total
  exact Nat.le_trans total (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

theorem blocked_sum (hs : 2 ≤ s) (hl : 1 ≤ l) (size : s+j*l ≤ n)
    (seed : n ≤ s*n.log2^4) (ha : 0 < a)
    (small : 8*a*(4096*(l+1)^2*d)*n.log2^36 ≤ s)
    (hp : 1 ≤ n.log2)
    (cov : ∀ z ∈ output a s l j, Covered (s+j*l) (l+1) z) :
    let t := s+j*l
    let xs := output a s l j
    a * mass (ws (l+1) xs) (blocked t d) ≤ (2*t*a+t)*xs.length := by
  intro t xs
  let H := 4096*(l+1)^2*d
  let m := t-1
  have ht : s ≤ t := Nat.le_add_right _ _
  have hm : 0 < m := by unfold m; omega
  have gap : 2*(a*H*(2*n.log2^36)) ≤ m := by
    have eq : 2*(2*(a*H*(2*n.log2^36))) = 8*a*H*n.log2^36 := by grind
    change 8*a*H*n.log2^36 ≤ s at small
    unfold m; omega
  have room : H ≤ m := by
    have pos := Nat.pow_pos (n := 36) hp
    have le := Nat.le_mul_of_pos_right (a*H) (show 0 < 2*n.log2^36 by omega)
    have := Nat.le_mul_of_pos_left H ha
    omega
  have bud := history_budget (d := d) (k := l) hs hl (Nat.le_refl _) size seed a 0 room
  let g := fun z : State => cost m d (l+1) z.board z.order
  change m * mass xs g ≤ H * (t*(2*n.log2^36)) * xs.length at bud
  have le : a*(2*mass xs g) ≤ t*xs.length := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = 2*a*(m*mass xs g) := by ac_rfl
      _ ≤ 2*a*(H*(t*(2*n.log2^36))*xs.length) := Nat.mul_le_mul_left _ bud
      _ = 2*(a*H*(2*n.log2^36)) * (t*xs.length) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ gap
  have many := mass_le (xs := xs) (fun z hz => blocked_one
    (valid_output (s := s) (by omega) a l j z hz) (cov z hz) (Nat.succ_pos _) d)
  rw [mass_add,mass_const,mass_mul] at many
  rw [ws,mass_flat]
  apply Nat.le_trans (Nat.mul_le_mul_left a many)
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (Nat.le_of_eq (by unfold t; ac_rfl)) le

end BurntMean.Named
