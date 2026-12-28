import Std

/-!
# Paired insertions on signed cuts

A rank i means the cut immediately after the ith signed letter.
The second coordinate records the orientation of that cut. With an
isolated cut of rank i, two disjoint families of triples of insertion
positions have identical effects on all other marked cuts. At i the
final ranks agree and the orientations are opposite.
-/
namespace BurntMean.Coins

abbrev Mark := Nat × Bool
abbrev Triple := Nat × Nat × Nat

def step (j : Nat) (x : Mark) : Mark :=
  if x.1 < j then (j - x.1,!x.2) else (x.1 + 1,x.2)

def run (q : Triple) (x : Mark) :=
  step q.2.2 (step q.2.1 (step q.1 x))

def InBox (a b c : Nat) (q : Triple) :=
  1 ≤ q.1 ∧ q.1 ≤ a ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ b ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ c

def choose (i b : Nat) (coin : Bool) (q : Triple) : Triple :=
  let p := b + q.1
  if coin then (i+p,p+q.2.1,q.2.1+q.2.2) else (i+p,q.2.1,p+1+q.2.2)

variable {t d b i : Nat} {q r : Triple} {x : Mark}

/-- The parameters are chosen from a cube of side b. The two images
in the larger box of all possible insertions do not intersect. -/
theorem injective (i : Nat) {c e : Bool} (hq : InBox b b b q) (hr : InBox b b b r)
    (same : choose i b c q = choose i b e r) : c = e ∧ q = r := by
  unfold InBox at hq hr
  cases c <;> cases e <;> simp [choose,Prod.ext_iff] at same ⊢ <;> omega

theorem admissible (dt : d ≤ t) (small : 20*b ≤ d) (bottom : i+2*b ≤ t)
    (c : Bool) (h : InBox b b b q) :
    InBox t (t+1) (t+2) (choose i b c q) := by
  unfold InBox at h
  cases c <;> simp [choose,InBox] <;> omega

/-- Only the coin decides whether the designated orientation changes. -/
theorem designated (i : Nat) (s c : Bool) (h : InBox b b b q) :
    run (choose i b c q) (i,s) = (q.2.2,if c then !s else s) := by
  unfold InBox at h
  have p : i < i + (b + q.1) := by omega
  have e : i + (b + q.1) - i = b + q.1 := by omega
  cases c
  · simp [run,choose,step,p,e,show ¬ b + q.1 < q.2.1 by omega,
        show b + q.1 + 1 < b + q.1 + 1 + q.2.2 by omega]
  · simp [run,choose,step,p,e,show b + q.1 < b + q.1 + q.2.1 by omega,
        show q.2.1 < q.2.1 + q.2.2 by omega]

def Apart (i d j : Nat) : Prop := i + d ≤ j ∨ j + d ≤ i

/-- Other marked cuts undergo their shared first update, then simply
shift two positions to the right. -/
theorem other (small : 20*b ≤ d) (far : Apart i d x.1) (c : Bool) (h : InBox b b b q) :
    let z := step (i + (b + q.1)) x
    run (choose i b c q) x = (z.1+2,z.2) := by
  let z := step (i + (b + q.1)) x
  have high : d ≤ z.1 := by
    unfold InBox at h
    unfold Apart at far
    unfold z step
    split <;> dsimp <;> omega
  unfold InBox at h
  have go (l m : Nat) (a : l ≤ z.1) (e : m ≤ z.1+1) :
      step m (step l z) = (z.1+2,z.2) := by
    simp only [step, if_neg (Nat.not_lt.mpr a), if_neg (Nat.not_lt.mpr e)]
  cases c
  · change step (b+q.1+1+q.2.2) (step q.2.1 z) = (z.1+2,z.2)
    exact go _ _ (by omega) (by omega)
  · change step (q.2.1+q.2.2) (step (b+q.1+q.2.1) z) = (z.1+2,z.2)
    exact go _ _ (by omega) (by omega)


private def cross {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

private theorem cross_mem {α β : Type} {xs : List α} {ys : List β} {z : α × β} :
    z ∈ cross xs ys ↔ z.1 ∈ xs ∧ z.2 ∈ ys := by
  cases z
  simp [cross]

private theorem cross_length {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    unfold cross at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

private theorem cross_nodup {α β : Type} {xs : List α} {ys : List β}
    (dx : xs.Nodup) (dy : ys.Nodup) : (cross xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ dy
    intro a b ne e
    exact ne (Prod.mk.inj e).2
  · apply List.Pairwise.imp _ dx
    intro x y ne v hv w hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact fun e => ne (Prod.mk.inj e).1

def box (a b c : Nat) := cross (List.range' 1 a) (cross (List.range' 1 b) (List.range' 1 c))

theorem box_mem {a b c : Nat} : q ∈ box a b c ↔ InBox a b c q := by
  simp only [box,cross_mem,List.mem_range',InBox]
  constructor
  · rintro ⟨⟨i,_,_⟩,⟨j,_,_⟩,k,_,_⟩
    omega
  · intro h
    exact ⟨⟨q.1-1,by omega,by omega⟩,⟨q.2.1-1,by omega,by omega⟩,
      ⟨q.2.2-1,by omega,by omega⟩⟩

theorem box_length (a b c : Nat) : (box a b c).length = a*b*c := by
  simp [box,cross_length,Nat.mul_assoc]

theorem box_nodup (a b c : Nat) : (box a b c).Nodup :=
  cross_nodup (List.nodup_range' _) (cross_nodup (List.nodup_range' _) (List.nodup_range' _))

def paired (i b : Nat) :=
  (box b b b).map (choose i b false) ++ (box b b b).map (choose i b true)

theorem paired_length (i b : Nat) : (paired i b).length = 2*b^3 := by
  simp [paired,box_length,Nat.two_mul,Nat.pow_succ]

theorem paired_nodup (i b : Nat) : (paired i b).Nodup := by
  have nd (c : Bool) : ((box b b b).map (choose i b c)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (box_nodup b b b)
    intro u v hu hv ne e
    exact ne (injective i (box_mem.mp hu) (box_mem.mp hv) e).2
  refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
  intro x hx y hy e
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  exact Bool.false_ne_true (injective i (box_mem.mp hv) (box_mem.mp hw) e).1

private theorem partition {α : Type} {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    ∃ rest, ys.Perm (xs ++ rest) := by
  induction xs generalizing ys with
  | nil => exact ⟨_,.refl _⟩
  | cons a xs ih =>
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (sub (.head _))
    have rem : xs ⊆ p ++ q := by
      intro y hy
      have m := sub (.tail _ hy)
      simp only [List.mem_append,List.mem_cons] at m ⊢
      exact m.elim Or.inl fun g => Or.inr (g.resolve_left (fun e => na (e ▸ hy)))
    obtain ⟨rest,h⟩ := ih tail rem
    exact ⟨rest,List.perm_middle.trans (h.cons _)⟩

/-- The pairing is an exact rearrangement of the uniform experiment.
Its two outcomes each occupy b³ of the t(t+1)(t+2) atoms. -/
theorem decompose (dt : d ≤ t) (small : 20*b ≤ d) (bottom : i+2*b ≤ t) :
    ∃ rest, (box t (t+1) (t+2)).Perm (paired i b ++ rest) ∧
      2*b^3 + rest.length = t*(t+1)*(t+2) := by
  have sub : paired i b ⊆ box t (t+1) (t+2) := by
    intro w h
    rw [paired,List.mem_append,List.mem_map,List.mem_map] at h
    rcases h with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩ <;>
      exact box_mem.mpr (admissible dt small bottom _ (box_mem.mp hq))
  obtain ⟨rest,eq⟩ := partition (paired_nodup i b) sub
  refine ⟨rest,eq,?_⟩
  simpa only [List.length_append,paired_length,box_length] using eq.symm.length_eq


/-- For d ≥ 20 and b = ⌊d/20⌋ the paired fraction is at least
(d/m)³ / 256000, written with positive denominators cleared. -/
theorem paired_fraction {m : Nat} (i : Nat) (hd : 20 ≤ d) (dt : d ≤ t) (tm : t ≤ m) :
    d^3 * (box t (t+1) (t+2)).length ≤
      256000 * m^3 * (paired i (d/20)).length := by
  rw [paired_length,box_length]
  have left := Nat.pow_le_pow_left (show d ≤ 40 * (d/20) by omega) 3
  have right : t*(t+1)*(t+2) ≤ (2*m)^3 := by
    rw [show (2*m)^3 = (2*m)*(2*m)*(2*m) by simp [Nat.pow_succ]]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul left right)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_of_eq
  calc
    _ = (40^3 * 2^3) * m^3 * (d/20)^3 := by ac_rfl
    _ = (256000 * 2) * m^3 * (d/20)^3 := by rfl
    _ = _ := by ac_rfl

/-- Toggle the orientation at one output rank. -/
def toggle (y : Nat) (m : Mark) :=
  if m.1 = y then (m.1,!m.2) else m

/-- The pairing acts on an entire marked trial by a single toggle.
It keeps the rank of each marked cut fixed between its two outcomes. -/
theorem isolate {marks : List Mark} (small : 20*b ≤ d)
    (space : ∀ x ∈ marks, x.1 = i ∨ Apart i d x.1) (h : InBox b b b q) :
    marks.map (run (choose i b true q)) =
      (marks.map (run (choose i b false q))).map (toggle q.2.2) := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨j,s⟩ m
  rcases space _ m with e|e
  · change j = i at e
    subst j
    simp [designated i s _ h,toggle]
  · let z := step (i+(b+q.1)) (j,s)
    have lower : d ≤ z.1 := by
      unfold InBox at h
      unfold Apart at e
      dsimp at e
      unfold z step
      split <;> dsimp <;> omega
    have miss : z.1+2 ≠ q.2.2 := by unfold InBox at h; omega
    rw [Function.comp_apply,other small e true h,other small e false h]
    exact (if_neg miss).symm

end BurntMean.Coins
