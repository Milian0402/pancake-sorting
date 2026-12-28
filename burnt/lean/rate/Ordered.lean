import rate.Bins

/-!
The block recurrence for ordered patterns in a grid. We index dimensions
by arbitrary sublists of the axes so a thick coordinate can be deleted.
The count of specifications uses s^a in place of choose(s,a).
-/
namespace BurntLimit.Rate.Ordered
open Boxes Completions
open scoped Classical

variable {a s q n k r : Nat} {js : List Nat} {ord : Bins} {xs : List Tuple}

def Agree (js : List Nat) (x y : Tuple) := ∀ j ∈ js, x j = y j

def Distinct (js : List Nat) (xs : List Tuple) :=
  xs.Pairwise (fun x y => ¬ Agree js x y)

def Inside (js : List Nat) (xs : List Tuple) (n : Nat) :=
  ∀ x ∈ xs, ∀ j ∈ js, x j < n

def Orders (a : Nat) (js : List Nat) (ord : Bins) :=
  ∀ j ∈ js, (ord j).Perm (List.range a)

def Pattern (a : Nat) (js : List Nat) (ord : Bins) (xs : List Tuple) :=
  ∃ t : Nat → Tuple, (∀ i < a, t i ∈ xs) ∧
    ∀ j ∈ js, (ord j).Pairwise (fun i l => t i j < t l j)

def Bound (a r n D : Nat) : Prop :=
  ∀ {js : List Nat} {ord : Bins} {xs : List Tuple}, js.Nodup → js.length = r →
    Orders a js ord → Distinct js xs → Inside js xs n →
    ¬ Pattern a js ord xs → xs.length ≤ D

def box (s : Nat) (x : Tuple) : Tuple := fun j => x j / s

theorem sub {t : List Tuple} (h : t.Sublist xs) (d : Distinct js xs) : Distinct js t :=
  List.Pairwise.sublist h d

theorem unbox {x y : Nat} (e : x / s = y / s) (f : x % s = y % s) :
    x = y := by
  rw [← Nat.div_add_mod x s, ← Nat.div_add_mod y s,e,f]

theorem pack {d : Nat} (dist : Distinct js xs) (vals : Bins)
    (small : ∀ j ∈ js, (vals j).length ≤ d) (hit : ∀ x ∈ xs, ∀ j ∈ js, x j ∈ vals j) :
    xs.length ≤ d^js.length := by
  induction js generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => exact Nat.le_refl _
      | cons y ys =>
        exact ((List.pairwise_cons.mp dist).1 y (.head _) (by simp [Agree])).elim
  | cons j js ih =>
    rw [List.length_cons, Nat.pow_succ']
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (small j (.head _)))
    apply count_cases (fun i x => x j = i)
    · exact fun x m => ⟨_,hit x m j (.head _),rfl⟩
    intro i _ ys sublist same
    have d' : Distinct js ys := by
      refine List.Pairwise.imp_of_mem ?_ (sub sublist dist)
      intro x y hx hy ne eq
      apply ne
      intro k mk
      rcases List.mem_cons.mp mk with rfl|m
      · exact (same _ hx).trans (same _ hy).symm
      · exact eq k m
    exact ih d' (fun k m => small _ (.tail _ m))
      (fun x mx k mk => hit _ (sublist.subset mx) k (.tail _ mk))

theorem reps (js : List Nat) (xs : List Tuple) (s : Nat) :
    ∃ ys : List Tuple, ys ⊆ xs.map (box s) ∧ Distinct js ys ∧
      ∀ x ∈ xs, ∃ y ∈ ys, Agree js (box s x) y := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp [Distinct],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,inc,d,cover⟩ := ih
    by_cases h : ∃ y ∈ ys, Agree js (box s x) y
    · refine ⟨ys,fun _ m => .tail _ (inc m),d,?_⟩
      intro z mz
      rcases List.mem_cons.mp mz with rfl|m
      · exact h
      · exact cover z m
    · refine ⟨box s x :: ys,List.cons_subset_cons _ inc,List.pairwise_cons.mpr
        ⟨fun y my e => h ⟨y,my,e⟩,d⟩,?_⟩
      intro z mz
      rcases List.mem_cons.mp mz with rfl|m
      · exact ⟨_,.head _, fun _ _ => rfl⟩
      · obtain ⟨y,mem,e⟩ := cover z m
        exact ⟨y,.tail _ mem,e⟩

theorem assign (ids vals : List Nat) (nd : ids.Nodup)
    (len : ids.length = vals.length) :
    ∃ f : Nat → Nat, ids.map f = vals := by
  induction ids generalizing vals with
  | nil => exact ⟨id,by simpa using len.symm⟩
  | cons i ids ih =>
    cases vals with
    | nil => contradiction
    | cons x vals =>
      obtain ⟨f,eq⟩ := ih vals (List.nodup_cons.mp nd).2 (by simpa using len)
      let g j := if j = i then x else f j
      refine ⟨g,?_⟩
      have old : ids.map g = ids.map f := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (e ▸ hj)
        simp [g,ne]
      rw [List.map_cons, old,eq]
      simp [g]

noncomputable def offsets (s : Nat) (js : List Nat) (xs : List Tuple) (y : Tuple) (j : Nat) :=
  (List.range s).filter fun z => decide (∃ x ∈ xs, Agree js (box s x) y ∧ x j % s = z)

theorem line {l : List Nat} (perm : l.Perm (List.range a)) (j : Nat) (y : Tuple)
    (many : a ≤ (offsets s js xs y j).length) :
    ∃ v ∈ grid s a, l.Pairwise (fun i k => v i < v k) ∧
      ∀ i < a, ∃ x ∈ xs, Agree js (box s x) y ∧ x j % s = v i := by
  let vals := offsets s js xs y j
  obtain ⟨u,eu⟩ := assign l (vals.take a) (perm.symm.nodup List.nodup_range)
    (by rw [perm.length_eq,List.length_range,List.length_take_of_le many])
  have mem (i) (hi : i < a) : u i ∈ vals := by
    apply List.take_subset a
    rw [← eu]
    exact List.mem_map_of_mem (perm.mem_iff.mpr (List.mem_range.mpr hi))
  obtain ⟨v,mv,ev⟩ := grid_rep (κ := s) (k := a) u (fun i hi =>
    List.mem_range.mp (List.mem_filter.mp (mem i hi)).1)
  have change : l.map v = l.map u := List.map_congr_left
    (fun i m => ev i (List.mem_range.mp (perm.mem_iff.mp m)))
  refine ⟨v,mv,?_,?_⟩
  · apply List.pairwise_map.mp
    rw [change,eu]
    exact (List.pairwise_lt_range.sublist List.filter_sublist).take
  · intro i hi
    rw [ev i hi]
    exact of_decide_eq_true (List.mem_filter.mp (mem i hi)).2

theorem limits {ys : List Tuple} (inc : ys ⊆ xs.map (box s)) (hs : 0 < s)
    (ok : Inside js xs (q*s)) : Inside js ys q := by
  intro y my j mj
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp (inc my)
  exact (Nat.div_lt_iff_lt_mul hs).mpr (ok x m j mj)

theorem blowup {ys : List Tuple} (inc : ys ⊆ xs.map (box s))
    (p : Orders a js ord) (found : Pattern a js ord ys) : Pattern a js ord xs := by
  obtain ⟨t,inY,sorted⟩ := found
  have lift (i : Nat) : ∃ x, i < a → x ∈ xs ∧ box s x = t i := by
    by_cases h : i < a
    · obtain ⟨x,m,u⟩ := List.mem_map.mp (inc (inY i h))
      exact ⟨x,fun _ => ⟨m,u⟩⟩
    · exact ⟨t i,fun bad => (h bad).elim⟩
  let f i := Classical.choose (lift i)
  have h (i) (hi : i < a) := Classical.choose_spec (lift i) hi
  refine ⟨f,fun i hi => (h i hi).1,?_⟩
  intro j mj
  have e (i) (m : i ∈ ord j) : box s (f i) = t i :=
    (h i (List.mem_range.mp ((p j mj).mem_iff.mp m))).2
  refine List.Pairwise.imp_of_mem ?_ (sorted j mj)
  intro i l mi ml lt
  rw [← e i mi,← e l ml] at lt
  exact Nat.lt_of_div_lt_div lt

theorem fiber {ys : List Tuple} {y : Tuple} {d : Nat} (dist : Distinct js ys)
    (hs : 0 < s) (inc : ys ⊆ xs) (same : ∀ x ∈ ys, Agree js (box s x) y)
    (cap : ∀ j ∈ js, (offsets s js xs y j).length ≤ d) :
    ys.length ≤ d ^ js.length := by
  let rem := fun x : Tuple => fun j => x j % s
  rw [← List.length_map (f := rem)]
  apply pack _ (offsets s js xs y) cap
  · intro z mz j mj
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mz
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hs),
      decide_eq_true ⟨x,inc m,same x m,rfl⟩⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ dist
    intro x z hx hz ne eq
    exact ne fun j mj => unbox ((same x hx j mj).trans (same z hz j mj).symm) (eq j mj)

def Forces (a s : Nat) (js : List Nat) (xs : List Tuple) (j : Nat)
    (ord : Bins) (v y : Tuple) :=
  (ord j).Pairwise (fun i k => v i < v k) ∧
  ∀ i < a, ∃ x ∈ xs, Agree js (box s x) y ∧ x j % s = v i

theorem restore {ys : List Tuple} {j b : Nat} {v : Tuple}
    (p : Orders a js ord)
    (same : ∀ y ∈ ys, y j = b) (forces : ∀ y ∈ ys, Forces a s js xs j ord v y)
    (found : Pattern a (js.erase j) ord ys) (ha : 0 < a) :
    Pattern a js ord xs := by
  obtain ⟨t,inY,sorted⟩ := found
  have lift (i : Nat) : ∃ x, i < a → x ∈ xs ∧ Agree js (box s x) (t i) ∧ x j % s = v i := by
    by_cases h : i < a
    · obtain ⟨x,m,u⟩ := (forces _ (inY i h)).2 i h
      exact ⟨x,fun _ => ⟨m,u⟩⟩
    · exact ⟨t i,fun bad => (h bad).elim⟩
  let f i := Classical.choose (lift i)
  have h (i) (hi : i < a) : f i ∈ xs ∧ Agree js (box s (f i)) (t i) ∧ f i j % s = v i :=
    Classical.choose_spec (lift i) hi
  refine ⟨f,fun i hi => (h i hi).1,?_⟩
  intro l ml
  have get (i) (m : i ∈ ord l) := List.mem_range.mp ((p l ml).mem_iff.mp m)
  by_cases e : l = j
  · subst l
    have value (i) (mi : i ∈ ord j) : f i j = s*b + v i := by
      have hi := get i mi
      have quotient : f i j / s = b := ((h i hi).2.1 j ml).trans (same _ (inY i hi))
      rw [← Nat.div_add_mod (f i j) s,quotient,(h i hi).2.2]
    refine List.Pairwise.imp_of_mem ?_ (forces _ (inY 0 ha)).1
    intro i k mi mk lt
    rw [value i mi,value k mk]
    exact Nat.add_lt_add_left lt _
  · refine List.Pairwise.imp_of_mem ?_ (sorted l ((List.mem_erase_of_ne e).mpr ml))
    intro i k mi mk lt
    rw [← (h i (get i mi)).2.1 l ml,← (h k (get k mk)).2.1 l ml] at lt
    exact Nat.lt_of_div_lt_div lt

theorem thick {ys : List Tuple} {D : Nat} (ha : 0 < a) (nd : js.Nodup)
    (p : Orders a js ord) (d : Distinct js ys) (inside : Inside js ys q)
    (big : ∀ y ∈ ys, ∃ j ∈ js, a ≤ (offsets s js xs y j).length)
    (no : ¬Pattern a js ord xs) (bound : Bound a (js.length-1) q D) :
    ys.length ≤ js.length*(q*(s^a*D)) := by
  apply count_cases (fun j y => a ≤ (offsets s js xs y j).length) big
  intro j mj t sub1 wide
  rw [← List.length_range (n := q)]
  apply count_cases (fun b y => y j = b)
  · intro y m
    exact ⟨_,List.mem_range.mpr (inside _ (sub1.subset m) _ mj),rfl⟩
  intro b _ u sub2 same
  rw [← grid_size s a]
  apply count_cases (Forces a s js xs j ord)
  · exact fun y m => line (p _ mj) j y (wide y (sub2.subset m))
  intro v _ w sub3 forces
  have eq (z) (mz : z ∈ w) := same z (sub3.subset mz)
  have subw := sub3.trans (sub2.trans sub1)
  apply bound (ord := ord) (nd.erase j) (List.length_erase_of_mem mj)
    (fun l ml => p _ (List.mem_of_mem_erase ml))
  · refine List.Pairwise.imp_of_mem ?_ (sub subw d)
    intro x y mx my ne e
    apply ne
    intro l ml
    by_cases h : l = j
    · subst l; exact (eq x mx).trans (eq y my).symm
    · exact e l ((List.mem_erase_of_ne h).mpr ml)
  · exact fun x mx l ml => inside x (subw.subset mx) l (List.mem_of_mem_erase ml)
  · exact fun h => no (restore p eq forces h ha)

theorem split {P : Tuple → Prop} {A B : Nat}
    (l : ∀ t : List Tuple, t.Sublist xs → (∀ x ∈ t, P x) → t.length ≤ A)
    (r : ∀ t : List Tuple, t.Sublist xs → (∀ x ∈ t, ¬ P x) → t.length ≤ B) :
    xs.length ≤ A+B := by
  let f x := decide (P x)
  have size := Nat.add_le_add (l (xs.filter f) List.filter_sublist (fun _ m =>
      of_decide_eq_true (List.mem_filter.mp m).2))
    (r (xs.filter (fun x => !f x)) List.filter_sublist (fun x m h => by
      have := (List.mem_filter.mp m).2; simp [f,h] at this))
  have eq (us : List Tuple) :
      (us.filter f).length + (us.filter (fun x => !f x)).length = us.length := by
    induction us with
    | nil => rfl
    | cons x us ih => cases h : f x <;> simp [h] <;> omega
  rwa [eq] at size

theorem recurrence {U D : Nat} (ha : 0 < a) (hs : 0 < s)
    (ordinary : Bound a r q U) (low : Bound a (r-1) q D) :
    Bound a r (q*s) (U*(a-1)^r + r*(q*(s^a*D))*s^r) := by
  intro js ord xs nd len p d inside no
  let rich (y : Tuple) := ∃ j ∈ js, a ≤ (offsets s js xs y j).length
  apply split (P := fun x => ¬ rich (box s x))
  · intro t st thin
    obtain ⟨ys,inc,ds,cover⟩ := reps js t s
    have old : ys ⊆ xs.map (box s) := inc.trans (st.map _).subset
    have size := ordinary nd len p ds (limits old hs inside) (fun h => no (blowup old p h))
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ size)
    apply count_cases (fun y x => Agree js (box s x) y) cover
    intro y my u sub' eq
    rw [← len]
    apply fiber (sub (sub'.trans st) d) hs (sub'.trans st).subset eq
    intro j mj
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (inc my)
    exact Nat.le_pred_of_lt (Nat.lt_of_not_ge (fun h => thin x m ⟨j,mj,h⟩))
  · intro t st fat
    obtain ⟨ys,inc,ds,cover⟩ := reps js t s
    have old : ys ⊆ xs.map (box s) := inc.trans (st.map _).subset
    have wide (y) (my : y ∈ ys) : rich y := by
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp (inc my)
      exact Classical.byContradiction (fat x m)
    rw [← len] at low ⊢
    have size := thick ha nd p ds (limits old hs inside) wide no low
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ size)
    apply count_cases (fun y x => Agree js (box s x) y) cover
    intro y _ u sub' eq
    apply fiber (sub (sub'.trans st) d) hs (sub'.trans st).subset eq
    intro j _
    apply Nat.le_trans (List.length_filter_le ..)
    simp

theorem one (pn : 0 < n) : Bound a 1 n a := by
  intro js ord xs _ len p d inside no
  let z : Tuple := fun _ => 0
  have zero (x) (mx : x ∈ xs) : Agree js (box n x) z :=
    fun j mj => Nat.div_eq_of_lt (inside x mx j mj)
  rw [← Nat.pow_one a,← len]
  apply fiber d pn (fun _ m => m) zero
  intro j mj
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨v,_,sorted,lift⟩ := line (p _ mj) j z (Nat.le_of_lt many)
  have pick (i : Nat) : ∃ x : Tuple, i < a → x ∈ xs ∧ x j = v i := by
    by_cases h : i < a
    · obtain ⟨x,m,_,eq⟩ := lift i h
      rw [Nat.mod_eq_of_lt (inside _ m _ mj)] at eq
      exact ⟨x,fun _ => ⟨m,eq⟩⟩
    · exact ⟨z,fun bad => (h bad).elim⟩
  apply no
  refine ⟨fun i => Classical.choose (pick i),fun i hi => (Classical.choose_spec (pick i) hi).1,?_⟩
  intro l ml
  have e : l = j := by
    match js with
    | [] => contradiction
    | [_] => exact (List.mem_singleton.mp ml).trans (List.mem_singleton.mp mj).symm
    | _::_::_ => simp at len
  subst l
  have eq (i) (mi : i ∈ ord j) :=
    (Classical.choose_spec (pick i) (List.mem_range.mp ((p j mj).mem_iff.mp mi))).2
  refine List.Pairwise.imp_of_mem ?_ sorted
  intro i k mi mk lt
  simpa only [eq i mi,eq k mk] using lt

theorem envelope {b d : Nat} (hr : 2 ≤ r)
    (thin : 2*(a-1)^r ≤ s^(r-1)) (scale : 2*r*s^a*s ≤ b) :
    b*d*q^(r-1)*(a-1)^r + r*(q*(s^a*(d*q^(r-2))))*s^r ≤ b*d*(q*s)^(r-1) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [Nat.mul_add,show 2*(b*d*(q*s)^(r-1)) = b*d*(q*s)^(r-1) + b*d*(q*s)^(r-1)
    by rw [Nat.two_mul]]
  apply Nat.add_le_add
  · rw [Nat.mul_pow q]
    apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_left (b*d*q^(r-1)) thin)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _)))
    exact Nat.le_of_eq (by ac_rfl)
  · calc
      _ = 2*r*s^a*s * d * (q*q^(r-2)*s^(r-1)) := by
        rw [show s^r = s*s^(r-1) from (by
          rw [← Nat.pow_succ',show (r-1).succ = r by omega])]
        ac_rfl
      _ = 2*r*s^a*s * d * (q*s)^(r-1) := by
        rw [← Nat.pow_succ',show (r-2).succ = r-1 by omega,Nat.mul_pow q]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)

theorem enlarge {V W : Nat} (small : Bound a r q V) (size : n ≤ q) (cap : V ≤ W) :
    Bound a r n W := by
  intro js ord xs nd len p d inside no
  exact Nat.le_trans (small nd len p d
    (fun x mx j mj => Nat.lt_of_lt_of_le (inside x mx j mj) size) no) cap

theorem powers {R : Nat} (ha : 2 ≤ a) (hr : 0 < r) (le : r ≤ R)
    (es : s = 2*a^2) (i : Nat) :
    Bound a r (s^i) ((2*R*s^a*s)^(r-1) * a * (s^i)^(r-1)) := by
  have large : 2 ≤ s := by
    rw [es]
    have := Nat.pow_pos (n := 2) (by omega : 0 < a)
    omega
  have hp : 0 < s := by omega
  let b := 2*R*s^a*s
  have hb : 0 < b :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hp)) hp
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [Nat.succ_sub_one,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
      intro js ord xs nd len p d inside no
      exact one (Nat.pow_pos hp) nd len p d inside no
    | succ r =>
      let d := b^r * a
      have low (j : Nat) : Bound a (r+1) (s^j) (d * (s^j)^r) :=
        ih (by omega) (by omega) j
      change Bound a (r+2) (s^i) (b^(r+1)*a*(s^i)^(r+1))
      rw [show b^(r+1) = b*b^r from Nat.pow_succ',Nat.mul_assoc b]
      change Bound a (r+2) (s^i) (b*d*(s^i)^(r+1))
      induction i with
      | zero =>
        rw [Nat.pow_zero,Nat.one_pow,Nat.mul_one]
        intro js ord xs _ _ _ d' inside _
        have pos : 0 < b*d := Nat.mul_pos hb (Nat.mul_pos (Nat.pow_pos hb) (by omega))
        apply Nat.le_trans _ pos
        change xs.length ≤ 1
        rw [← Nat.one_pow js.length]
        apply pack d' (fun _ => [0]) (by simp)
        exact fun x mx j mj => List.mem_singleton.mpr (Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ (inside x mx j mj)))
      | succ i aux =>
        rw [show s^(i+1) = s^i*s from Nat.pow_succ _ _]
        have thin : 2*(a-1)^(r+2) ≤ s^(r+1) := by
          rw [es,Nat.mul_pow,← Nat.pow_mul]
          apply Nat.mul_le_mul
          · exact Nat.le_self_pow (by omega) _
          · exact Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le a 1) _)
              (Nat.pow_le_pow_right (by omega) (by omega))
        have scale : 2*(r+2)*s^a*s ≤ b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
        apply enlarge (recurrence (by omega) hp aux (low i)) (Nat.le_refl _)
        exact envelope (r := r+2) (by omega) thin scale

theorem rounded (hs : 2 ≤ s) (pn : 0 < n) :
    ∃ i : Nat, n ≤ s^i ∧ s^i ≤ n*s := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n = 0
    · exact ⟨0,by simp [zero],by simpa [zero] using (show 1 ≤ s by omega)⟩
    obtain ⟨i,lo,hi⟩ := ih (by omega)
    by_cases h : n+1 ≤ s^i
    · exact ⟨i,h,Nat.le_trans hi (Nat.mul_le_mul_right _ (by omega))⟩
    · refine ⟨i+1,?_,?_⟩
      · rw [Nat.pow_succ]
        have := Nat.mul_le_mul lo hs
        omega
      · rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (by omega)

theorem ordinary (ha : 2 ≤ a) (hr : 0 < r) (pn : 0 < n) :
    Bound a r n (C r a * n^(r-1)) := by
  let s := 2*a^2
  have large : 2 ≤ s := by
    have := Nat.pow_pos (n := 2) (by omega : 0 < a)
    unfold s
    omega
  obtain ⟨i,lo,hi⟩ := rounded large pn
  apply enlarge (powers ha hr (Nat.le_refl r) (s := s) rfl i) lo
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
  rw [Nat.mul_pow n]
  unfold C s
  exact Nat.le_of_eq (by ac_rfl)

def Repeat (js : List Nat) (y : Tuple) :=
  ∃ j ∈ js, ∃ l ∈ js, j ≠ l ∧ y j = y l

theorem repeated {ys : List Tuple} (d : Distinct js ys)
    (inside : Inside js ys s) (bad : ∀ y ∈ ys, Repeat js y) :
    ys.length ≤ js.length*(js.length*s^(js.length-1)) := by
  apply count_cases (fun j y => ∃ l ∈ js, j ≠ l ∧ y j = y l) bad
  intro j mj t st ht
  apply count_cases (fun l y => j ≠ l ∧ y j = y l) ht
  intro l ml u su same
  have ds : Distinct (js.erase j) u := by
    refine List.Pairwise.imp_of_mem ?_ (sub (su.trans st) d)
    intro x y mx my ne eq
    apply ne
    intro i mi
    by_cases h : i = j
    · subst i
      rw [(same _ mx).2, (same _ my).2]
      exact eq l ((List.mem_erase_of_ne (same _ mx).1.symm).mpr ml)
    · exact eq i ((List.mem_erase_of_ne h).mpr mi)
  rw [← List.length_erase_of_mem mj]
  exact pack ds (fun _ => List.range s) (by simp) (fun x mx i mi =>
    List.mem_range.mpr (inside x ((su.trans st).subset mx) i (List.mem_of_mem_erase mi)))

/-- In a square grid the pattern may be chosen so that the coordinate
intervals lie in distinct strips. -/
theorem separated (ha : 2 ≤ a) (hr : 0 < r) (hs : 0 < s) (nd : js.Nodup)
    (len : js.length = r) (p : Orders a js ord)
    (dist : Distinct js xs) (inside : Inside js xs (s^2))
    (many : (C r a+r*r)*s^(2*r-1) < xs.length) :
    ∃ (y : Tuple) (us : List Tuple), ¬Repeat js y ∧
      (∀ x ∈ us, x ∈ xs ∧ Agree js (box s x) y) ∧ Pattern a js ord us := by
  apply Classical.byContradiction
  intro no
  rw [Nat.pow_two] at inside
  apply Nat.not_le_of_lt many
  have decomp : (C r a+r*r)*s^(2*r-1) =
      r*(r*s^(r-1))*s^r + s^r*(C r a * s^(r-1)) := by
    rw [show 2*r-1 = r+(r-1) by omega,Nat.pow_add,Nat.add_mul,Nat.add_comm]
    ac_rfl
  rw [decomp]
  apply split (P := fun x => Repeat js (box s x))
  · intro t st bad
    obtain ⟨ys,inc,ds,cover⟩ := reps js t s
    have old : ys ⊆ xs.map (box s) := inc.trans (st.map _).subset
    have h : ∀ y ∈ ys, Repeat js y := by
      intro y my
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp (inc my)
      exact bad _ m
    have size := repeated ds (limits old hs inside) h
    rw [len] at size
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ size)
    apply count_cases (fun y x => Agree js (box s x) y) cover
    intro y _ u su eq
    rw [← len]
    apply fiber (sub (su.trans st) dist) hs (su.trans st).subset eq
    intro j _
    apply Nat.le_trans (List.length_filter_le ..)
    simp
  · intro t st good
    obtain ⟨ys,inc,ds,cover⟩ := reps js t s
    have old : ys ⊆ xs.map (box s) := inc.trans (st.map _).subset
    have size := pack (d := s) ds (fun _ => List.range s) (by simp)
      (fun x mx j mj => List.mem_range.mpr (limits old hs inside x mx j mj))
    rw [len] at size
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ size)
    apply count_cases (fun y x => Agree js (box s x) y) cover
    intro y my u su eq
    have clean : ¬ Repeat js y := by
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp (inc my)
      exact good _ m
    let rem := fun x : Tuple => fun j => x j % s
    have dis : Distinct js (u.map rem) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (sub (su.trans st) dist)
      intro x z hx hz ne e
      exact ne fun j mj => unbox ((eq x hx j mj).trans (eq z hz j mj).symm) (e j mj)
    rw [← List.length_map (f := rem)]
    apply ordinary ha hr hs nd len p dis
    · intro z mz j _
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp mz
      exact Nat.mod_lt _ hs
    intro pat
    apply no
    refine ⟨y,u,clean,fun x mx => ⟨(su.trans st).subset mx,eq _ mx⟩,?_⟩
    obtain ⟨v,mv,sort⟩ := pat
    have pick (i : Nat) : ∃ x, i < a → x ∈ u ∧ rem x = v i := by
      by_cases h : i < a
      · obtain ⟨x,m,e⟩ := List.mem_map.mp (mv _ h)
        exact ⟨x,fun _ => ⟨m,e⟩⟩
      · exact ⟨y,fun bad => (h bad).elim⟩
    let f i := Classical.choose (pick i)
    have h (i) (hi : i < a) : f i ∈ u ∧ rem (f i) = v i := Classical.choose_spec (pick i) hi
    refine ⟨f,fun i hi => (h i hi).1,?_⟩
    intro j mj
    have value (i) (mi : i ∈ ord j) : f i j = s*y j + v i j := by
      obtain ⟨m,e⟩ := h i (List.mem_range.mp ((p _ mj).mem_iff.mp mi))
      have quo : f i j / s = y j := eq _ m j mj
      have off : f i j % s = v i j := congrFun e j
      rw [← Nat.div_add_mod (f i j) s,quo,off]
    refine List.Pairwise.imp_of_mem ?_ (sort j mj)
    intro i k mi mk lt
    rw [value i mi,value k mk]
    exact Nat.add_lt_add_left lt _

end BurntLimit.Rate.Ordered
