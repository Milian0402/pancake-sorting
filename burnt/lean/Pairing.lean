import Discrepancy

/-!
Greedy pairing for the two clocks. Each natural number identifies one
physical end, with its input and target roles given by two signs.
Obstructions may change after every join, including across cells.
-/

namespace BurntLimit.Pairing

abbrev Roles := Nat → Bool × Bool
abbrev History := List (Nat × Nat)
abbrev Avoid := History → Nat → List Nat

def opposite (p : Bool × Bool) : Bool × Bool := (!p.1, !p.2)

def sign (b : Bool) : Int := if b then 1 else -1

def gap (r : Roles) (xs : List Nat) : Nat :=
  (total xs (fun x => sign (r x).1)).natAbs + (total xs (fun x => sign (r x).2)).natAbs

def loss (r : Roles) (cells : List (List Nat)) : Nat := (cells.map (gap r)).sum

def ends : History → List Nat
  | [] => []
  | (x,y) :: h => x :: y :: ends h

/-- History is newest first. The distance test is against precisely
the earlier joins, before the next join is inserted. -/
inductive Built (r : Roles) (avoid : Avoid) (cells : List (List Nat)) : History → Prop
  | nil : Built r avoid cells []
  | step {x y : Nat} {xs : List Nat} {h : History} :
      Built r avoid cells h → xs ∈ cells → x ∈ xs → y ∈ xs →
      r y = opposite (r x) → y ∉ avoid h x → Built r avoid cells ((x,y)::h)

/-- The obstacle bound is needed only for legal histories without
repeated ends and for a currently unused end. -/
def Bounded (r : Roles) (avoid : Avoid) (cells : List (List Nat)) (K : Nat) : Prop :=
  ∀ h, Built r avoid cells h → (ends h).Nodup →
    ∀ x ∈ cells.flatten, x ∉ ends h → (avoid h x).length ≤ K

def select (r : Roles) (avoid : Avoid) (h : History) (xs : List Nat) :=
  (trialPairs xs).find? fun p => decide (r p.2 = opposite (r p.1) ∧ p.2 ∉ avoid h p.1)

private theorem pair_mem (xs : List Nat) (x y : Nat) :
    (x,y) ∈ trialPairs xs ↔ x ∈ xs ∧ y ∈ xs := by
  simp [trialPairs]

private theorem subset_size {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := sub (by simp : x ∈ x::xs)
    have le := ih (ys := ys.erase x) tail (by
      intro y hy
      exact (List.mem_erase_of_ne (by intro eq; subst y; contradiction)).mpr
        (sub (List.mem_cons_of_mem _ hy)))
    have eq := (List.perm_cons_erase mem).length_eq
    simp only [List.length_cons] at eq ⊢
    omega

private def group (r : Roles) (xs : List Nat) (p : Bool × Bool) :=
  xs.filter (fun x => decide (r x = p))

variable {r : Roles} {avoid : Avoid} {h : History} {xs : List Nat}
  {cells : List (List Nat)} {K : Nat}

private theorem exhausted (done : select r avoid h xs = none) (nd : xs.Nodup)
    (bound : ∀ x ∈ xs, (avoid h x).length ≤ K) (p : Bool × Bool) :
    (group r xs p).length = 0 ∨ (group r xs (opposite p)).length ≤ K := by
  by_cases zero : (group r xs p).length = 0
  · exact Or.inl zero
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨mem,role⟩ := List.mem_filter.mp hx
  right
  refine Nat.le_trans (subset_size (List.filter_sublist.nodup nd) ?_) (bound x mem)
  intro y hy
  obtain ⟨ym,yr⟩ := List.mem_filter.mp hy
  have reject := List.find?_eq_none.mp done (x,y) ((pair_mem _ _ _).mpr ⟨mem,ym⟩)
  simp [of_decide_eq_true role, of_decide_eq_true yr] at reject
  exact reject

private theorem counts (r : Roles) (xs : List Nat) :
    let a := (group r xs (true,true)).length
    let b := (group r xs (true,false)).length
    let c := (group r xs (false,true)).length
    let d := (group r xs (false,false)).length
    xs.length = a + b + c + d ∧
    total xs (fun x => sign (r x).1) = (a : Int) + b - c - d ∧
    total xs (fun x => sign (r x).2) = (a : Int) - b + c - d := by
  induction xs with
  | nil => simp [total, group]
  | cons x xs ih =>
    obtain ⟨p,q,e⟩ : ∃ p q, r x = (p,q) := ⟨_,_,rfl⟩
    cases p <;> cases q <;> simp [e, total_cons, sign, group] at ih ⊢ <;> omega

private theorem leftover (done : select r avoid h xs = none) (nd : xs.Nodup)
    (bound : ∀ x ∈ xs, (avoid h x).length ≤ K) : xs.length ≤ gap r xs + 4*K := by
  have pos := exhausted done nd bound (true,true)
  have neg := exhausted done nd bound (true,false)
  have eq := counts r xs
  simp only [opposite, Bool.not_true, Bool.not_false] at pos neg
  unfold gap
  omega

private theorem total_invariant {ys : List Nat} (perm : xs.Perm ys) (f : Nat → Int) :
    total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [total_cons, total_cons, ih]
  | swap _ _ _ => simp only [total_cons]; omega
  | trans _ _ left right => exact left.trans right

private theorem gap_invariant {ys : List Nat} {x y : Nat} (perm : xs.Perm (x::y::ys))
    (opp : r y = opposite (r x)) : gap r xs = gap r ys := by
  unfold gap
  rw [total_invariant perm, total_invariant perm]
  have neg (b : Bool) : sign (!b) = -sign b := by cases b <;> decide
  simp only [total_cons, opp, opposite, neg]
  omega

/-- Repeatedly accept the first available opposite pair. A cell of
size m needs at most m iterations. -/
def pairCell (r : Roles) (avoid : Avoid) : Nat → History → List Nat → History × List Nat
  | 0, h, xs => (h,xs)
  | fuel+1, h, xs => match select r avoid h xs with
    | none => (h,xs)
    | some (x,y) => pairCell r avoid fuel ((x,y)::h) ((xs.erase x).erase y)

private theorem pairCell_spec (bound : Bounded r avoid cells K) (fuel : Nat)
    (size : xs.length ≤ fuel) (valid : Built r avoid cells h)
    (nd : (xs ++ ends h).Nodup) {cell : List Nat} (here : cell ∈ cells)
    (sub : xs ⊆ cell) :
    let out := pairCell r avoid fuel h xs
    Built r avoid cells out.1 ∧
    (xs ++ ends h).Perm (out.2 ++ ends out.1) ∧ out.2.length ≤ gap r xs + 4*K := by
  induction fuel generalizing h xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨valid, .refl _, Nat.zero_le _⟩
  | succ fuel ih =>
    rw [pairCell]
    cases choice : select r avoid h xs with
    | none =>
      obtain ⟨fresh,used,apart⟩ := List.nodup_append.mp nd
      refine ⟨valid,.refl _,leftover choice fresh ?_⟩
      intro x hx
      exact bound h valid used x (List.mem_flatten.mpr ⟨cell, here, sub hx⟩)
        (fun m => apart x hx x m rfl)
    | some p =>
      obtain ⟨x,y⟩ := p
      obtain ⟨xm,ym⟩ := (pair_mem xs x y).mp (List.mem_of_find?_eq_some choice)
      have chosen := List.find?_some choice
      have good : r y = opposite (r x) ∧ y ∉ avoid h x := of_decide_eq_true chosen
      have ne : y ≠ x := by
        intro eq
        subst y
        have bad := congrArg Prod.fst good.1
        cases e : (r x).1 <;> simp [opposite, e] at bad
      let rest := (xs.erase x).erase y
      have sep : xs.Perm (x::y::rest) :=
        (List.perm_cons_erase xm).trans
          (.cons _ (List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr ym)))
      have le : rest.length ≤ fuel := by
        have := sep.length_eq
        simp only [List.length_cons] at this
        omega
      have move : (xs ++ ends h).Perm (rest ++ ends ((x,y)::h)) := by
        apply (sep.append_right _).trans
        rw [List.cons_append, List.cons_append, ends]
        exact List.perm_cons_append_cons _ (List.perm_cons_append_cons _ (.refl _))
      have legal := Built.step valid here (sub xm) (sub ym) good.1 good.2
      have rem : rest ⊆ cell :=
        List.Subset.trans List.erase_subset (List.Subset.trans List.erase_subset sub)
      obtain ⟨built,perm,left⟩ := ih le legal (move.nodup nd) rem
      rw [gap_invariant sep good.1]
      exact ⟨built,move.trans perm,left⟩

/-- Process the cells from right to left, sharing a single history. -/
def greedy (r : Roles) (avoid : Avoid) : List (List Nat) → History × List Nat
  | [] => ([],[])
  | c :: cs =>
    let tail := greedy r avoid cs
    let here := pairCell r avoid c.length tail.1 c
    (here.1, tail.2 ++ here.2)

private theorem greedy_spec (bound : Bounded r avoid cells K) (cs : List (List Nat))
    (subset : cs ⊆ cells) (nd : cs.flatten.Nodup) :
    let out := greedy r avoid cs
    Built r avoid cells out.1 ∧ cs.flatten.Perm (out.2 ++ ends out.1) ∧
    out.2.length ≤ loss r cs + 4*K*cs.length := by
  induction cs with
  | nil => exact ⟨.nil, .refl _, Nat.zero_le _⟩
  | cons c cs ih =>
    have nd' := (List.nodup_append.mp (List.flatten_cons ▸ nd : (c ++ cs.flatten).Nodup)).2.1
    obtain ⟨old,tailPerm,tailSize⟩ := ih (fun _ m => subset (List.mem_cons_of_mem _ m)) nd'
    let tail := greedy r avoid cs
    have move : (c::cs).flatten.Perm (tail.2 ++ (c ++ ends tail.1)) := by
      rw [List.flatten_cons]
      apply (tailPerm.append_left c).trans
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    have fresh := (List.nodup_append.mp (move.nodup nd)).2.1
    obtain ⟨valid,perm,le⟩ := pairCell_spec bound c.length (Nat.le_refl _) old fresh
      (subset (by simp : c ∈ c :: cs)) (List.Subset.refl _)
    rw [greedy]
    refine ⟨valid, ?_, ?_⟩
    · simpa only [List.append_assoc] using move.trans (perm.append_left tail.2)
    · simp only [List.length_append, loss, List.map_cons, List.sum_cons,
        List.length_cons, Nat.mul_succ] at tailSize ⊢
      omega

theorem ends_length (h : History) : (ends h).length = 2 * h.length := by
  induction h with
  | nil => rfl
  | cons p h ih => simp [ends, ih, Nat.mul_succ]

/-- Every input end is used exactly once or returned as a leftover.
The number of unpaired ends is bounded by the coordinate discrepancy
plus at most four times the obstruction budget per cell. -/
theorem greedy_bound (bound : Bounded r avoid cells K) (nd : cells.flatten.Nodup) :
    let out := greedy r avoid cells
    Built r avoid cells out.1 ∧ cells.flatten.Perm (out.2 ++ ends out.1) ∧
    (ends out.1).Nodup ∧ cells.flatten.length ≤
      2*out.1.length + loss r cells + 4*K*cells.length := by
  obtain ⟨valid,perm,le⟩ := greedy_spec bound cells (List.Subset.refl _) nd
  have n := perm.length_eq
  rw [List.length_append, ends_length] at n
  exact ⟨valid,perm,(List.nodup_append.mp (perm.nodup nd)).2.1, by omega⟩

/-! ### Excluding short paths on both sides -/

/-- The contracted item carrying an end may differ on the two sides.
A vertex can carry at most two ends. -/
structure Side where
  item : Nat → Nat
  ports : Nat → List Nat
  incident : ∀ x, x ∈ ports (item x)
  slots : ∀ v, (ports v).length ≤ 2
  adj : History → Nat → List Nat
  degree : ∀ h, (ends h).Nodup → ∀ v, (adj h v).length ≤ 4

def ball (adj : Nat → List Nat) : Nat → Nat → List Nat
  | 0, v => [v]
  | g+1, v => (v :: adj v).flatMap (ball adj g)

/-- Includes the zero-length path, so ends at the same vertex
are excluded even when the radius is zero. -/
inductive Within (adj : Nat → List Nat) : Nat → Nat → Nat → Prop
  | here (v g : Nat) : Within adj g v v
  | step {g u v w : Nat} : v ∈ adj u → Within adj g v w → Within adj (g+1) u w

private theorem in_ball {adj : Nat → List Nat} {g u v : Nat} (p : Within adj g u v) :
    v ∈ ball adj g u := by
  induction p with
  | here v g =>
    induction g with
    | zero => simp [ball]
    | succ g ih =>
      rw [ball]
      exact List.mem_flatMap.mpr ⟨v,by simp,ih⟩
  | step edge _ ih =>
    rw [ball]
    exact List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ edge,ih⟩

private theorem flat_bound (f : Nat → List Nat) (k : Nat) (size : ∀ x, (f x).length ≤ k)
    (xs : List Nat) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (size x)

private theorem ball_bound (s : Side) (nd : (ends h).Nodup) (g v : Nat) :
    (ball (s.adj h) g v).length ≤ 5^g := by
  induction g generalizing v with
  | zero => exact Nat.le_refl _
  | succ g ih =>
    rw [ball, Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (flat_bound _ _ ih _)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (s.degree h nd v)))

def near (s : Side) (g : Nat) (h : History) (x : Nat) : List Nat :=
  (ball (s.adj h) g (s.item x)).flatMap s.ports

def obstacles (a b : Side) (g : Nat) : Avoid :=
  fun h x => near a g h x ++ near b g h x

theorem obstacles_bound (a b : Side) (g : Nat) (r : Roles) (cells : List (List Nat)) :
    Bounded r (obstacles a b g) cells (4*5^g) := by
  intro h _ nd x _ _
  have one (s : Side) : (near s g h x).length ≤ 5^g * 2 :=
    Nat.le_trans (flat_bound _ _ s.slots _) (Nat.mul_le_mul_right _ (ball_bound s nd g _))
  unfold obstacles
  rw [List.length_append]
  have := one a
  have := one b
  omega

private theorem before {last first : History} {x y : Nat}
    (valid : Built r avoid cells (last ++ (x,y)::first)) : y ∉ avoid first x := by
  induction last with
  | nil => cases valid with | step _ _ _ _ _ ok => exact ok
  | cons p tail ih =>
    obtain ⟨u,v⟩ := p
    rw [List.cons_append] at valid
    cases valid with | step old _ _ _ _ _ => exact ih old

private theorem near_of_path {s : Side} {g x y : Nat}
    (p : Within (s.adj h) g (s.item x) (s.item y)) : y ∈ near s g h x :=
  List.mem_flatMap.mpr ⟨_, in_ball p, s.incident y⟩

/-- At the last-added join of a cycle, a return path of at most g
edges using only earlier edges is impossible on either side. -/
theorem last_join {a b : Side} {g x y : Nat} {last first : History}
    (valid : Built r (obstacles a b g) cells (last ++ (x,y)::first)) :
    ¬ Within (a.adj first) g (a.item x) (a.item y) ∧
    ¬ Within (b.adj first) g (b.item x) (b.item y) := by
  have far := before valid
  exact ⟨fun p => far (List.mem_append.mpr (.inl (near_of_path p))),
    fun p => far (List.mem_append.mpr (.inr (near_of_path p)))⟩

/-! ### A graph built by inserting the accepted joins -/

/-- Initial cuts and installed contacts counted with multiplicity.
Each free slot is reserved for at most one new join. -/
structure Frame where
  item : Nat → Nat
  ports : Nat → List Nat
  incident : ∀ x, x ∈ ports (item x)
  slots : ∀ v, (ports v).length ≤ 2
  base : Nat → List Nat
  budget : ∀ v, (base v).length + (ports v).length ≤ 4

private def partner (x : Nat) : History → Option Nat
  | [] => none
  | (u,v)::h => if x = u then some v else if x = v then some u else partner x h

def Frame.side (f : Frame) : Side where
  item := f.item
  ports := f.ports
  incident := f.incident
  slots := f.slots
  adj h v := f.base v ++ (f.ports v).filterMap (fun x => (partner x h).map f.item)
  degree := by
    intro h _ v
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (List.length_filterMap_le _ _) _) (f.budget v)

private theorem paired {x y : Nat} (p : (x,y) ∈ h) (nd : (ends h).Nodup) :
    partner x h = some y ∧ partner y h = some x ∧ x ∈ ends h ∧ y ∈ ends h := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    obtain ⟨u,v⟩ := e
    simp only [ends, List.nodup_cons] at nd
    rcases List.mem_cons.mp p with eq | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have ne : y ≠ x := by intro same; exact nd.1 (by simp [same])
      simp [ends, partner, ne]
    · obtain ⟨px,py,mx,my⟩ := ih later nd.2.2
      have xu : x ≠ u := fun eq => nd.1 (by rw [← eq]; exact List.mem_cons_of_mem _ mx)
      have yu : y ≠ u := fun eq => nd.1 (by rw [← eq]; exact List.mem_cons_of_mem _ my)
      have xv : x ≠ v := fun eq => nd.2.1 (eq ▸ mx)
      have yv : y ≠ v := fun eq => nd.2.1 (eq ▸ my)
      simp [ends, partner, xu, yu, xv, yv, px, py, mx, my]

/-- Every accepted join is an edge in both directions. -/
theorem join_edges (f : Frame) {x y : Nat} (p : (x,y) ∈ h) (nd : (ends h).Nodup) :
    f.item y ∈ f.side.adj h (f.item x) ∧ f.item x ∈ f.side.adj h (f.item y) := by
  obtain ⟨px,py,_⟩ := paired p nd
  exact ⟨List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨x, f.incident x, by simp [px]⟩)),
    List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨y, f.incident y, by simp [py]⟩))⟩

/-- Connect the signed cell totals at the chosen trial to delta.
Each side supplies one coordinate per cell. -/
def coordinates (r : Roles) (cells : List (List Nat)) : List Int :=
  cells.flatMap fun c => [total c (fun x => sign (r x).1), total c (fun x => sign (r x).2)]

theorem loss_eq_delta (r : Roles) (cells : List (List Nat))
    (columns : List (List (Nat → Int))) (trial : Nat)
    (matchSums : (columns.map (fun col => signal col trial)).Perm (coordinates r cells)) :
    loss r cells = delta columns trial := by
  have eq : delta columns trial =
      ((columns.map (fun col => signal col trial)).map Int.natAbs).sum := by
    simp [delta, Function.comp_def]
  rw [eq, (matchSums.map Int.natAbs).sum_nat]
  clear eq matchSums
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    simp only [coordinates, loss, gap, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_nil, List.sum_cons] at ih ⊢
    omega

/-- The accounting also allows discrepancy measured before omissions.
Any extra change to the coordinate totals is charged to the error. -/
theorem join_count_with_error (a b : Side) (g H left right : Nat)
    (nd : cells.flatten.Nodup)
    (missing : 2*H ≤ cells.flatten.length + 2*left + 2*right)
    (columns : List (List (Nat → Int))) (trial error : Nat)
    (discrepancy : loss r cells ≤ delta columns trial + error) :
    let joins := (greedy r (obstacles a b g) cells).1
    Built r (obstacles a b g) cells joins ∧ (ends joins).Nodup ∧
    2*H ≤ 2*joins.length + 2*left + 2*right + delta columns trial + error + 16*5^g*cells.length := by
  obtain ⟨valid,_,fresh,le⟩ := greedy_bound (obstacles_bound a b g r cells) nd
  rw [← Nat.mul_assoc 4 4, show (4:Nat)*4 = 16 by decide] at le
  exact ⟨valid, fresh, by omega⟩

/-- End accounting from the joining proposition. The constant is
explicit and independent of the number of contracted items. -/
theorem join_count (a b : Side) (g H left right : Nat)
    (nd : cells.flatten.Nodup)
    (missing : 2*H ≤ cells.flatten.length + 2*left + 2*right)
    (columns : List (List (Nat → Int))) (trial : Nat)
    (matchSums : (columns.map (fun col => signal col trial)).Perm (coordinates r cells)) :
    let joins := (greedy r (obstacles a b g) cells).1
    Built r (obstacles a b g) cells joins ∧ (ends joins).Nodup ∧
    2*H ≤ 2*joins.length + 2*left + 2*right + delta columns trial + 16*5^g*cells.length := by
  exact join_count_with_error a b g H left right nd missing columns trial 0
    (Nat.le_of_eq (loss_eq_delta r cells columns trial matchSums))

end BurntLimit.Pairing
