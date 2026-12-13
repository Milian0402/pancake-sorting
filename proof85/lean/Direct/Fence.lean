import Direct.Volume

/-!
A name is a base-four path from a chosen label. The two directions
around the label cycle and the two directions around the current pile
are permutations. Each forbidden label therefore excludes at most one
choice of origin per name, even if a path occurs at many decisions.
-/
namespace Pancakes.Direct.Boost
open List

variable {p q l r marks : Row} {n x y a b i j : Nat}

def inc (n x : Nat) := if x+1 = n then 0 else x+1
def dec (n x : Nat) := if x = 0 then n-1 else x-1

theorem inc_step (n x : Nat) : Step n x (inc n x) := by
  unfold inc Step
  split <;> omega
theorem dec_step (h : x < n) : Step n (dec n x) x := by
  unfold dec Step
  split <;> omega

theorem inc_unique (xy : Step n x y) (hy : y < n) : inc n x = y := by
  unfold inc Step at *
  split <;> omega

theorem dec_unique (xy : Step n x y) : dec n y = x := by
  unfold dec Step at *
  split <;> omega

theorem inc_lt (h : x < n) : inc n x < n := by unfold inc;split <;> omega
theorem dec_lt (h : x < n) : dec n x < n := by unfold dec;split <;> omega

def along (p : Row) (x : Nat) : Nat :=
  p[p.idxOf x + 1]?.getD (p.headD 0)

theorem along_edge (h : (l++x::y::r).Nodup) : along (l++x::y::r) x = y := by
  have ne : x ∉ l := fun hx => (nodup_append.mp h).2.2 _ hx x (by simp) rfl
  simp [along,idxOf_append,ne]

theorem back_edge (h : (l++x::y::r).Nodup) :
    along (l++x::y::r).reverse y = x := by
  have z : (l++x::y::r).reverse.Nodup := (reverse_perm _).nodup_iff.mpr h
  simp only [reverse_append,reverse_cons,append_assoc,cons_append,nil_append] at z ⊢
  exact along_edge z

theorem along_last (h : (p++[x]).Nodup) : along (p++[x]) x = (p++[x]).headD 0 := by
  have ne : x ∉ p := fun hx => (nodup_append.mp h).2.2 _ hx x (by simp) rfl
  simp [along,idxOf_append,ne]

theorem along_both (h : p.Nodup) (m : x ∈ p) :
    along p x ∈ p ∧ along p.reverse (along p x) = x := by
  obtain ⟨l,r,rfl,_⟩ := eq_append_cons_of_mem m
  cases r with
  | cons y r => exact ⟨by rw [along_edge h];simp,by rw [along_edge h];exact back_edge h⟩
  | nil =>
    rw [along_last h]
    cases l with
    | nil => simp [along]
    | cons y l =>
      have u : ((x::l.reverse)++[y]).Nodup := by
        have v : ((y::l)++[x]).reverse.Nodup := (reverse_perm _).nodup_iff.mpr h
        simpa using v
      exact ⟨by simp, by simpa using along_last u⟩

def step (p : Row) (n i x : Nat) : Nat :=
  if i=0 then inc n x else if i=1 then dec n x
  else if i=2 then along p x else along p.reverse x

def undo (p : Row) (n i x : Nat) : Nat :=
  if i=0 then dec n x else if i=1 then inc n x
  else if i=2 then along p.reverse x else along p x

theorem step_both (pm : p.Perm (range n)) (hx : x < n) (i : Nat) :
    step p n i x < n ∧ undo p n i (step p n i x) = x := by
  have nd := pm.nodup_iff.mpr nodup_range
  have m := pm.symm.subset (mem_range.mpr hx)
  have f := along_both nd m
  have g := along_both (p:=p.reverse) (x:=x) ((reverse_perm _).nodup_iff.mpr nd) (by simpa using m)
  simp only [mem_reverse,reverse_reverse] at g
  unfold step undo
  by_cases e : i=0
  · simp only [if_pos e]
    exact ⟨inc_lt hx,dec_unique (inc_step n x)⟩
  by_cases u : i=1
  · simp only [if_neg e, if_pos u]
    exact ⟨dec_lt hx,inc_unique (dec_step hx) hx⟩
  simp only [if_neg e,if_neg u]
  split
  · exact ⟨mem_range.mp (pm.subset f.1),f.2⟩
  · exact ⟨mem_range.mp (pm.subset g.1),g.2⟩

def point (p : Row) (n root : Nat) (i : Nat) : Nat :=
  if i < 4 then root else step p n (i%4) (point p n root (i/4))
termination_by i
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def back (p : Row) (n : Nat) (i x : Nat) : Nat :=
  if i < 4 then x else back p n (i/4) (undo p n (i%4) x)
termination_by i
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem point_both (pm : p.Perm (range n)) (hx : x < n) (i : Nat) :
    point p n x i < n ∧ back p n i (point p n x i) = x := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [point,back]
    split
    · exact ⟨hx,rfl⟩
    · have h := ih (i/4) (Nat.div_lt_self (by omega) (by decide))
      have a := step_both pm h.1 (i%4)
      exact ⟨a.1,by rw [a.2];exact h.2⟩

theorem point_child (p : Row) (n x : Nat) (hi : 0 < i) (hj : j < 4) :
    point p n x (4*i+j) = step p n j (point p n x i) := by
  rw [point,if_neg (by omega),show (4*i+j)%4 = j by omega,
    show (4*i+j)/4 = i by omega]


/-- Only names at checked table positions need to be kept clear. -/
structure Net where
  size : Nat
  key : Nat → Nat

def Net.names (a : Net) : Row := (range a.size).map a.key

theorem Net.size_eq (a : Net) : a.names.length = a.size := by simp [Net.names]

def Net.permit (a : Net) (j i : Nat) : Bool := decide (j < a.size ∧ a.key j = i)

theorem Net.named {a : Net} (h : a.permit j i) : i ∈ a.names := by
  obtain ⟨le,eq⟩ := of_decide_eq_true h
  exact mem_map.mpr ⟨j,mem_range.mpr le,eq⟩

theorem subset_len (h : p.Nodup) (hq : p ⊆ q) : p.length ≤ q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ne,nd⟩ := nodup_cons.mp h
    have m : a ∈ q := hq (by simp)
    have sub : t ⊆ q.erase a := by
      intro b hb
      exact (mem_erase_of_ne (by intro eq;subst b;contradiction)).mpr
        (hq (mem_cons_of_mem _ hb))
    have l := ih nd sub
    rw [length_erase_of_mem m] at l
    have pos := length_pos_of_mem m
    simp only [length_cons]
    omega

/-- Successive labels in an existing bar are adjacent in both cycles. -/
def Bond (p : Row) (n x y : Nat) :=
  x = y ∨ Near n x y ∧ along p x = y ∧ along p.reverse y = x

theorem Bond.either (h : Bond p n x y) (hx : x < n) (hy : y < n) (d : Nat) :
    x = y ∨ step p n d x = y ∨ step p n d y = x := by
  rcases h with h | ⟨adj,a,b⟩
  · exact .inl h
  right
  unfold step
  by_cases eq : d=0
  · simp only [eq,if_true]
    exact adj.imp (fun g => inc_unique g hy) (fun g => inc_unique g hx)
  by_cases rev : d=1
  · simp only [if_neg eq,if_pos rev]
    exact adj.symm.imp dec_unique dec_unique
  simp only [if_neg eq,if_neg rev]
  split
  · exact .inl a
  · exact .inr b

variable {u v l r : Row} {d : Nat}

/-- A directed step from outside the bar has at most one possible
destination inside it. The statement includes either direction on
either of the two cycles even if the bar crosses label zero. -/
theorem entry_unique (pm : p.Perm (range n)) (sh : p=l++(u++r)) (ar : Arc n a b u)
    (cx : x ∈ u) (cy : y ∈ u) (ix : undo p n d x ∉ u) (iy : undo p n d y ∉ u) : x=y := by
  induction ar generalizing l x y with
  | one => simp_all
  | @cons a b c t link tail ih =>
    obtain ⟨q,rfl⟩ := tail.front
    have nd : (l++a::b::(q++r)).Nodup := by
      simpa only [sh,cons_append] using (pm.nodup_iff.mpr nodup_range)
    have ne := (nodup_cons.mp (nodup_append.mp nd).2.1).1
    have out : a ∉ b::q := fun m => ne (by simpa using mem_append_left r m)
    have pair : Bond p n a b := by
      rw [sh]
      simp only [cons_append]
      exact .inr ⟨link,along_edge nd,back_edge nd⟩
    have lt : a < n := mem_range.mp (pm.subset (by simp [sh]))
    have st : b < n := mem_range.mp (pm.subset (by simp [sh]))
    have left (z) (m : z ∈ b::q) (hz : undo p n d z ∉ a::b::q)
        (ha : undo p n d a ∉ a::b::q) : False := by
      rcases pair.either lt st d with eq|hit|hit
      · exact out (by simp [eq])
      · have rev : undo p n d b = a := by rw [← hit];exact (step_both pm lt d).2
        have ez := ih (l:=l++[a]) (x:=z) (y:=b) (by simpa using sh) m (by simp)
          (fun h => hz (mem_cons_of_mem _ h)) (by rw [rev];exact out)
        exact hz (by rw [ez,rev];simp)
      · have rev : undo p n d a = b := by rw [← hit];exact (step_both pm st d).2
        exact ha (by rw [rev];simp)
    rcases mem_cons.mp cx with rfl|m <;> rcases mem_cons.mp cy with rfl|s
    · rfl
    · exact False.elim (left _ s iy ix)
    · exact False.elim (left _ m ix iy)
    · exact ih (l:=l++[_]) (by simpa using sh) m s (fun h => ix (mem_cons_of_mem _ h)) (fun h => iy (mem_cons_of_mem _ h))

def entries (p : Row) (n d : Nat) (u : Row) :=
  u.filter fun x => !(u.contains (undo p n d x))

theorem entries_small (pm : p.Perm (range n)) (sh : p=l++(u++r)) (ar : Arc n a b u)
    (d : Nat) : (entries p n d u).length ≤ 1 := by
  have nd := pm.nodup_iff.mpr nodup_range
  rw [sh] at nd
  have good : (entries p n d u).Nodup :=
    (nodup_append.mp (nodup_append.mp nd).2.1).1.filter _
  cases e : entries p n d u with
  | nil => simp
  | cons x v =>
    cases v with
    | nil => simp
    | cons y ys =>
      have mx : x ∈ entries p n d u := by simp [e]
      have my : y ∈ entries p n d u := by simp [e]
      simp [entries] at mx my
      have eq := entry_unique pm sh ar mx.1 my.1 mx.2 my.2
      rw [e,eq] at good
      simp at good

def Clean (a : Net) (p : Row) (n root : Nat) (marks : Row) :=
  root ∉ marks ∧ ∀ i ∈ a.names, 4 ≤ i → point p n root (i/4) ∉ marks →
    point p n root i ∉ marks

def excluded (a : Net) (p : Row) (n : Nat) (u : Row) :=
  u ++ (a.names.erase 1).flatMap fun i =>
    (entries p n (i%4) u).map (back p n i)

theorem excluded_le (pm : p.Perm (range n)) (sh : p=l++(u++r)) (ar : Arc n a b u)
    (c : Net) (one : 1 ∈ c.names) :
    (excluded c p n u).length ≤ u.length + (c.size-1) := by
  have aux (is : Row) :
      (is.flatMap fun i => (entries p n (i%4) u).map (back p n i)).length ≤ is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have le := entries_small pm sh ar (i%4)
      simp only [flatMap_cons,length_append,length_map,length_cons]
      omega
  have ht := aux (c.names.erase 1)
  rw [length_erase_of_mem one, Net.size_eq] at ht
  rw [excluded,length_append]
  exact Nat.add_le_add_left ht _

theorem excluded_ok (pm : p.Perm (range n)) (c : Net) (u : Row) (lt : x < n)
    (clear : x ∉ excluded c p n u) : Clean c p n x u := by
  refine ⟨fun h => clear (mem_append_left _ h),?_⟩
  intro i hi big prior hit
  apply clear
  apply mem_append_right
  have idx : i ∈ c.names.erase 1 := (mem_erase_of_ne (by omega)).mpr hi
  refine mem_flatMap.mpr ⟨i,idx,mem_map.mpr ⟨_,?_,(point_both pm lt i).2⟩⟩
  simp only [entries,mem_filter]
  refine ⟨hit,?_⟩
  rw [point,if_neg (by omega),(step_both pm (point_both pm lt (i/4)).1 _).2]
  simpa using prior

theorem Clean.cat {c : Net} (left : Clean c p n x u) (right : Clean c p n x v) :
    Clean c p n x (u++v) := by
  refine ⟨by simp [left.1,right.1],?_⟩
  intro i m hi g
  simp at g
  simp [left.2 i m hi g.1,right.2 i m hi g.2]

structure Origin (a : Net) (p : Row) (n : Nat) (marks : Row) where
  x : Nat
  lt : x < n
  good : Clean a p n x marks

def chooseOrigin (a : Net) (bad : Row)
    (sound : ∀ x, x < n → x ∉ bad → Clean a p n x marks)
    (small : bad.length < n) : Origin a p n marks := by
  match eq : (range n).find? (fun x => !(bad.contains x)) with
  | none =>
    have inc : range n ⊆ bad := by
      intro x m
      have z := find?_eq_none.mp eq x m
      simpa using z
    have len := subset_len nodup_range inc
    rw [length_range] at len
    omega
  | some x =>
    have lt := mem_range.mp (mem_of_find?_eq_some eq)
    exact ⟨x,lt,sound x lt (by simpa using find?_some eq)⟩

end Pancakes.Direct.Boost
