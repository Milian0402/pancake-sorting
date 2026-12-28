import mean.MeanNamed
import mean.MeanMarginal
import mean.MeanSafe

/-!
# Reading a window in names

Cuts are numbered from one. An insertion at item index i has rank
i+1. The entries to its left are reversed, while all subsequent ranks
increase by one. For a setup only the reversal is needed.
-/

namespace BurntMean.Named

open Names Families Coins Gaps

variable {z : State} {i j k t a l s x : Nat} {u : Order} {ms : List Mark}

theorem choice_index (p : List Int) (b : Int) (r : List Int) :
    (choices (p ++ b :: r))[p.length]? = some (splitStep p b r) := by
  unfold choices
  change _ = some (splitStep ([] ++ p) b r)
  generalize ([] : List Int) = q
  induction p generalizing q with
  | nil => rw [List.append_nil q]; rfl
  | cons y p ih =>
    rw [show q ++ y::p = (q ++ [y]) ++ p by simp]
    exact ih (q ++ [y])

theorem child_index (p : List Int) (b : Int) (r : List Int) :
    (children (p ++ b :: r))[p.length]? = some (BurntLimit.flip (p ++ [b]) ++ r) := by
  let bs := [b]
  unfold children
  change _ = some (BurntLimit.flip (([] ++ p) ++ bs) ++ r)
  generalize ([] : List Int) = q
  induction p generalizing q with
  | nil => rw [List.append_nil q]; rfl
  | cons y p ih =>
    rw [show q ++ y::p = (q ++ [y]) ++ p by simp]
    exact ih (q ++ [y])


private theorem at_entry {w : List Int} (hi : i < w.length) :
    ∃ p b r, w = p ++ b :: r ∧ p.length = i := by
  refine ⟨w.take i,w[i],w.drop (i+1),?_,?_⟩
  · rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
  · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]

theorem indexed_birth (h : Valid t z) (hi : i < t) :
    ∃ p b r, z.word = p ++ b :: r ∧ p.length = i ∧
      (birth t i z).word = splitStep p b r := by
  obtain ⟨p,b,r,e,len⟩ := at_entry (w := z.word) (i := i) (by rwa [h.len])
  exact ⟨p,b,r,e,len,by simp only [birth,e,←len,choice_index,Option.getD_some]⟩

theorem Valid.order_length (h : Valid t z) : z.order.length = t-1 :=
  (mem_draws.mp h.names).1

theorem indexed_setup (h : Valid t z) (hx : x ∈ z.order) (a s l : Nat) :
    ∃ p r, z.word = p ++ r ∧ p ≠ [] ∧ r ≠ [] ∧ p.length = z.order.idxOf x+1 ∧
      (prepare a s l x z).word = BurntLimit.flip p ++ r := by
  have bound := List.idxOf_lt_length_iff.mpr hx
  rw [h.order_length] at bound
  obtain ⟨p,b,r,e,len⟩ := at_entry (w := z.word) (i := z.order.idxOf x) (by rw [h.len]; omega)
  have size := h.len
  rw [e,List.length_append,List.length_cons] at size
  exact ⟨p ++ [b],r,by simp [e],by simp,List.length_pos_iff.mp (by omega),
    by simp [len],by simp only [prepare,e,←len,child_index,Option.getD_some]⟩

def nameAt (u : Order) (j : Nat) := (u[j-1]?).getD 0

def labels (u : Order) (ms : List Mark) := (ms.map Prod.fst).map (nameAt u)

theorem labels_cons (u : Order) (m : Mark) (ms : List Mark) :
    labels u (m :: ms) = nameAt u m.1 :: labels u ms := rfl

theorem labels_append (u : Order) (ms ns : List Mark) :
    labels u (ms ++ ns) = labels u ms ++ labels u ns := by simp [labels]

theorem labels_reverse (u : Order) (ms : List Mark) :
    labels u (backwards ms) = (labels u ms).reverse := by rw [labels,backwards_ranks,List.map_reverse]; rfl

theorem index_label (nd : u.Nodup) (lo : 1 ≤ j) (hi : j ≤ u.length) :
    u.idxOf (nameAt u j) + 1 = j := by
  have lt : j-1 < u.length := by omega
  rw [nameAt,List.getElem?_eq_getElem lt,Option.getD_some,index_of_entry nd lt]
  omega

theorem label_index (nd : u.Nodup) (hx : x ∈ u) : nameAt u (u.idxOf x + 1) = x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [index_of_entry nd hi,nameAt,Nat.add_sub_cancel,List.getElem?_eq_getElem hi,Option.getD_some]

theorem positions_labels (h : Valid t z) (win : Window z.word k ms) :
    positions z.order (labels z.order ms) = ms.map Prod.fst := by
  rw [positions,labels,List.map_map,List.map_map]
  apply List.map_congr_left
  intro m hm
  obtain ⟨lo,hi⟩ := win.bounds m hm
  rw [h.len] at hi
  exact index_label (mem_draws.mp h.names).2.1 lo (by rw [h.order_length];omega)

theorem labels_draws (h : Valid t z) (win : Window z.word k ms) :
    labels z.order ms ∈ draws (t-1) k := by
  refine mem_draws.mpr ⟨by simp [labels,win.length],?_,?_⟩
  · have nd := win.fresh
    rw [← positions_labels h win, positions,List.Nodup,List.pairwise_map] at nd
    exact nd.imp (fun diff e => diff (by rw [e]))
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hj
    obtain ⟨lo,hi⟩ := win.bounds m hm
    rw [h.len] at hi
    have lt : m.1-1 < z.order.length := by rw [h.order_length]; omega
    rw [nameAt,List.getElem?_eq_getElem lt,Option.getD_some]
    exact (mem_draws.mp h.names).2.2 _ (List.getElem_mem lt)


private theorem read_reversed (bound : i ≤ u.length) (r : Order) (lo : 1 ≤ j) (lt : j < i+1) :
    nameAt ((u.take i).reverse ++ r) j = nameAt u (i+1-j) := by
  have len : (u.take i).length = i := by rw [List.length_take,Nat.min_eq_left bound]
  rw [nameAt,List.getElem?_append_left (by rw [List.length_reverse,len]; omega),
    List.getElem?_reverse (by omega),len,List.getElem?_take_of_lt (by omega),nameAt,
    show i - 1 - (j-1) = i+1-j-1 by omega]

theorem read_fresh (bound : i ≤ u.length) (t : Nat) : nameAt (push t i u) (i+1) = t := by
  have len : (u.take i).reverse.length = i := by simp [Nat.min_eq_left bound]
  rw [push,nameAt,Nat.add_sub_cancel,List.getElem?_append_right (by omega),len,Nat.sub_self]
  rfl

theorem read_birth (bound : i ≤ u.length) (t : Nat) (m : Mark)
    (lo : 1 ≤ m.1) (ne : m.1 ≠ i+1) :
    nameAt (push t i u) m.1 = nameAt u (unstep (i+1) m).1 := by
  unfold unstep
  split
  · exact read_reversed bound _ lo ‹_›
  · have len : (u.take i).reverse.length = i := by simp [Nat.min_eq_left bound]
    rw [push,nameAt,List.getElem?_append_right (by omega),len,
      show m.1-1-i = (m.1-1-i-1)+1 by omega,List.getElem?_cons_succ,List.getElem?_drop,
      show i + (m.1-1-i-1) = m.1-1-1 by omega]
    rfl

theorem birth_labels (bound : i ≤ u.length) (t : Nat) (lo : ∀ m ∈ ms, 1 ≤ m.1)
    (miss : i+1 ∉ ms.map Prod.fst) :
    labels (push t i u) ms = labels u (ms.map (unstep (i+1))) := by
  simp only [labels,List.map_map]
  exact List.map_congr_left fun m hm => read_birth bound t m (lo m hm)
    (fun e => miss (List.mem_map.mpr ⟨m,hm,e⟩))

theorem read_setup (eq : j = u.idxOf x + 1) (m : Mark) (lo : 1 ≤ m.1) :
    nameAt (pivot x u) m.1 = nameAt u (setupMark j m).1 := by
  subst j
  have bound := List.idxOf_le_length (l := u) (a := x)
  unfold setupMark
  split
  · exact read_reversed bound _ lo ‹_›
  · have len : (u.take (u.idxOf x)).reverse.length = u.idxOf x := by
      simp [Nat.min_eq_left bound]
    rw [pivot,nameAt,List.getElem?_append_right (by omega),len,List.getElem?_drop,
      show u.idxOf x + (m.1-1-u.idxOf x) = m.1-1 by omega]
    rfl

theorem setup_labels (eq : j = u.idxOf x + 1) (lo : ∀ m ∈ ms, 1 ≤ m.1) :
    labels (pivot x u) ms = labels u (ms.map (setupMark j)) := by
  simp only [labels,List.map_map]
  exact List.map_congr_left fun m hm => read_setup eq m (lo m hm)

theorem pivot_label (eq : j = u.idxOf x + 1) (nd : u.Nodup) (hx : x ∈ u) :
    nameAt (pivot x u) j = x := by
  have z := read_setup eq (j,true) (by dsimp;omega)
  change nameAt (pivot x u) j = nameAt u (setupMark j (j,true)).1 at z
  rw [z,setupMark,if_neg (Nat.lt_irrefl _),eq]
  exact label_index nd hx

end BurntMean.Named
