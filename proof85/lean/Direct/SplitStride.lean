import Direct
import Direct.Strides
import Direct.Placing

/-!
For the high half-stride, split both interleaved rows at an even index.
The subproblems fit in a prefix and leave the rest of the stack intact.
Count both physical prefix reversals and the pair exchanges required to
carry them out on a flat array.
-/
namespace Pancakes.Direct.SplitStride
open List Stride

variable {l r u v w z p q cs ds : Row} {n h i k a b : Nat}

/-- Alternate two rows, taking the even indices from the first row. -/
def weave (l r : Row) : Row :=
  (range l.length).map fun i =>
    if i%2 = 0 then l[i]?.getD 0 else r[i]?.getD 0

def braid (l r : Row) := weave l r ++ weave r l

@[simp] theorem size_weave (l r : Row) : (weave l r).length = l.length := by
  simp [weave]

@[simp] theorem size_braid (l r : Row) : (braid l r).length = l.length + r.length := by
  simp [braid]

theorem weave_at (eq : l.length = r.length) (hi : i < l.length) :
    (weave l r)[i]? = if i%2 = 0 then l[i]? else r[i]? := by
  rw [weave,getElem?_map,getElem?_range hi,Option.map_some]
  rw [getElem?_eq_getElem hi,getElem?_eq_getElem (show i < r.length by omega)]
  split <;> rfl

theorem weave_append (e : l.length = r.length) (f : u.length = v.length)
    (even : l.length%2 = 0) :
    weave (l++u) (r++v) = weave l r ++ weave u v := by
  apply ext_getElem (by simp)
  intro j hj gj
  rw [getElem_eq_iff,← getElem?_eq_getElem gj]
  simp only [size_weave,length_append] at hj
  rw [weave_at (by simp [e,f]) (by simp; omega)]
  by_cases lt : j < l.length
  · rw [getElem?_append_left lt,getElem?_append_left (show j < r.length by omega),
        getElem?_append_left (by simp [lt]),weave_at e lt]
  · have le : l.length ≤ j := by omega
    rw [getElem?_append_right le, getElem?_append_right (show r.length ≤ j by omega),
        getElem?_append_right (by simp; omega),size_weave,
        weave_at f (by omega),← e,
        show (j-l.length)%2 = j%2 by omega]

theorem weave_reverse (e : l.length = r.length) (even : l.length%2 = 0) :
    (weave l r).reverse = weave r.reverse l.reverse := by
  apply ext_getElem (by simp [e])
  intro j hj gj
  rw [getElem_eq_iff,← getElem?_eq_getElem gj]
  simp only [length_reverse,size_weave] at hj
  rw [getElem?_reverse (by simp; omega),size_weave,weave_at e (by omega),
      weave_at (by simp [e]) (by simp; omega),
      getElem?_reverse (show j < r.length by omega),
      getElem?_reverse (show j < l.length by omega), ← e]
  split <;> split <;> first | rfl | omega

theorem braid_at (hl : l.length = h) (hr : r.length = h)
    (he : h%2 = 0) (hi : i < 2*h) :
    (braid l r)[i]? = (l++r)[high h i]? := by
  unfold braid high
  by_cases lt : i < h
  · rw [getElem?_append_left (by simp [hl,lt]),weave_at (by omega) (by omega)]
    split
    · rw [getElem?_append_left (by omega)]
    · rw [getElem?_append_right (by omega),hl,Nat.add_sub_cancel]
  · rw [getElem?_append_right (by simp [hl]; omega),size_weave,hl,
        weave_at (by omega) (by omega),show (i-h)%2 = i%2 by omega]
    split
    · rw [getElem?_append_right (by omega),hl]
    · rw [getElem?_append_left (by omega)]

theorem base (t : Nat) (hl : l.length = half t) (hr : r.length = half t) :
    play (braid l r) (plusCuts t) = l++r := by
  have he : half t%2 = 0 := by unfold half; omega
  have ok := legal_plus t
  have sz : (braid l r).length = 2*half t := by simp; omega
  have hv : Legal (braid l r).length (plusCuts t) := by rw [sz]; exact ok
  have pl := (playPerm (braid l r) (plusCuts t)).length_eq
  apply ext_getElem (by rw [pl,sz,length_append];omega)
  intro j hj gj
  have lt : j < 2*half t := by omega
  have f := follow_lt (legal_rev ok) lt
  rw [getElem_eq_iff,← getElem?_eq_getElem gj,play_at hv,braid_at hl hr he f,
      ← plus_at t _ f]
  simpa using congrArg (fun t => (l++r)[t]?) (there_back (plusCuts t).reverse j)

private theorem cut (x tail : Row) (hk : k = x.length) :
    flip (x ++ tail) k = x.reverse ++ tail := by
  subst k
  simp [flip]

private theorem cut2 (x y tail : Row) (hk : k = x.length+y.length) :
    flip (x ++ (y ++ tail)) k = y.reverse ++ (x.reverse ++ tail) := by
  simpa only [append_assoc,reverse_append] using
    (cut (k:=k) (x++y) tail (by simp [hk]))

private theorem cut3 (x y z tail : Row) (hk : k = x.length+y.length+z.length) :
    flip (x ++ (y ++ (z ++ tail))) k =
      z.reverse ++ (y.reverse ++ (x.reverse ++ tail)) := by
  simpa only [append_assoc,reverse_append] using
    (cut (k:=k) (x++y++z) tail (by simp [hk,Nat.add_assoc]))

private theorem turnAll (x y z w : Row) (hk : k = x.length+y.length+z.length+w.length) :
    flip (x ++ (y ++ (z ++ w))) k =
      w.reverse ++ (z.reverse ++ (y.reverse ++ x.reverse)) := by
  simpa only [append_assoc,reverse_append,append_nil] using
    (cut (k:=k) (x++y++z++w) [] (by simp [hk,Nat.add_assoc]))

def setup (a b : Nat) : Row := [a,a+b,a+b+a,2*a]
def splice (a b : Nat) : Row := [b,2*(a+b)-a,a+b,2*(a+b)]

theorem stage (hu : u.length = a) (hv : v.length = b) (hw : w.length = a) (z : Row) :
    play (u ++ v ++ w ++ z) (setup a b) = u ++ w ++ v ++ z := by
  simp only [play,setup,foldl_cons,foldl_nil,append_assoc]
  rw [cut u _ hu.symm,cut2 _ _ _ (by simp [hu,hv]),reverse_reverse,
      cut3 _ _ _ _ (by simp [hu,hv,hw];omega),reverse_reverse,
      cut2 _ _ _ (by simp [hu,hw];omega),reverse_reverse,reverse_reverse]

theorem finish (hu : u.length = a) (hv : v.length = b)
    (hw : w.length = a) (hz : z.length = b) :
    play (v.reverse ++ z.reverse ++ w.reverse ++ u.reverse) (splice a b) =
      u ++ v ++ w ++ z := by
  simp only [play,splice,foldl_cons,foldl_nil,append_assoc]
  rw [cut _ _ (by simp [hv]),reverse_reverse,cut3 _ _ _ _ (by simp [hv,hw,hz];omega),
      reverse_reverse,reverse_reverse,cut2 _ _ _ (by simp [hw,hz]),
      turnAll _ _ _ _ (by simp [hu,hv,hw,hz];omega)]
  simp

/-- Each child receives two even rows. The number of leaves depends only on h. -/
def cuts (h : Nat) : Row :=
  if h ≤ 128 then plusCuts ((h-4)/2)
  else
    let a := 2*(h/4)
    let b := h-a
    setup a b ++ cuts a ++ [2*h] ++ cuts b ++ splice a b
termination_by h
decreasing_by all_goals omega

def leaves (h : Nat) : Nat :=
  if h ≤ 128 then 1
  else leaves (2*(h/4)) + leaves (h-2*(h/4))
termination_by h
decreasing_by all_goals omega

def SortsRows (h : Nat) (ks : Row) := Legal (2*h) ks ∧
  ∀ (l r : Row), l.length = h → r.length = h → play (braid l r) ks = l++r

private theorem prefix_sort (ok : SortsRows h cs) (hl : l.length = h)
    (hr : r.length = h) (tail : Row) :
    play (braid l r ++ tail) cs = l ++ r ++ tail := by
  rw [First.playAppend,ok.2 l r hl hr]
  intro j hj
  have := (ok.1 j hj).2
  simp; omega

private theorem seq (p cs ds : Row) :
    play p (cs++ds) = play (play p cs) ds := by simp [play,foldl_append]

private theorem one (p : Row) (k : Nat) : play p [k] = flip p k := rfl

private theorem combine (left : SortsRows a cs) (right : SortsRows b ds)
    (hu : u.length = a) (hv : v.length = b) (hw : w.length = a) (hz : z.length = b)
    (ae : a%2 = 0) (be : b%2 = 0) :
    play (braid (u++v) (w++z))
      (setup a b ++ cs ++ [2*(a+b)] ++ ds ++ splice a b) =
      (u++v)++(w++z) := by
  have st : play (braid (u++v) (w++z)) (setup a b) =
      braid u w ++ (weave v z ++ weave z v) := by
    unfold braid
    rw [weave_append (by omega) (by omega) (by omega),
        weave_append (by omega) (by omega) (by omega)]
    simpa only [append_assoc] using stage
      (u:=weave u w) (v:=weave v z) (w:=weave w u) (a:=a) (b:=b)
      (by simp [hu]) (by simp [hv]) (by simp [hw]) (weave z v)
  have rev : flip (u++w++(weave v z ++ weave z v)) (2*(a+b)) =
      braid v.reverse z.reverse ++ (w.reverse ++ u.reverse) := by
    simp only [append_assoc]
    rw [turnAll _ _ _ _ (by simp [hu,hw,hv,hz];omega),
        weave_reverse (by omega) (by omega),weave_reverse (by omega) (by omega)]
    simp only [braid,append_assoc]
  rw [seq,seq,seq,seq,st,prefix_sort left hu hw,one,rev,
      prefix_sort right (by simp [hv]) (by simp [hz])]
  simpa only [append_assoc] using finish hu hv hw hz

theorem join_rows (left : SortsRows a cs) (right : SortsRows b ds)
    (al : 2 ≤ a) (bl : 2 ≤ b) (ae : a%2 = 0) (be : b%2 = 0) :
    SortsRows (a+b) (setup a b ++ cs ++ [2*(a+b)] ++ ds ++ splice a b) := by
  constructor
  · intro j hj
    have low : ∀ k ∈ cs, 2 ≤ k ∧ k ≤ 2*(a+b) := by
      intro k hk
      have := left.1 k hk
      omega
    have high' : ∀ k ∈ ds, 2 ≤ k ∧ k ≤ 2*(a+b) := by
      intro k hk
      have := right.1 k hk
      omega
    simp only [setup,splice,mem_append,mem_cons,not_mem_nil,or_false] at hj
    rcases hj with (((((e|e|e|e)|m)|e)|m)|e|e|e|e) <;>
      first | exact low j m | exact high' j m | omega
  · intro x y hx hy
    have h := combine left right (u:=x.take a) (v:=x.drop a) (w:=y.take a) (z:=y.drop a)
      (by simp [hx]) (by simp [hx]) (by simp [hy]) (by simp [hy]) ae be
    simpa only [take_append_drop] using h

/-- Legality and the permutation action on any two equal, even rows. -/
theorem correct (hl : 4 ≤ h) (he : h%2 = 0) : SortsRows h (cuts h) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    rw [cuts]
    split
    · have hq : half ((h-4)/2) = h := by unfold half; omega
      refine ⟨?_,?_⟩
      · simpa only [hq] using legal_plus ((h-4)/2)
      · intro x y hx hy
        exact base _ (by omega) (by omega)
    · let a := 2*(h/4)
      let b := h-a
      have ha := ih a (by unfold a;omega) (by unfold a;omega) (by unfold a;omega)
      have hb := ih b (by unfold b a;omega) (by unfold b a;omega) (by unfold b a;omega)
      have sum : a+b = h := by unfold b a;omega
      have result := join_rows ha hb (by unfold a;omega) (by unfold b a;omega)
        (by unfold a;omega) (by unfold b a;omega)
      rw [sum] at result
      exact result

theorem size (hl : 64 ≤ h) (he : h%2 = 0) :
    (cuts h).length + 9 = 2*h + 10*leaves h ∧ 64*leaves h ≤ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    rw [cuts,leaves]
    by_cases small : h ≤ 128
    · rw [if_pos small,if_pos small,size_plus]
      unfold half; omega
    · have ha := ih (2*(h/4)) (by omega) (by omega) (by omega)
      have hb := ih (h-2*(h/4)) (by omega) (by omega) (by omega)
      simp only [if_neg small,setup,splice,length_append,length_cons,length_nil]
      omega

/-- Number of pair exchanges when each reversal is executed literally. -/
def work (cs : Row) := (cs.map (fun k => k/2)).sum

@[simp] theorem work_append (cs ds : Row) :
    work (cs++ds) = work cs + work ds := by simp [work]

theorem work_limit (ok : Legal (2*h) cs) : work cs ≤ cs.length*h := by
  induction cs with
  | nil => simp [work]
  | cons k ks ih =>
    have hk := (ok k (by simp)).2
    have hr := ih (fun i hi => ok i (mem_cons_of_mem k hi))
    have wc : work (k::ks) = k/2 + work ks := by simp [work]
    rw [wc,length_cons,Nat.succ_mul]
    omega

/-- Linear work per level. Taking d logarithmic in h bounds the movement. -/
theorem movement (d h : Nat) (hl : 4 ≤ h) (he : h%2 = 0) (hd : h ≤ 128*2^d) :
    work (cuts h) ≤ (257+6*d)*h := by
  induction d generalizing h with
  | zero =>
    simp at hd
    have eq : half ((h-4)/2) = h := by unfold half;omega
    have lg := (correct hl he).1
    have le := work_limit lg
    have ll : (cuts h).length ≤ 257 := by
      conv => lhs; arg 1; rw [cuts,if_pos hd]
      rw [size_plus,eq]
      omega
    exact Nat.le_trans le (Nat.mul_le_mul_right h ll)
  | succ d ih =>
    by_cases small : h ≤ 128
    · have le := ih h hl he (by have := Nat.two_pow_pos d;omega)
      exact Nat.le_trans le (Nat.mul_le_mul_right h (by omega))
    · rw [Nat.pow_succ] at hd
      let a := 2*(h/4)
      let b := h-a
      have ha := ih a (by unfold a;omega) (by unfold a;omega) (by unfold a;omega)
      have hb := ih b (by unfold b a;omega) (by unfold b a;omega) (by unfold b a;omega)
      have sum : a+b = h := by unfold b a;omega
      have children := Nat.add_le_add ha hb
      rw [← Nat.mul_add,sum] at children
      have charge : work (setup a b) + work [2*h] + work (splice a b) ≤ 6*h := by
        simp [work,setup,splice];omega
      rw [cuts,if_neg small]
      change work (setup a b ++ cuts a ++ [2*h] ++ cuts b ++ splice a b) ≤ _
      simp only [work_append]
      rw [show 257+6*(d+1) = (257+6*d)+6 by omega, Nat.add_mul]
      omega

theorem unweave (p : Row) (hl : 4 ≤ h) (he : h%2 = 0) (hp : p.length = 2*h) :
    play ((range (2*h)).map fun i => p[high h i]?.getD 0) (cuts h) = p := by
  let l := p.take h
  let r := p.drop h
  have ll : l.length = h := by simp [l,hp];omega
  have rl : r.length = h := by simp [r,hp];omega
  have lr : l++r = p := take_append_drop h p
  have eq : (range (2*h)).map (fun i => p[high h i]?.getD 0) = braid l r := by
    apply ext_getElem (by simp [ll,rl];omega)
    intro j hj gj
    have lt : j < 2*h := by simpa using hj
    have ht : high h j < p.length := by unfold high;split <;> (try split) <;> omega
    rw [getElem_map,getElem_range,eq_comm,getElem_eq_iff,braid_at ll rl he lt,lr,
        getElem?_eq_getElem ht]
    rfl
  rw [eq,(correct hl he).2 l r ll rl,lr]

/-- The C++ recursion's mathematical word sorts the unshifted high stride. -/
theorem high_stride (hl : 4 ≤ h) (he : h%2 = 0) :
    play (stride (2*h) (h+1)) (cuts h) = range (2*h) := by
  have eq : stride (2*h) (h+1) =
      (range (2*h)).map (fun i => (range (2*h))[high h i]?.getD 0) := by
    apply map_congr_left
    intro j hj
    have lt := mem_range.mp hj
    have ht : high h j < 2*h := by unfold high;split <;> (try split) <;> omega
    rw [high_index lt,getElem?_range ht]
    rfl
  rw [eq]
  exact unweave _ hl he (by simp)

/-- Rotate the target left by s places. -/
def shifted (n s : Nat) : Row := (range n).drop s ++ (range n).take s

@[simp] theorem size_shifted (n s : Nat) : (shifted n s).length = n := by
  simp [shifted];omega

private theorem mod_sum {x y : Nat} (hx : x < n) (hy : y < n) :
    (x+y)%n = if x+y < n then x+y else x+y-n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem shifted_at {s : Nat} (hs : s < n) (hi : i < n) :
    (shifted n s)[i]? = some ((s+i)%n) := by
  rw [shifted,mod_sum hs hi]
  split
  · rw [getElem?_append_left (by simp;omega),getElem?_drop,getElem?_range (by omega)]
  · rw [getElem?_append_right (by simp;omega),length_drop,length_range,
        getElem?_take,if_pos (by omega),getElem?_range (by omega)]
    congr 1;omega

def align (n s : Nat) := if s=0 then [] else [n-s,n,s].filter fun k => decide (2 ≤ k)

theorem align_ok {s : Nat} (hs : s < n) :
    Legal n (align n s) ∧ (align n s).length ≤ 3 ∧
    play (shifted n s) (align n s) = range n := by
  by_cases zero : s = 0
  · subst s; simp [Legal,align,shifted,play]
  rw [align,if_neg zero]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    simp at hj
    omega
  · exact length_filter_le _ _
  let p := (range n).take s
  let q := (range n).drop s
  have lp : p.length = s := by simp [p];omega
  have lq : q.length = n-s := by simp [q]
  have rev : flip (q.reverse ++ p) n = p.reverse ++ q := by
    have e : n = (q.reverse ++ p).length := by simp [lp,lq];omega
    simpa using cut (q.reverse ++ p) [] e
  have act : play (shifted n s) [n-s,n,s] = range n := by
    change flip (flip (flip (q++p) (n-s)) n) s = _
    rw [cut q p lq.symm,rev,cut p.reverse q (by simp [lp]),reverse_reverse]
    exact take_append_drop s _
  have skip : ∀ (cs : Row) (x : Row),
      play x (cs.filter fun k => decide (2 ≤ k)) = play x cs := by
    intro cs
    induction cs with
    | nil => intro x; rfl
    | cons j js ih =>
      intro x
      by_cases good : 2 ≤ j
      · simp only [filter_cons,decide_eq_true good,if_true]
        exact ih (flip x j)
      · simp only [filter_cons,decide_eq_false good,Bool.false_eq_true,if_false]
        have id : flip x j = x := by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
          · simp [flip]
          · cases x <;> simp [flip]
        change play x _ = play (flip x j) js
        rw [id,ih]
  rw [skip,act]

def affine (n step s : Nat) : Row := (range n).map fun i => (s+i*step)%n

theorem affine_high {s : Nat} (hs : s < 2*h) (hl : 4 ≤ h) (he : h%2 = 0) :
    play (affine (2*h) (h+1) s) (cuts h) = shifted (2*h) s := by
  rw [← unweave (shifted (2*h) s) hl he (size_shifted _ _)]
  congr 1
  apply map_congr_left
  intro j hj
  have lt := mem_range.mp hj
  have ht : high h j < 2*h := by unfold high;split <;> (try split) <;> omega
  rw [shifted_at hs ht,← high_index lt,Nat.add_mod_mod]
  rfl

theorem affine_low {s : Nat} (hs : s < 2*h) (hl : 4 ≤ h) (he : h%2 = 0) :
    play (affine (2*h) (h-1) s) (cuts h) = (shifted (2*h) ((s+1)%(2*h))).reverse := by
  let o := (s+1)%(2*h)
  have ho : o < 2*h := Nat.mod_lt _ (by omega)
  have step : o = if s+1 < 2*h then s+1 else 0 := by
    unfold o
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show s+1 = 2*h by omega,Nat.mod_self]
  have e := unweave (shifted (2*h) o).reverse hl he (by simp)
  refine Eq.trans ?_ e
  congr 1
  apply map_congr_left
  intro j hj
  have lt := mem_range.mp hj
  have hi : high h j < 2*h := by unfold high;split <;> (try split) <;> omega
  have lo : low h j < 2*h := by unfold low;split <;> (try split) <;> omega
  have rel : low h j = if high h j = 0 then 0 else 2*h - high h j := by
    unfold high low
    split <;> (try split) <;> (try split) <;> omega
  rw [getElem?_reverse (by simp;omega),size_shifted,shifted_at ho (by omega),
    ← Nat.add_mod_mod,low_index he lt,mod_sum hs lo,mod_sum ho (by omega)]
  simp only [Option.getD_some]
  split at step <;> split at rel <;> split <;> split <;> omega

theorem cap_room (big : 256 < n) : n + 10*(n/128) + 3 ≤ cap n := by
  unfold cap Seeds.target Boost.improved Boost.rounds Boost.span Boost.pathCount
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  omega

theorem last_cut (big : 128 < h) : (cuts h).dropLast ++ [2*h] = cuts h := by
  have eq : 2*(h/4) + (h - 2*(h/4)) = h := by omega
  rw [cuts,if_neg (by omega)]
  simp only [splice,eq]
  rw [dropLast_append_cons,append_assoc]
  rfl

theorem low_prefix {s : Nat} (hs : s < 2*h) (big : 128 < h) (he : h%2 = 0) :
    play (affine (2*h) (h-1) s) (cuts h).dropLast = shifted (2*h) ((s+1)%(2*h)) := by
  have calcLow := affine_low hs (by omega) he
  rw [← last_cut big,seq,one] at calcLow
  have full : ∀ x : Row, x.length = 2*h → flip x (2*h) = x.reverse := by
    intro x len
    rw [← len];simp [flip]
  rw [full _ (by rw [(playPerm ..).length_eq];simp [affine]),reverse_inj] at calcLow
  exact calcLow

def step (h : Nat) (up : Bool) := if up then h+1 else h-1
def plan (h s : Nat) (up : Bool) : Row :=
  if up then cuts h ++ align (2*h) s
  else (cuts h).dropLast ++ align (2*h) ((s+1)%(2*h))

private theorem aligned {s : Nat} (hs : s < 2*h) (base : Legal (2*h) cs)
    (toShift : play p cs = shifted (2*h) s) :
    Legal (2*h) (cs++align (2*h) s) ∧ play p (cs++align (2*h) s) = range (2*h) ∧
    (cs++align (2*h) s).length ≤ cs.length+3 ∧ work (cs++align (2*h) s) ≤ work cs+3*h := by
  obtain ⟨ok,len,act⟩ := align_ok hs
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_append.mp hj with m|m
    · exact base j m
    · exact ok j m
  · rw [seq,toShift,act]
  · rw [length_append];omega
  · rw [work_append]
    exact Nat.add_le_add_left (Nat.le_trans (work_limit ok) (Nat.mul_le_mul_right h len)) _

/-- Both directions and every cyclic shift. The bound on work counts only
the literal exchanges, with two entries swapped at a time. -/
theorem plan_correct {s : Nat} (up : Bool) (hs : s < 2*h) (big : 128 < h) (he : h%2 = 0) :
    Legal (2*h) (plan h s up) ∧
    play (affine (2*h) (step h up) s) (plan h s up) = range (2*h) ∧
    (plan h s up).length ≤ 2*h+10*(2*h/128)+3 ∧
    (plan h s up).length ≤ cap (2*h) ∧
    ∀ d, h ≤ 128*2^d → work (plan h s up) ≤ (260+6*d)*h := by
  have ok := (correct (by omega) he).1
  have sz := size (by omega) he
  have budget := cap_room (n:=2*h) (by omega)
  have terms : Legal (2*h) (plan h s up) ∧
      play (affine (2*h) (step h up) s) (plan h s up) = range (2*h) ∧
      (plan h s up).length ≤ (cuts h).length + 3 ∧
      work (plan h s up) ≤ work (cuts h) + 3*h := by
    cases up
    · have lg := ok
      rw [← last_cut big] at lg
      have valid : Legal (2*h) (cuts h).dropLast :=
        fun j hj => lg j (mem_append_left _ hj)
      have bound : work (cuts h).dropLast ≤ work (cuts h) := by
        have m := congrArg work (last_cut big)
        rw [work_append] at m
        omega
      obtain ⟨g,f,len,c⟩ := aligned (Nat.mod_lt _ (by omega)) valid (low_prefix hs big he)
      refine ⟨g,f,?_,?_⟩
      · rw [length_dropLast] at len
        exact Nat.le_trans len (by omega)
      · exact Nat.le_trans c (by omega)
    · exact aligned hs ok (affine_high hs (by omega) he)
  obtain ⟨g,f,len,c⟩ := terms
  refine ⟨g,f,by omega,by omega,?_⟩
  intro d hd
  have cost := movement d h (by omega) he hd
  rw [show 260+6*d = (257+6*d)+3 by omega,Nat.add_mul]
  omega

#print axioms correct
#print axioms size
#print axioms plan_correct

end Pancakes.Direct.SplitStride
