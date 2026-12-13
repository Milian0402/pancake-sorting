import Direct.Stride

namespace Pancakes.Direct.Stride
open List
variable {n h i x t k b z : Nat} {ks cs p q : Row}

def Legal (n : Nat) (ks : Row) := ∀ k ∈ ks, 2 ≤ k ∧ k ≤ n

theorem flip_at (hk : k ≤ p.length) (i : Nat) :
    (flip p k)[i]? = p[turnAt k i]? := by
  have len : (p.take k).length = k := by simp [Nat.min_eq_left hk]
  unfold flip turnAt
  split
  · rename_i h
    rw [getElem?_append_left (by simp [len,h]),getElem?_reverse (by omega),
        getElem?_take, len, if_pos (by omega)]
  · rename_i h
    rw [getElem?_append_right (by simp [len];omega),length_reverse,len,getElem?_drop,
        Nat.add_sub_of_le (by omega)]

theorem play_at (ok : Legal p.length ks) (i : Nat) :
    (play p ks)[i]? = p[follow ks.reverse i]? := by
  induction ks generalizing p i with
  | nil => rfl
  | cons k ks ih =>
    have ok' : Legal (flip p k).length ks := by
      rw [(flipPerm ..).length_eq]
      exact fun _ m => ok _ (mem_cons_of_mem k m)
    change (play (flip p k) ks)[i]? = _
    rw [ih ok',flip_at (ok k (by simp)).2,reverse_cons,follow_append,follow,follow]

theorem follow_lt (ok : Legal n ks) (hi : i < n) : follow ks i < n := by
  induction ks generalizing i with
  | nil => exact hi
  | cons k ks ih =>
    have hk := ok k (by simp)
    rw [follow]
    exact ih (fun _ m => ok _ (mem_cons_of_mem k m)) (by unfold turnAt;split <;> omega)

theorem legal_rev (ok : Legal n ks) : Legal n ks.reverse := by simpa [Legal] using ok

theorem reaches (f : Nat → Nat) (ok : Legal n ks)
    (action : ∀ i < n, follow ks i = f i) :
    play ((range n).map f) ks = range n := by
  have sz : ((range n).map f).length = n := by simp
  have hk : Legal ((range n).map f).length ks := by rw [sz];exact ok
  have lt := (playPerm ((range n).map f) ks).length_eq
  apply ext_getElem (by simp [lt])
  intro i hi h
  have l : i < n := by simpa using h
  have hl := follow_lt (legal_rev ok) l
  rw [getElem_eq_iff,play_at hk,getElem?_map,getElem?_range hl,getElem_range,Option.map_some,
    ← action _ hl]
  simpa using congrArg some (there_back ks.reverse i)

def edge (a b : Nat) := if a+1=b ∨ b+1=a then 0 else 1

theorem symm_edge (a b : Nat) : edge a b = edge b a := by
  simp [edge,or_comm]

def inside : Row → Nat
 | [] => 0
 | [_] => 0
 | x::y::xs => edge x y + inside (y::xs)

def gaps (p : Row) (n : Nat) := inside (p++[n])

theorem gaps_cons (x : Nat) (p : Row) (n : Nat) :
    gaps (x::p) n = edge x (p.headD n) + gaps p n := by
  cases p <;> rfl

theorem split_gaps (p q : Row) (z : Nat) :
    gaps (p++q) z = gaps p (q.headD z) + gaps q z := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons x p ih =>
    rw [cons_append,gaps_cons,gaps_cons,ih,Nat.add_assoc]
    cases p <;> rfl

theorem snoc_pair (p : Row) (x y : Nat) :
    inside (p++[x,y]) = inside (p++[x]) + edge x y := by
  have := split_gaps p [x] y
  simpa [gaps,inside] using this

theorem rev_gaps (p : Row) (x : Nat) : gaps p.reverse x = inside (x::p) := by
  induction p generalizing x with
  | nil => rfl
  | cons y p ih =>
    rw [gaps,reverse_cons,append_assoc]
    change inside (p.reverse ++ [y,x]) = _
    rw [snoc_pair,inside,symm_edge x y,Nat.add_comm]
    exact congrArg (edge y x + ·) (ih y)

theorem inside_rev (p : Row) : inside p.reverse = inside p := by
  cases p with
  | nil => rfl
  | cons x p => rw [reverse_cons]; exact rev_gaps p x

theorem at_most_one (p : Row) (x : Nat) : gaps p x ≤ inside p + 1 := by
  have h := rev_gaps p.reverse x
  rw [reverse_reverse] at h
  rw [h,← inside_rev p]
  cases p.reverse with
  | nil => simp [inside]
  | cons y ys =>
    rw [inside]
    unfold edge;split <;> omega

/-- Even and odd labels are in even and odd positions, respectively. -/
def Alternates (p : Row) := ∀ i (hi : i < p.length), p[i] % 2 = i % 2

theorem flip_bound (p : Row) (k n : Nat) :
    gaps p n ≤ gaps (flip p k) n + 1 := by
  let a := p.take k
  let b := p.drop k
  have eq : a ++ b = p := take_append_drop ..
  change gaps p n ≤ gaps (a.reverse++b) n + 1
  have key : gaps p n = gaps a (b.headD n) + gaps b n := eq ▸ split_gaps a b n
  rw [key,split_gaps,rev_gaps]
  have h := at_most_one a (b.headD n)
  generalize a = xs at h ⊢
  cases xs with
  | nil => simp [inside,gaps] at *
  | cons x q => rw [inside];omega

theorem even_cost (hp : Alternates p) (sz : p.length = n)
    (lo : 2 ≤ k) (hi : k ≤ n) (even : k%2=0) :
    gaps p n ≤ gaps (flip p k) n := by
  let a := p.take k
  let b := p.drop k
  have eq : a ++ b = p := take_append_drop ..
  have lengthA : a.length = k := by simp [a,sz,Nat.min_eq_left hi]
  have right : b.headD n % 2 = 0 := by
    by_cases h : k = n
    · simp [b,drop_eq_nil_of_le (show p.length ≤ k by omega),← h,even]
    · have h' : k < p.length := by omega
      have g : (p.drop k).headD n = p[k] := by
        have hh : (p.drop k)[0]? = some p[k] := by simp [getElem?_drop,h']
        generalize p.drop k = xs at hh ⊢
        cases xs <;> simp_all
      rw [g, hp k h',even]
  have top : a.headD n % 2 = 0 := by
    have e : p.headD n % 2 = 0 := by
      have := hp 0 (by omega)
      cases p <;> simp_all
    cases p <;> cases k <;> simp_all [a]
  change gaps p n ≤ gaps (a.reverse++b) n
  have key : gaps p n = gaps a (b.headD n) + gaps b n := eq ▸ split_gaps a b n
  rw [key,split_gaps,rev_gaps]
  have h := at_most_one a (b.headD n)
  generalize a = xs at h top ⊢
  cases xs with
  | nil => simp [inside,gaps]
  | cons x q =>
    have e : edge (b.headD n) x = 1 := by
      simp only [headD_cons] at top
      unfold edge;split <;> omega
    rw [inside,e]
    omega

theorem odd_stays (hp : Alternates p) (hk : k ≤ p.length) (odd : k%2=1) :
    Alternates (flip p k) := by
  intro i hi
  rw [(flipPerm ..).length_eq] at hi
  have lt : turnAt k i < p.length := by unfold turnAt;split <;> omega
  have hi' : i < (flip p k).length := by rw [(flipPerm ..).length_eq];exact hi
  have eq : (flip p k)[i] = p[turnAt k i] := by
    rw [getElem_eq_iff,flip_at hk,getElem?_eq_getElem lt]
  rw [eq,hp _ lt]
  unfold turnAt;split <;> omega

theorem gaps_order (n : Nat) : gaps (range n) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_succ,split_gaps]
    change gaps (range n) n + gaps [n] (n+1) = 0
    rw [ih,gaps_cons]
    simp [edge,gaps,inside]

theorem ordinary_bound (p ks : Row) (ends : play p ks = range n) :
    gaps p n ≤ ks.length := by
  induction ks generalizing p with
  | nil => change p = range n at ends;rw [ends,gaps_order];exact Nat.zero_le _
  | cons k ks ih =>
    have tail := ih (flip p k) ends
    have := flip_bound p k n
    simp only [length_cons];omega

theorem with_even (ks : Row) (ok : Legal n ks) (sz : p.length=n)
    (hp : Alternates p) (ends : play p ks = range n) (has : ∃ k ∈ ks, k%2=0) :
    gaps p n + 1 ≤ ks.length := by
  induction ks generalizing p with
  | nil => simp at has
  | cons k ks ih =>
    have b := ok k (by simp)
    by_cases e : k%2=0
    · have h := even_cost hp sz b.1 b.2 e
      have t := ordinary_bound (flip p k) ks ends
      simp only [length_cons];omega
    · obtain ⟨j,hj,ej⟩ := has
      have mem : j ∈ ks := (mem_cons.mp hj).resolve_left (by intro eq;subst j;contradiction)
      have t := ih (fun _ m => ok _ (mem_cons_of_mem k m))
        ((flipPerm p k).length_eq.trans sz) (odd_stays hp (by omega) (by omega))
        ends ⟨j,mem,ej⟩
      have := flip_bound p k n
      simp only [length_cons];omega

theorem fixed_bottom (ok : Legal n ks) (nop : n ∉ ks) : follow ks (n-1) = n-1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have le := ok k (by simp)
    simp only [mem_cons,not_or] at nop
    rw [follow,turnAt,if_neg (by omega)]
    exact ih (fun _ m => ok _ (mem_cons_of_mem k m)) nop.2

theorem parity_bound (even : n%2=0) (pos : 0<n) (sz : p.length=n)
    (hp : Alternates p) (wrong : p[n-1]? ≠ some (n-1))
    (ok : Legal n ks) (ends : play p ks = range n) :
    gaps p n + 1 ≤ ks.length := by
  apply with_even ks ok sz hp ends
  refine ⟨n,?_,even⟩
  by_cases h : n ∈ ks
  · exact h
  have r := play_at (p:=p) (ks:=ks) (by rw [sz];exact ok) (n-1)
  rw [ends, getElem?_range (by omega), fixed_bottom (legal_rev ok) (by simpa using h)] at r
  exact False.elim (wrong r.symm)

theorem gaps_max (p : Row) (z : Nat)
    (apart : ∀ i (hi : i < p.length), edge p[i] ((p[i+1]?).getD z) = 1) :
    gaps p z = p.length := by
  induction p with
  | nil => rfl
  | cons x q ih =>
    have here : edge x (q.headD z) = 1 := by
      have := apart 0 (by simp)
      cases q <;> simpa using this
    have tail : ∀ i (h : i < q.length), edge q[i] ((q[i+1]?).getD z) = 1 := by
      intro i h
      simpa using apart (i+1) (by simp [h])
    rw [gaps_cons,here,ih tail,length_cons,Nat.add_comm]

/-- Every gap must go. A full reversal is necessary to fix the bottom,
and the first even reversal cannot close any gap. -/
theorem tight (f : Nat → Nat) (even : n%2=0) (pos : 0<n)
    (par : ∀ i < n, f i % 2 = i % 2)
    (apart : ∀ i, i+1 < n → edge (f i) (f (i+1)) = 1)
    (last : edge (f (n-1)) n = 1)
    (ok : Legal n ks) (ends : play ((range n).map f) ks = range n) :
    n+1 ≤ ks.length := by
  have sz : ((range n).map f).length = n := by simp
  have hp : Alternates ((range n).map f) := by
    intro i hi
    rw [getElem_map,getElem_range];exact par i (by simpa using hi)
  have w : ((range n).map f)[n-1]? ≠ some (n-1) := by
    rw [getElem?_map,getElem?_range (by omega),Option.map_some]
    intro eq
    have e := Option.some.inj eq
    rw [e] at last
    unfold edge at last;split at last <;> omega
  have top := parity_bound even pos sz hp w ok ends
  rw [gaps_max,sz] at top
  · exact top
  · intro j hj
    rw [getElem_map,getElem_range,getElem?_map]
    by_cases h : j+1 < n
    · rw [getElem?_range h,Option.map_some];exact apart j h
    · rw [getElem?_eq_none (by simp;omega)]
      have eq : j=n-1 := by omega
      subst j
      exact last

end Pancakes.Direct.Stride
