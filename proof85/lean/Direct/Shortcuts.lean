import Direct.Greedy
import Direct.Suffix
import Direct.Select

/-!
The small lookup table and any external proposals are untrusted hints.
The program verifies every accepted word and has a total fallback.
-/
namespace Pancakes.Direct
open List Stride

def strip (n : Nat) : Row → Row
  | [] => []
  | x::xs => if x+1 = n then strip (n-1) xs else x::xs

def active (p : Row) : Row := (strip p.length p.reverse).reverse

namespace Tiny

def digits := (include_str "../small.txt").toUTF8

/-- Prefix sums of 0! through 9!. -/
def offset : Array Nat := #[0,1,2,4,10,34,154,874,5914,46234,409114]

def rank : Row → Nat → Nat
  | [],a => a
  | x::xs,a => rank xs (a*(xs.length+1) + (xs.filter (· < x)).length)

def word (p : Row) : Nat → Row
  | 0 => []
  | d+1 =>
    let i := offset[p.length]?.getD 0 + rank p 0
    let k := (digits[i]?.getD 48).toNat - 48
    if 2 ≤ k ∧ k ≤ p.length then k :: word (flip p k) d else []

end Tiny

def suggest (q : Row) : List Row :=
  let t := (q.length-8)/4
  let a := if q.length = 2*half t then
    (if q = stride (2*half t) (half t+1) then [plusCuts t] else []) ++
    (if q = stride (2*half t) (half t-1) then [minusCuts t] else [])
    else []
  let b := if q = [0,1,3,4,2] then [[4,5,3,2]]
    else if q.length ≤ 10 then [Tiny.word q (2*q.length)] else []
  a ++ b

/-- Generate a single in-process proposal only when neither a special
case nor an external candidate is available. The final decision is
always made by the replay checker. -/
def proposals (q : Row) (words : List Row) :=
  let exacts := suggest q
  let fast := if exacts.isEmpty && words.isEmpty && 11 ≤ q.length then
      [Greedy.propose q (cap q.length) 19997]
    else []
  exacts ++ (fast ++ words)

def answer (p : Row) (words : List Row := []) : Option Row :=
  runWith p (proposals (active p) words)

theorem answer_correct (p : Row) (valid : p.Perm (range p.length)) (words : List Row) :
    ∃ cs, answer p words = some cs ∧ cs.length ≤ cap p.length ∧ Sorts p cs ∧
      ∀ alt ∈ words, Sorts p alt → cs.length ≤ alt.length := by
  obtain ⟨cs,ok,bound,done,short⟩ := runWith_correct p valid (proposals (active p) words)
  exact ⟨cs,ok,bound,done,fun _ h => short _ (mem_append_right _ (mem_append_right _ h))⟩

theorem active_suffix (p : Row) (m : Nat) :
    active (p ++ suffix p.length m) = active p := by
  induction m with
  | zero => simp [suffix]
  | succ m ih =>
    have e : suffix p.length (m+1) = suffix p.length m ++ [p.length+m] := by
      simp [suffix,range_succ]
    have l : (suffix p.length m).length = m := by simp [suffix]
    rw [e,← append_assoc]
    unfold active at *
    rw [reverse_append,reverse_singleton,length_append,length_append,l,length_singleton,singleton_append,strip,
      if_pos rfl,Nat.add_sub_cancel]
    simpa only [length_append,l] using ih

theorem optimal_hint {p cs : Row} {n : Nat} (h : Shortest p cs n)
    (w : cs ∈ suggest (active p)) (m : Nat) (words : List Row) :
    ∃ ks, answer (p ++ suffix n m) words = some ks ∧
      Shortest (p ++ suffix n m) ks (n+m) ∧ ks.length = cs.length := by
  let u := p ++ suffix n m
  have sz : p.length = n := h.1.length_eq.trans length_range
  have eq : u.length = n+m := by simp [u,sz,suffix]
  have arg : active u = active p := by
    unfold u
    rw [← sz,active_suffix]
  obtain ⟨pm,leg,act,best⟩ := extend h m
  have perm : u.Perm (range u.length) := by rw [eq];exact pm
  obtain ⟨ks,run,_,sol,short⟩ := runWith_correct u perm (proposals (active u) words)
  have short' : ks.length ≤ cs.length := by
    apply short cs
    · rw [arg];exact mem_append_left _ w
    · unfold Sorts;rw [eq];exact ⟨leg,act⟩
  unfold Sorts at sol;rw [eq] at sol
  exact ⟨ks,run,⟨pm,sol.1,sol.2,fun alt a b => Nat.le_trans short' (best _ a b)⟩,
    Nat.le_antisymm short' (best _ sol.1 sol.2)⟩

theorem active_stride (t : Nat) (f : Nat → Nat)
    (bad : f (2*half t-1) + 1 ≠ 2*half t) :
    active ((range (2*half t)).map f) = (range (2*half t)).map f := by
  let n := 2*half t
  have add : n-1+1 = n := by unfold n half;omega
  have e : range n = range (n-1) ++ [n-1] := by rw [← range_succ,Nat.succ_eq_add_one,add]
  change active ((range n).map f) = _
  unfold active
  rw [length_map,length_range,e,map_append,map_singleton,reverse_append,reverse_singleton,
    singleton_append,strip,if_neg bad,reverse_cons,reverse_reverse]

theorem plus_exact (t m : Nat) (words : List Row) :
    let p := stride (2*half t) (half t+1) ++ suffix (2*half t) m
    ∃ cs, answer p words = some cs ∧ Shortest p cs (2*half t+m) ∧ cs.length = 2*half t+1 := by
  rw [← size_plus]
  apply optimal_hint (plus_optimal t).shortest
  have e : active (stride (2*half t) (half t+1)) = stride (2*half t) (half t+1) := by
    rw [stride_plus];apply active_stride
    unfold high half;repeat' split
    all_goals omega
  rw [e];unfold suggest
  have s : (stride (2*half t) (half t+1)).length = 2*half t := by simp [stride]
  have d : (2*half t-8)/4 = t := by unfold half;omega
  simp only [s,d,if_pos,mem_append,mem_singleton]
  exact Or.inl (Or.inl trivial)

theorem minus_exact (t m : Nat) (words : List Row) :
    let p := stride (2*half t) (half t-1) ++ suffix (2*half t) m
    ∃ cs, answer p words = some cs ∧ Shortest p cs (2*half t+m) ∧ cs.length = 2*half t+1 := by
  rw [← size_minus]
  apply optimal_hint (minus_optimal t).shortest
  have e : active (stride (2*half t) (half t-1)) = stride (2*half t) (half t-1) := by
    rw [stride_minus];apply active_stride
    unfold low half;repeat' split
    all_goals omega
  rw [e];unfold suggest
  have s : (stride (2*half t) (half t-1)).length = 2*half t := by simp [stride]
  have d : (2*half t-8)/4 = t := by unfold half;omega
  simp only [s,d,if_pos,mem_append,mem_singleton]
  exact Or.inl (Or.inr trivial)

theorem five_exact (m : Nat) (words : List Row) :
    let p := [0,1,3,4,2] ++ suffix 5 m
    ∃ cs, answer p words = some cs ∧ Shortest p cs (5+m) ∧ cs.length = 4 := by
  apply optimal_hint five
  exact mem_append_right _ (mem_singleton.mpr rfl)

#print axioms answer_correct
#print axioms plus_exact
#print axioms minus_exact
#print axioms five_exact
end Pancakes.Direct
