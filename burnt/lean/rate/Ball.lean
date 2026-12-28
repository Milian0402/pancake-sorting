import rate.Refusal

/-!
Expose actual orders of signed pieces. At each step the test uses
only the exposed prefix. A degree-six graph and disjoint piece ends
bound the number of choices that can be too close. The candidate
orders can be an arbitrary subset of all signed orders.
-/
namespace BurntLimit.Rate
open Boxes Completions Runs
open scoped Classical

namespace Scan

abbrev Choice := Nat × Bool
abbrev Order := List Choice

/-- Prefixes are recorded with the most recent piece first. -/
structure Rule where
  graph : Order → Nat → List Nat
  degree : ∀ past i, (graph past i).length ≤ 6
  first : Choice → Nat
  last : Choice → Nat
  unique : ∀ i j b, first (i,b) = first (j,b) → i = j

def near (G : Nat → List Nat) : Nat → Nat → List Nat
  | 0, x => [x]
  | g+1, x => x :: (G x).flatMap (near G g)

theorem close {G : Nat → List Nat} {g i j : Nat} :
    j ∈ near G g i ↔ Pairing.Within G g i j := by
  constructor
  · induction g generalizing i with
    | zero =>
      intro e
      obtain rfl := List.mem_singleton.mp e
      exact .here _ _
    | succ g ih =>
      intro e
      rcases List.mem_cons.mp e with rfl|m
      · exact .here _ _
      · obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp m
        exact .step hv (ih m)
  · intro p
    induction p with
    | here _ g => cases g <;> exact .head _
    | step e _ ih => exact .tail _ (List.mem_flatMap.mpr ⟨_,e,ih⟩)

theorem size (G : Nat → List Nat) (degree : ∀ i, (G i).length ≤ 6) (g i : Nat) :
    5*(near G g i).length + 1 ≤ 6^(g+1) := by
  induction g generalizing i with
  | zero => exact Nat.le_refl _
  | succ g ih =>
    have inside (xs : List Nat) :
        5*(xs.flatMap (near G g)).length + xs.length ≤ xs.length * 6^(g+1) := by
      induction xs with
      | nil => simp
      | cons x xs h =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul xs.length,Nat.mul_add]
        have := ih x
        omega
    have le := Nat.mul_le_mul_right (6^(g+1)-1) (degree i)
    have pos := Nat.pow_pos (by decide : 0 < 6) (n:=g+1)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at le
    have v := inside (G i)
    have := Nat.le_mul_of_pos_right (G i).length pos
    rw [near,List.length_cons,Nat.pow_succ _ (g+1)]
    omega

def danger (s : Rule) (g : Nat) : Order → List Nat
  | [] => []
  | x::xs => near (s.graph (x::xs)) g (s.last x)

theorem danger_cap (s : Rule) (g : Nat) (p : Order) :
    (danger s g p).length ≤ 6^(g+2) := by
  cases p with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    have := size _ (s.degree (x::xs)) g (s.last x)
    rw [danger,Nat.pow_succ _ (g+1)]
    omega

def rejected (s : Rule) (g : Nat) (p : Order) (x : Choice) :=
  decide (s.first x ∈ danger s g p)

def hits (s : Rule) (g : Nat) : Order → Order → Nat
  | _, [] => 0
  | p, x::xs => (if rejected s g p x then 1 else 0) + hits s g (x::p) xs

def menu (pool : List Nat) : Order :=
  pool.map (fun x => (x,false)) ++ pool.map (fun x => (x,true))

theorem menu_size (pool : List Nat) : (menu pool).length = 2*pool.length := by
  simp [menu,Nat.two_mul]

theorem menu_mem {pool : List Nat} {x : Choice} : x ∈ menu pool ↔ x.1 ∈ pool := by
  obtain ⟨i,b⟩ := x
  cases b <;> simp [menu]

theorem menu_nd {pool : List Nat} (d : pool.Nodup) : (menu pool).Nodup := by
  refine List.nodup_append.mpr ⟨d.map _ (by intro i j ne e; exact ne (Prod.mk.inj e).1),
    d.map _ (by intro i j ne e; exact ne (Prod.mk.inj e).1),?_⟩
  intro x mx y my eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp my
  exact Bool.false_ne_true (Prod.mk.inj eq).2

variable {pool : List Nat} {xs : Order} {ys : List Order} {x : Choice} {z : Order}

theorem menu_bad (s : Rule) (g : Nat) (p : Order) (d : pool.Nodup) :
    ((menu pool).filter (rejected s g p)).length ≤ 2*6^(g+2) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 (danger_cap s g p))
  rw [Nat.mul_comm]
  apply count_cases (fun i y => s.first y = i)
  · exact fun y m => ⟨_,of_decide_eq_true (List.mem_filter.mp m).2,rfl⟩
  intro i _ t sub same
  have nd := sub.nodup ((menu_nd d).filter (rejected s g p))
  have distinct : (t.map Prod.snd).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    rintro ⟨u,b⟩ ⟨v,c⟩ mu mv ne eq
    change b = c at eq
    subst c
    exact ne (Prod.ext (s.unique u v b ((same _ mu).trans (same _ mv).symm)) rfl)
  rw [← List.length_map (f := Prod.snd)]
  generalize t.map Prod.snd = signs at *
  match signs with
  | [] | [_] | [_,_] => simp
  | b::c::d::rest =>
    cases b <;> cases c <;> cases d <;> simp at distinct

def first (x : Choice) (y : Order) := y.head? == some x
def tails (ys : List Order) (x : Choice) := (ys.filter (first x)).map List.tail

theorem mem_tails : z ∈ tails ys x ↔ x::z ∈ ys := by
  constructor
  · intro m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨inc,h⟩ := List.mem_filter.mp my
    obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp (eq_of_beq h)
    exact inc
  · intro m
    exact List.mem_map.mpr ⟨x::z,List.mem_filter.mpr ⟨m,by simp [first]⟩,rfl⟩

theorem nodup_tails (d : ys.Nodup) : (tails ys x).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (d.filter (first x))
  intro u v mu mv ne eq
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp (eq_of_beq (List.mem_filter.mp mu).2)
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp (eq_of_beq (List.mem_filter.mp mv).2)
  exact ne (congrArg (List.cons x) eq)

theorem exact_count (nd : xs.Nodup)
    (all : ∀ y ∈ ys, ∃ i ∈ xs, first i y = true) :
    (xs.map (fun x => (tails ys x).length)).sum = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => obtain ⟨_,m,_⟩ := all _ (.head _); contradiction
  | cons x xs ih =>
    let pass y := !first x y
    have old : (ys.filter pass).length + (ys.filter (first x)).length = ys.length := by
      have h := (List.filter_append_perm (first x) ys).length_eq
      rw [List.length_append,Nat.add_comm] at h
      exact h
    obtain ⟨fresh,dist⟩ := List.nodup_cons.mp nd
    have h := ih (ys := ys.filter pass) dist (by
      intro y my
      obtain ⟨m,p⟩ := List.mem_filter.mp my
      obtain ⟨i,mi,q⟩ := all _ m
      rcases List.mem_cons.mp mi with rfl|u
      · simp [pass,q] at p
      · exact ⟨_,u,q⟩)
    have eq (z) (mz : z ∈ xs) : (tails (ys.filter pass) z).length = (tails ys z).length := by
      have choose : (fun y => first z y && pass y) = first z := by
        funext y
        by_cases hit : first z y = true
        · have e := eq_of_beq hit
          have ne : z ≠ x := fun e => fresh (e ▸ mz)
          simp [pass,first,e,ne]
        · simp [hit]
      simp only [tails,List.filter_filter,choose]
    rw [List.map_congr_left eq] at h
    rw [List.map_cons,List.sum_cons,h]
    unfold tails
    rw [List.length_map,Nat.add_comm,old]

def covers (ys : List Order) (pool : List Nat) :=
  ∀ y ∈ ys, (y.map Prod.fst).Perm pool

private theorem pool_head (p : covers ys pool) (pos : 0 < pool.length) :
    ∀ y ∈ ys, ∃ i ∈ menu pool, first i y = true := by
  intro y my
  have h := p _ my
  cases y with
  | nil => have := h.length_eq; simp at this; omega
  | cons i y =>
    exact ⟨i,menu_mem.mpr (h.mem_iff.mp (.head _)),by simp [first]⟩

private theorem pool_tail (p : covers ys pool) (x : Choice) :
    covers (tails ys x) (pool.erase x.1) := by
  intro z m
  have h := (p _ (mem_tails.mp m)).erase x.1
  rw [List.map_cons,List.erase_cons_head] at h
  exact h

theorem total_orders (nd : ys.Nodup) (valid : covers ys pool) :
    ys.length ≤ ordersCount pool.length := by
  induction eqn : pool.length generalizing pool ys with
  | zero =>
    have only (x) (m : x ∈ ys) : x = [] := by
      have := (valid _ m).length_eq.trans eqn
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    match ys with
    | [] => exact Nat.zero_le _
    | [_] => exact Nat.le_refl _
    | x::y::xs =>
      have e := (only _ (.head _)).trans (only _ (.tail _ (.head _))).symm
      exact ((List.nodup_cons.mp nd).1 (by simp [e])).elim
  | succ n ih =>
    rw [show ordersCount (n+1) = (menu pool).length * ordersCount n by
      rw [menu_size,‹pool.length = n+1›,ordersCount,Nat.pow_succ,fac,ordersCount];ac_rfl]
    apply count_cases (fun i y => first i y = true) (pool_head valid (by omega))
    intro i mi t st fit
    have old : covers t pool := fun y m => valid y (st.subset m)
    have h := ih (nodup_tails (x := i) (st.nodup nd)) (pool_tail old i)
      (by rw [List.length_erase_of_mem (menu_mem.mp mi)]; omega)
    rw [tails,List.length_map,List.filter_eq_self.mpr fit] at h
    exact h

theorem exposure (s : Rule) (g t : Nat) (p : Order) (nd : ys.Nodup)
    (d : pool.Nodup) (valid : covers ys pool) (few : ∀ y ∈ ys, t ≤ hits s g p y) :
    Exposure (6^(g+2)) pool.length t ys.length := by
  induction eqn : pool.length generalizing t p pool ys with
  | zero =>
    rw [← eqn]
    cases t with
    | zero => exact .all _ _ (total_orders nd valid)
    | succ t =>
      cases ys with
      | nil => exact .empty _ _
      | cons x xs =>
        have eq : x = [] := List.eq_nil_of_length_eq_zero (by
          simpa using (valid _ (.head _)).length_eq.trans eqn)
        have h := few _ (.head _)
        simp [eq,hits] at h
  | succ n ih =>
    cases t with
    | zero => rw [← eqn]; exact .all _ _ (total_orders nd valid)
    | succ t =>
      let reject := rejected s g p
      let good := (menu pool).filter (fun x => !reject x)
      let bad := (menu pool).filter reject
      let f x := (tails ys x).length
      have split : (bad ++ good).Perm (menu pool) := List.filter_append_perm _ _
      have number : (good.map f).sum + (bad.map f).sum = ys.length := by
        have h := (split.map f).sum_nat
        rw [List.map_append,List.sum_append,Nat.add_comm] at h
        exact h.trans (exact_count (menu_nd d) (pool_head valid (by omega)))
      have next (x) (m : x ∈ menu pool) (u : Nat) (small : ∀ y ∈ tails ys x, u ≤ hits s g (x::p) y) :
          Exposure (6^(g+2)) n u (f x) := by
        apply ih u _ (nodup_tails nd) (d.erase x.1) (pool_tail valid x) small
        rw [List.length_erase_of_mem (menu_mem.mp m)]
        omega
      rw [← number]
      apply Exposure.step
      · rw [List.length_map,← ‹pool.length = n+1›,← menu_size]
        exact List.length_filter_le ..
      · rw [List.length_map]; exact menu_bad s g p d
      · intro z mz
        obtain ⟨x,m,rfl⟩ := List.mem_map.mp mz
        obtain ⟨mx,h⟩ := List.mem_filter.mp m
        apply next x mx
        intro y my
        have old := few _ (mem_tails.mp my)
        have zero : rejected s g p x = false := by simpa [reject] using h
        simpa [hits,zero] using old
      · intro z mz
        obtain ⟨x,m,rfl⟩ := List.mem_map.mp mz
        obtain ⟨mx,h⟩ := List.mem_filter.mp m
        apply next x mx
        intro y my
        have old := few _ (mem_tails.mp my)
        have one : rejected s g p x = true := h
        rw [hits,if_pos one] at old
        omega

end Scan
/-- Distinct candidate states encode distinct signed orders. Accept
every order on which the prefix test rejects fewer than k boundaries.
Neither a family density bound nor a choice of successful order is
part of this local condition. -/
def Protection (P : Layer) (g k : Nat) (accept : Point → Prop) : Prop :=
  ∃ (s : Scan.Rule) (code : Snapshot → Scan.Order),
    (∀ x ∈ P.states, ∀ y ∈ P.states, code x = code y → x = y) ∧
    (∀ x ∈ P.states, ((code x).map Prod.fst).Perm (List.range P.size)) ∧
    ∀ x ∈ P.states, Scan.hits s g [] (code x) < k → accept (P.atState x)

theorem Protection.exposure {P : Layer} {g k : Nat} {accept : Point → Prop}
    (p : Protection P g k accept) :
    Exposure (6^(g+2)) P.size k (P.states.filter (fun x => decide (¬ accept (P.atState x)))).length := by
  obtain ⟨s,code,inj,perm,keep⟩ := p
  let bad := fun x => decide (¬ accept (P.atState x))
  have distinct : ((P.states.filter bad).map code).Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ (P.distinct.filter bad))
    intro x y mx my ne eq
    exact ne (inj _ (List.mem_filter.mp mx).1 _ (List.mem_filter.mp my).1 eq)
  have valid : Scan.covers ((P.states.filter bad).map code) (List.range P.size) := by
    intro y my
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp my
    exact perm x (List.mem_filter.mp m).1
  have high (y) (my : y ∈ (P.states.filter bad).map code) : k ≤ Scan.hits s g [] y := by
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp my
    obtain ⟨mem,h⟩ := List.mem_filter.mp m
    exact Nat.le_of_not_gt (fun lt => (of_decide_eq_true h) (keep _ mem lt))
  have exp := Scan.exposure s g k [] distinct List.nodup_range valid high
  rw [List.length_range,List.length_map] at exp
  exact exp

end BurntLimit.Rate
