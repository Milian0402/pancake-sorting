import Motion
import Boundary
import Widen

/-!
Count represented colors with an explicit list of distinct witnesses.
A change of coloring can split an old color. Every widening step keeps
all the witnesses and puts a fresh color at one more boundary end.
-/
namespace BurntLimit.Tiles.Orbit
open Centers.Projection Batching Branches

variable {g : Board} {k : Nat} {xs : List Port} {o σ : Nat → Nat} {π : Word}

structure Seen (g : Board) (k : Nat) (o : Nat → Nat) (xs : List Port) : Prop where
  mem : xs ⊆ ports k
  distinct : (xs.map (o ∘ tip g)).Nodup

theorem Seen.bound (h : Seen g k o xs) : xs.length ≤ 2*k := by
  have b := length_le h.distinct (List.map_subset (f := o ∘ tip g) h.mem)
  simpa only [List.length_map,ports_length] using b

theorem Seen.refine (h : Seen g k o xs) (c : ConstantOn (ends (join g k)) σ o) :
    Seen g k (orbit (ends (join g k)) σ) xs := by
  refine ⟨h.mem, List.pairwise_map.mpr ?_⟩
  exact (List.pairwise_map.mp h.distinct).imp (fun ne eq => ne (refine_color eq c))

theorem Seen.more {f : Nat → Bool} (h : Seen g k o xs) (good : Good g k)
    (a : Marks g k o σ f) :
    ∃ ys, Seen (grow g f) k (next o) ys ∧ ys.length = xs.length+1 := by
  let move := fun p => Classical.epsilon (fun q => q ∈ ports k ∧
    f (tip g q) = false ∧ o (tip g q) = o (tip g p))
  have ok : ∀ p ∈ xs, move p ∈ ports k ∧ f (tip g (move p)) = false ∧
      o (tip g (move p)) = o (tip g p) :=
    fun p hp => Classical.epsilon_spec (a.keep p (h.mem hp))
  obtain ⟨p,hp,e⟩ := a.fresh
  refine ⟨p :: xs.map move,⟨?_,?_⟩,by simp⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|u
    · exact hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp u
    exact (ok r hr).1
  · have eq : (xs.map move).map (next o ∘ tip (grow g f)) =
        (xs.map (o ∘ tip g)).map Nat.succ := by
      rw [List.map_map,List.map_map]
      apply List.map_inj_left.mpr
      intro q hq
      obtain ⟨mq,z,same⟩ := ok q hq
      simp only [Function.comp_apply,grow_tip good o f ((mem_ports _).mp mq),z,same]
      rfl
    rw [List.map_cons,eq,List.nodup_cons,Function.comp_apply,
      grow_tip good o f ((mem_ports _).mp hp),e]
    refine ⟨by simp, List.pairwise_map.mpr ?_⟩
    exact List.Pairwise.imp (fun ne eq => ne (Nat.succ.inj eq)) h.distinct

def paintSlots (u : Nat → Port) (x : Tile) := [u x.1,revPort (u x.2)]

theorem join_slots (g : Board) (u : Nat → Port) (k : Nat) :
    join (fun i => (g i).flatMap (paintSlots u)) k =
      (join g k).flatMap (paintSlots u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [join,ih,join,List.flatMap_append]

theorem slot_length (u : Nat → Port) (ts : List Tile) :
    (ts.flatMap (paintSlots u)).length = 2*ts.length := by
  induction ts with
  | nil => rfl
  | cons a ts ih => rw [List.flatMap_cons,List.length_append,ih]; simp [paintSlots]; omega

def Stable (g : Board) (k : Nat) (π : Word) (o : Nat → Nat) :=
  (layout g π).map (paint o) = (join g k).map (paint o)

theorem Stable.fixed (h : Stable g k π o) (step : layout g π = (join g k).map (paint σ)) :
    ConstantOn (ends (join g k)) σ o := by
  have hh := congrArg ends h
  rw [step,ends_paint,ends_paint,ends_paint,List.map_map] at hh
  exact List.map_inj_left.mp hh

theorem fixed_stable (step : layout g π = (join g k).map (paint σ))
    (h : ConstantOn (ends (join g k)) σ o) : Stable g k π o := by
  unfold Stable
  rw [step,List.map_map]
  apply List.map_inj_left.mpr
  intro x hx
  have a : x.1 ∈ ends (join g k) := List.mem_flatMap.mpr ⟨x,hx,by simp⟩
  have b : x.2 ∈ ends (join g k) := List.mem_flatMap.mpr ⟨x,hx,by simp⟩
  simp [paint,h _ a,h _ b]

theorem finish (h : Good g k) (v : (π.map Int.natAbs).Perm (labels k))
    (fixed : Stable g k π o) {f : Nat → Port}
    (service : ∀ i ∈ List.range k, ∃ b, f (o (tip g (i,b))) = (i,b)) :
    ∃ p : Pattern k π, (join p.slots k).length = 2*(join g k).length := by
  let u := f ∘ o
  let slots := fun i => (g i).flatMap (paintSlots u)
  have rearrange : π.flatMap (signed revPort slots) = join slots k := by
    rw [show slots = _ from (rfl : slots = fun i => (g i).flatMap (paintSlots u)),join_slots]
    refine (layout_slots g π u).trans ?_
    have e := congrArg (List.flatMap (paintSlots f)) fixed
    simp only [List.flatMap_map] at e
    exact e
  have serve (i : Nat) (hi : i < k) :
      (∃ pre, slots (i+1) = pre ++ [(i,true)]) ∨
      (∃ tail, join slots i = (i,true)::tail) := by
    obtain ⟨b,he⟩ := service i (List.mem_range.mpr hi)
    change u (tip g (i,b)) = (i,b) at he
    cases b with
    | false =>
      left
      have ne := h.full (i+1) hi
      let q := (g (i+1)).getLast ne
      obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp (show (g (i+1)).getLast? = some q from List.getLast?_eq_some_getLast ne)
      change u (last (g (i+1))) = (i,false) at he
      simp [last,eq] at he
      refine ⟨pre.flatMap (paintSlots u) ++ [u q.1],?_⟩
      simp [slots,eq,paintSlots,he,revPort]
    | true =>
      right
      have ne := h.full i (by omega)
      obtain ⟨q,ts,eq⟩ := List.exists_cons_of_ne_nil ne
      change u (first (g i)) = (i,true) at he
      simp [first,eq] at he
      have aux : ∃ rest, join slots i = slots i ++ rest := by
        cases i with
        | zero => exact ⟨[],by simp [join]⟩
        | succ i => exact ⟨_,rfl⟩
      obtain ⟨r,er⟩ := aux
      rw [er]
      simp [slots,eq,paintSlots,he]
  refine ⟨⟨v,slots,rearrange,serve⟩,?_⟩
  exact (congrArg List.length (join_slots g u k)).trans (slot_length _ _)

private theorem paint_insert (m : Nat → Bool) (x : Tile)
    (a : o (σ x.1) = o x.1) (b : o (σ x.2) = o x.2) :
    (insert m (paint σ x)).map (paint (next o)) =
      (insert (m ∘ σ) x).map (paint (next o)) := by
  have one (i : Nat) : next o (3*i+1) = 0 := by unfold next; split <;> omega
  have two (i : Nat) : next o (3*i+2) = 0 := by unfold next; split <;> omega
  have three (i : Nat) : next o (3*i) = o i + 1 := by
    unfold next
    rw [show 3*i%3 = 0 by omega,show 3*i/3 = i by omega]
    simp
  cases h : m (σ x.1) <;> cases j : m (σ x.2) <;>
    simp [insert,paint,h,j,one,two,three,a,b]

theorem growth_relabel (ts : List Tile) (m : Nat → Bool) (fixed : ConstantOn (ends ts) σ o) :
    ((ts.map (paint σ)).flatMap (insert m)).map (paint (next o)) =
      (ts.flatMap (insert (m ∘ σ))).map (paint (next o)) := by
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    have a := fixed x.1 (List.mem_flatMap.mpr ⟨x,by simp,by simp⟩)
    have b := fixed x.2 (List.mem_flatMap.mpr ⟨x,by simp,by simp⟩)
    have sub : ends ts ⊆ ends (x::ts) := fun _ h => .tail _ (.tail _ h)
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,
      paint_insert m x a b,ih (fun _ hx => fixed _ (sub hx))]

end BurntLimit.Tiles.Orbit
