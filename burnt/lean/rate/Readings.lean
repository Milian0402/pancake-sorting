import rate.Arrows

/-!
Group the actual timed visits by their key and two clock readings.
The two columns for a cell use exactly the same physical end names.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace Readings
open Clocks

abbrev Cell := Nat × Balance.Key × Nat
abbrev Tokens := List (Nat × Visit)
def row (K j : Nat) (k : Balance.Key) : List Cell :=
  (List.range K).map (fun i => (j,k,i))

def grid (J K : Nat) (keys : List Balance.Key) : List Cell :=
  (List.range J).flatMap (fun j => keys.flatMap (row (J+K) j))

def address (s : Balance.Side) (c : Cell) : Address := ⟨s,c.2.1,c.2.2,c.1⟩

theorem member {c : Cell} {J K : Nat} {keys : List Balance.Key} :
    c ∈ grid J K keys ↔ c.1 < J ∧ c.2.1 ∈ keys ∧ c.2.2 < J+K := by
  obtain ⟨j,k,i⟩ := c
  constructor
  · intro m
    obtain ⟨x,hx,t⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,u⟩ := List.mem_flatMap.mp t
    obtain ⟨z,hz,e⟩ := List.mem_map.mp u
    obtain ⟨rfl,rfl,rfl⟩ : x = j ∧ y = k ∧ z = i := by simpa only [Prod.mk.injEq] using e
    exact ⟨List.mem_range.mp hx,hy,List.mem_range.mp hz⟩
  · rintro ⟨a,b,c⟩
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr a,List.mem_flatMap.mpr
      ⟨k,b,List.mem_map.mpr ⟨i,List.mem_range.mpr c,rfl⟩⟩⟩

theorem unique (J K : Nat) {keys : List Balance.Key} (nd : keys.Nodup) :
    (grid J K keys).Nodup := by
  unfold grid
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro k _
      exact List.pairwise_map.mpr (List.nodup_range.imp (by simp))
    · apply List.Pairwise.imp _ nd
      intro k p ne
      intro u hu v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact fun e => ne (Prod.mk.inj (Prod.mk.inj e).2).1
  · apply List.Pairwise.imp _ List.nodup_range
    intro j i ne
    intro u hu v hv
    obtain ⟨_,_,a⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,b⟩ := List.mem_flatMap.mp hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp b
    exact fun e => ne (Prod.mk.inj e).1

theorem board_perm (J K : Nat) (keys : List Balance.Key) :
    (board J K keys).Perm ((grid J K keys).flatMap
      (fun c => [address .P c,address .Q c])) := by
  have pair (cs : List Cell) : (cs.map (address .P) ++ cs.map (address .Q)).Perm
      (cs.flatMap (fun c => [address .P c,address .Q c])) := by
    induction cs with
    | nil => exact .nil
    | cons c cs ih =>
      rw [List.map_cons,List.map_cons,List.cons_append,List.flatMap_cons]
      exact List.Perm.cons _ (List.perm_middle.trans (ih.cons _))
  have side (s : Balance.Side) (j : Nat) :
      keys.flatMap (line J K j s) = (keys.flatMap (row (J+K) j)).map (address s) := by
    simp [List.map_flatMap,row,List.map_map,Function.comp_def,address]
    rfl
  unfold board grid
  rw [List.flatMap_assoc]
  generalize List.range J = js
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    rw [List.flatMap_cons,List.flatMap_cons,side,side]
    exact (pair _).append ih

def tick (v : State) (r : Visit) : Cell :=
  (v r.target,(r.timed.slot.early,r.timed.slot.q.win),v r.input+r.timed.shift)

def bin (v : State) (ts : Tokens) (c : Cell) :=
  (ts.filter (fun p => tick v p.2 == c)).map Prod.fst

theorem raw_eq (s : Balance.Side) (v : State) (r : Visit) (c : Cell) :
    Clocks.eval (address s c) r v =
      if tick v r = c then Pairing.sign (match s with
        | .P => r.timed.slot.p | .Q => r.timed.slot.q.dir) else 0 := by
  obtain ⟨j,⟨b,w⟩,i⟩ := c
  cases s <;> simp [Clocks.eval,raw,Balance.read,tick,address,Pairing.sign,Balance.sign] <;> grind

variable {v : State} {ts : Tokens} {cs : List Cell}

theorem mem_bin {x : Nat} {c : Cell} :
    x ∈ bin v ts c ↔ ∃ r : Visit, (x,r) ∈ ts ∧ tick v r = c := by
  constructor
  · intro h
    obtain ⟨⟨j,r⟩,m,rfl⟩ := List.mem_map.mp h
    exact ⟨r,(List.mem_filter.mp m).1,beq_iff_eq.mp (List.mem_filter.mp m).2⟩
  · rintro ⟨r,m,e⟩
    exact List.mem_map.mpr ⟨(x,r),List.mem_filter.mpr ⟨m,beq_iff_eq.mpr e⟩,rfl⟩

theorem once (nd : (ts.map Prod.fst).Nodup) (dc : cs.Nodup) :
    (cs.map (bin v ts)).flatten.Nodup := by
  have inj (s r : Visit) (x : Nat) (m : (x,s) ∈ ts) (n : (x,r) ∈ ts) : s = r := by
    induction ts with
    | nil => contradiction
    | cons p ps ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp m with e|m1 <;> rcases List.mem_cons.mp n with f|n1
      · exact (Prod.mk.inj (e.trans f.symm)).2
      · subst p; exact False.elim (nd.1 (List.mem_map.mpr ⟨_,n1,rfl⟩))
      · subst p; exact False.elim (nd.1 (List.mem_map.mpr ⟨_,m1,rfl⟩))
      · exact ih nd.2 m1 n1
  change (cs.flatMap (bin v ts)).Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun _ _ => (List.filter_sublist.map _).nodup nd
  · apply List.Pairwise.imp _ dc
    intro c d ne x hx y hy eq
    subst y
    obtain ⟨s,m,rfl⟩ := mem_bin.mp hx
    obtain ⟨r,n,rfl⟩ := mem_bin.mp hy
    exact ne (congrArg (tick v) (inj s r _ m n))

def Signs (ts : Tokens) (r : Roles) : Prop :=
  ∀ x z, (x,z) ∈ ts → r x = (z.timed.slot.p,z.timed.slot.q.dir)

private theorem active (es : List End) (v : State) (a : Address) :
    total es (fun e => e.value a v) =
    total (es.filterMap (fun e => e.role v)) (fun r => Clocks.eval a r v) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : e.role v <;> simp [total,End.value,h] at ih ⊢ <;> omega

private theorem score {r : Roles} (agree : Signs ts r) (s : Balance.Side) (c : Cell) :
    total (ts.map Prod.snd) (fun z => Clocks.eval (address s c) z v) =
    total (bin v ts c) (fun x => Pairing.sign (match s with
      | .P => (r x).1 | .Q => (r x).2)) := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,z⟩ := p
    have e := agree x z (.head _)
    specialize ih (fun _ _ m => agree _ _ (.tail _ m))
    by_cases h : tick v z = c
    · simp [total,bin,h,e,raw_eq] at ih ⊢
      exact ih
    · simp [total,bin,h,show (tick v z == c) = false by simpa using h,raw_eq] at ih ⊢
      exact ih

theorem totals {r : Roles} (agree : Signs ts r) (ws : List Wheel) (es : List End)
    (J K i : Nat) (keys : List Balance.Key)
    (visits : ts.map Prod.snd = es.filterMap (fun e => e.role (atTrial ws i))) :
    (((board J K keys).map (scale ws es)).map (fun c => signal c i)).Perm
      (coordinates r ((grid J K keys).map (bin (atTrial ws i) ts))) := by
  let f := fun a => signal (scale ws es a) i
  have one (s : Balance.Side) (c : Cell) :
      f (address s c) = total (bin (atTrial ws i) ts c)
        (fun x => Pairing.sign (match s with | .P => (r x).1 | .Q => (r x).2)) := by
    refine Eq.trans ?_ (score agree s c)
    rw [visits,← active]
    simp only [f,signal,total,scale,List.map_map,Function.comp_def,indexed,End.atCell]
  rw [List.map_map]
  refine ((board_perm J K keys).map f).trans ?_
  rw [List.map_flatMap,coordinates,List.flatMap_map]
  simp only [List.map_cons,List.map_nil,one]
  exact List.Perm.refl _

end Readings

end BurntLimit.Rate
