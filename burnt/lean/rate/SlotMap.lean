import rate.Supports

/-!
Canonical slot placement. Slot numbers are positions in the list of
physical boundary labels. Slots 2j and 2j+1 belong to the same piece.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {t : Trim a} {ls ds : Word} {more kept : Edges}

namespace Supports
variable {bs : Group} {out : Int → Int} {x y z : Int} {c : Bool} {r : Nat}

structure Pack (out : Int → Int) (bs : Group) (ls : Word) (r : Nat) : Prop where
  clean : (stock out bs).Nodup
  inside : stock out bs ⊆ ls
  short : ∀ b ∈ bs, b.flatten.length ≤ r

namespace Pack

def number (ls : Word) (x : Int) := ls.idxOf x

def onBlock (out : Int → Int) (ls : Word) (bs : Group) (j : Nat) :=
  if h : j < bs.length then (slotsOf out bs[j]).map (number ls) else []

def physical (j : Nat) := 2*(j/2)

def relate (ls : Word) (out : Int → Int) (bs : Group) (c : Bool) (u v : Nat) :=
  ∃ x y : Int, (-x,y) ∈ allEdges out c bs ∧ u = number ls x ∧ v = number ls y

open scoped Classical

noncomputable def mate (ls : Word) (out : Int → Int) (bs : Group) (c : Bool) (u : Nat) : Option Nat :=
  if q : ∃ v, relate ls out bs c u v then some (Classical.choose q) else none

variable (p : Pack out bs ls r)
include p

theorem assigned (m : (-x,y) ∈ allEdges out c bs) :
    label ls (number ls x) = x ∧ label ls (number ls y) = y := by
  obtain ⟨b,h,u⟩ := List.mem_flatMap.mp m
  have hits := present u
  exact ⟨label_find (p.inside (List.mem_flatMap.mpr ⟨_,h,hits.1⟩)),
    label_find (p.inside (List.mem_flatMap.mpr ⟨_,h,hits.2⟩))⟩

theorem mate_spec {u v : Nat} : mate ls out bs c u = some v ↔ relate ls out bs c u v := by
  unfold mate
  split
  · rename_i h
    have old := Classical.choose_spec h
    constructor
    · intro e; exact Option.some.inj e ▸ old
    · rintro ⟨x,y,m,rfl,rfl⟩
      obtain ⟨i,j,n,eq,hi⟩ := old
      have same := congrArg (label ls) eq
      rw [(p.assigned m).1,(p.assigned n).1] at same
      subst i
      rw [hi,unique (labels_unique p.clean c) m n]
  · rename_i no
    exact ⟨by simp,fun m => False.elim (no ⟨_,m⟩)⟩

theorem on_subset {j : Nat} (lt : j < bs.length) : slotsOf out bs[j] ⊆ ls :=
  fun _ m => p.inside (List.mem_flatMap.mpr ⟨_,List.getElem_mem lt,m⟩)

theorem once (j : Nat) : (onBlock out ls bs j).Nodup := by
  rw [onBlock]
  split
  · rename_i lt
    have eq : ((slotsOf out bs[j]).map (number ls)).map (label ls) = slotsOf out bs[j] := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id)
        (fun x m => label_find (p.on_subset lt m))).trans (List.map_id _)
    have nd : (slotsOf out bs[j]).Nodup := (List.pairwise_flatMap.mp p.clean).1 _
      (List.getElem_mem lt)
    have final := (List.Perm.of_eq eq.symm).nodup nd
    exact final.of_map _ (fun a b ne eq => ne (by rw [eq]))
  · exact .nil

noncomputable def model (p : Pack out bs ls r) : Slots bs.length r where
  item := physical
  ends v := if v%2 = 0 then [v,v+1] else []
  positions v := by split <;> simp
  atItem x v := by
    unfold physical
    split <;> simp <;> omega
  block u := owner out bs (label ls u)
  used := onBlock out ls bs
  once := p.once
  size := by
    intro j
    rw [onBlock]
    split
    · rename_i h
      rw [List.length_map,slotsOf,labelsOf,List.length_map,opened_size]
      exact Nat.mul_le_mul_left _ (p.short _ (List.getElem_mem h))
    · exact Nat.zero_le _
  localSlot := by
    intro j u m
    rw [onBlock] at m
    split at m
    · rename_i lt
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      rw [number,label_find (p.on_subset lt h)]
      exact located p.clean lt h
    · contradiction
  mate := mate ls out bs
  paired := by
    intro c u v m
    obtain ⟨x,y,h,rfl,rfl⟩ := p.mate_spec.mp m
    obtain ⟨ix,iy⟩ := p.assigned h
    obtain ⟨lt,mx,e⟩ := location p.clean h
    rw [ix,iy]
    refine ⟨p.mate_spec.mpr ⟨y,x,flip_edge h,rfl,rfl⟩,?_,lt,?_,e⟩
    · intro same
      exact different (labels_unique p.clean c) h (ix.symm.trans ((congrArg (label ls) same).trans iy))
    · rw [onBlock,dif_pos lt]
      exact List.mem_map_of_mem mx

end Pack
end Supports

end BurntLimit.Rate
