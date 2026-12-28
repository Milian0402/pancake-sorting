import rate.Vertices

/-!
Build the two degree-four graphs on contracted items. An end has
room for its initial cut and either a contact or a future join.
The odd vertices isolate unused natural-number identifiers.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {t : Trim a} {ls ds : Word} {more kept : Edges}

def neighbors (ls : Word) (es : Edges) (v : Nat) :=
  (es.filter (fun e => atVertex ls v (-e.1))).map (fun e => vertex ls e.2)

def reserved (ls ds : Word) (v : Nat) :=
  (List.range ds.length).filter (fun j => atVertex ls v (label ds j))

private theorem count_at (ls : Word) (es : Edges) (v : Nat) :
    (neighbors ls es v).length = ((labelsOf es).filter (atVertex ls v)).length := by
  rw [neighbors,List.length_map,labelsOf,List.filter_map,List.length_map]
  rfl

private theorem reserve_at (ls ds : Word) (v : Nat) :
    (reserved ls ds v).length = (ds.filter (atVertex ls v)).length := by
  calc
    _ = (((List.range ds.length).map (label ds)).filter (atVertex ls v)).length := by
      rw [List.filter_map,List.length_map]
      rfl
    _ = _ := by rw [label_map]

structure Graph (t : Trim a) (ls ds : Word) : Prop where
  clean : ls.Nodup
  cut : ∀ v, (neighbors ls (cuts a t) v).length ≤ 2
  room : ∀ v, (neighbors ls (contacts a t) v).length + (reserved ls ds v).length ≤ 2

theorem graph_of_display (p : Displayed xs t more base kept)
    (ids : ds.Perm (exposedEnds xs t more)) :
    Graph t (boundary p.pieces) ds := by
  let L := boundary p.pieces
  have cap := capacity L p.distinct
  refine ⟨p.distinct,?_,?_⟩
  · intro v
    have le := Nat.le_trans (Nat.le_of_eq (p.cut.filter (atVertex L v)).length_eq) (cap v)
    rw [List.filter_append,List.length_append] at le
    rw [count_at]
    exact Nat.le_trans (Nat.le_add_right _ _) le
  · intro v
    have le := Nat.le_trans (Nat.le_of_eq (((ids.append_left _).trans p.installed).filter
      (atVertex L v)).length_eq) (cap v)
    rw [List.filter_append,List.length_append] at le
    rw [count_at,reserve_at]
    exact le

namespace Graph

def site (ls ds : Word) (j : Nat) :=
  if j < ds.length then vertex ls (label ds j) else 2*j+1

def portsAt (ls ds : Word) (v : Nat) :=
  if v%2 = 0 then reserved ls ds v else [v/2]

def adj (t : Trim a) (ls : Word) (v : Nat) :=
  if v%2 = 0 then neighbors ls (cuts a t) v ++ neighbors ls (contacts a t) v else []

def frame (p : Graph t ls ds) : Frame where
  item := site ls ds
  ports := portsAt ls ds
  base := adj t ls
  incident := by
    intro x
    unfold site portsAt
    split
    · rename_i h
      rw [if_pos (by unfold vertex; omega)]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr h,decide_eq_true rfl⟩
    · rw [if_neg (by omega)]
      exact List.mem_singleton.mpr (by omega)
  slots := by
    intro v
    have := p.room v
    unfold portsAt
    split
    · omega
    · simp
  budget := by
    intro v
    have := p.cut v
    have := p.room v
    unfold adj portsAt
    split
    · rw [List.length_append]
      omega
    · simp

variable (p : Graph t ls ds)

theorem realize {x y : Int} (hit : (x,y) ∈ cuts a t ++ contacts a t) :
    vertex ls y ∈ p.frame.base (vertex ls (-x)) := by
  have inside (es : Edges) (m : (x,y) ∈ es) :
      vertex ls y ∈ neighbors ls es (vertex ls (-x)) :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩,rfl⟩
  change _ ∈ adj _ _ _
  rw [adj,if_pos (by unfold vertex; omega)]
  exact List.mem_append.mpr ((List.mem_append.mp hit).imp (inside _) (inside _))

theorem hop {x y : Int} (hit : bond x y ⊆ cuts a t ++ contacts a t) :
    Route p.frame (vertex ls (-x)) (vertex ls y) 1 [] := by
  have back := p.realize (hit (show (-y,-x) ∈ bond x y from .tail _ (.head _)))
  rw [Int.neg_neg] at back
  exact .old (p.realize (hit (.head _))) back

theorem travel {w : Word} (ne : w ≠ [])
    (op : openings a.out w ⊆ cuts a t) (built : internal a.out w ⊆ contacts a t) :
    Route p.frame (vertex ls (entry a.out w)) (vertex ls (exitSlot a.out w))
      (2*w.length-1) [] := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    rw [openings,List.flatMap_cons] at op
    obtain ⟨first,rest⟩ := List.append_subset.mp op
    have jump := (p.hop (first.trans (List.subset_append_left _ _))).reverse
    cases w with
    | nil => exact jump
    | cons y ys =>
      have ins : internal a.out (x::y::ys) =
          bond (a.out x) (-a.out (-y)) ++ internal a.out (y::ys) := by
        simp [internal,joins]
      rw [ins] at built
      obtain ⟨link,more⟩ := List.append_subset.mp built
      have touch := p.hop (link.trans (List.subset_append_right _ _))
      have tail := ih (by simp) rest more
      rw [show 2*(x::y::ys).length-1 = 1+1+(2*(y::ys).length-1) by simp; omega]
      exact .seq (.seq jump touch) tail

theorem trace {w : Word} (m : w ∈ t.live) :
    Route p.frame (vertex ls (entry a.out w)) (vertex ls (exitSlot a.out w))
      (2*w.length-1) [] :=
  p.travel (t.short w m).1
    (fun _ z => List.mem_flatMap.mpr ⟨_,m,z⟩) (fun _ z => List.mem_flatMap.mpr ⟨_,m,z⟩)

end Graph

end BurntLimit.Rate
