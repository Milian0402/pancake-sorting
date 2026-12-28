import rate.Frame

/-!
Turn undirected common joins into row arrows. Each coordinate may
read a join in either direction. The original pair is recovered
from the occurrence of its sending slot in the common history.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {t : Trim a} {ls ds : Word} {more kept : Edges}

namespace Arrows

abbrev Edge := Nat × Nat
variable {hs : History} {e : Edge}

def chosen (s : Nat → Bool) (b : Bool) (e : Edge) :=
  if s e.1 = b then e.1 else e.2

theorem member (s : Nat → Bool) (b : Bool) (m : e ∈ hs) :
    chosen s b e ∈ ends hs := by
  induction hs with
  | nil => contradiction
  | cons p ps ih =>
    rw [ends]
    rcases List.mem_cons.mp m with rfl|u
    · unfold chosen; split <;> simp
    · exact .tail _ (.tail _ (ih u))

theorem fresh (s : Nat → Bool) (b : Bool) (nd : (ends hs).Nodup) :
    (hs.map (chosen s b)).Nodup := by
  induction hs with
  | nil => exact .nil
  | cons p ps ih =>
    simp only [ends,List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd.2.2⟩
    intro m
    obtain ⟨e,he,h⟩ := List.mem_map.mp m
    have old := member s b he
    rw [h] at old
    unfold chosen at old
    split at old
    · exact nd.1 (.tail _ old)
    · exact nd.2.1 old

def original (hs : History) (x : Nat) : Edge :=
  hs.getD ( (ends hs).idxOf x / 2) (0,0)

theorem restore (s : Nat → Bool) (b : Bool) (nd : (ends hs).Nodup) (m : e ∈ hs) :
    original hs (chosen s b e) = e := by
  induction hs with
  | nil => contradiction
  | cons p ps ih =>
    simp only [ends,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|u
    · have ne : (e.1 == e.2) = false :=
        beq_eq_false_iff_ne.mpr (fun z => nd.1 (List.mem_cons.mpr (.inl z)))
      unfold original chosen
      split <;> simp [ends,List.idxOf_cons,ne]
    · have old := member s b u
      have n1 : (p.1 == chosen s b e) = false :=
        beq_eq_false_iff_ne.mpr (fun z => nd.1 (.tail _ (z.symm ▸ old)))
      have n2 : (p.2 == chosen s b e) = false :=
        beq_eq_false_iff_ne.mpr (fun z => nd.2.1 (z.symm ▸ old))
      have eq (k : Nat) : (k+1+1)/2 = k/2+1 := by omega
      simpa only [original,ends,List.idxOf_cons,n1,n2,cond_false,eq,List.getD_cons_succ] using
        ih nd.2.2 u

def row (t : Trim a) (j : Nat) := t.live.getD j []

theorem directory (t : Trim a) : (List.range t.live.length).map (row t) = t.live := by
  apply List.ext_getElem (by simp)
  intro j hj lt
  simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]

def endAt (out : Int → Int) (b : Bool) := if b then exitSlot out else entry out

def Has (t : Trim a) (ds : Word) (x : Nat) (b : Bool) :=
  x < ds.length ∧ label ds x ∈ t.live.map (endAt a.out b)

def index (t : Trim a) (ds : Word) (b : Bool) (x : Nat) :=
  (t.live.map (endAt a.out b)).idxOf (label ds x)

theorem locate {x : Nat} {b : Bool} (p : Has t ds x b) :
    index t ds b x < t.live.length ∧
    endAt a.out b (row t (index t ds b x)) = label ds x := by
  have h := List.idxOf_lt_length_iff.mpr p.2
  rw [List.length_map] at h
  refine ⟨h,?_⟩
  have eq := label_find p.2
  change label _ (index t ds b x) = _ at eq
  have lt : index t ds b x < t.live.length := h
  simpa [label,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem lt,row] using eq

variable {s : Nat → Bool}

structure Supported (t : Trim a) (ds : Word) (s : Nat → Bool) (hs : History) : Prop where
  clean : ds.Nodup
  unique : (ends hs).Nodup
  opposite : ∀ e ∈ hs, s e.2 = !s e.1
  occupied : ∀ x ∈ ends hs, Has t ds x (s x)

def side (t : Trim a) (ds : Word) (s : Nat → Bool) (b : Bool) (e : Edge) :=
  index t ds b (chosen s b e)

def wire (t : Trim a) (ds : Word) (s : Nat → Bool) (e : Edge) : Edge :=
  (side t ds s true e,side t ds s false e)

def readBack (t : Trim a) (ds : Word) (b : Bool) (j : Nat) :=
  ds.idxOf (endAt a.out b (row t j))

namespace Supported
variable (p : Supported t ds s hs)
include p

theorem hit (m : e ∈ hs) (b : Bool) : Has t ds (chosen s b e) b := by
  have eq : s (chosen s b e) = b := by
    unfold chosen
    split
    · assumption
    · rw [p.opposite e m]; cases b <;> cases u : s e.1 <;> simp_all
  have h := p.occupied _ (member s b m)
  rw [eq] at h
  exact h

theorem read (m : e ∈ hs) (b : Bool) :
    readBack t ds b (side t ds s b e) = chosen s b e := by
  rw [readBack,side,(locate (p.hit m b)).2]
  exact find_label p.clean (p.hit m b).1

theorem once (b : Bool) : (hs.map (side t ds s b)).Nodup := by
  have eq : (hs.map (side t ds s b)).map (readBack t ds b) = hs.map (chosen s b) := by
    rw [List.map_map]
    exact List.map_congr_left (fun _ m => p.read m b)
  have nd := fresh s b p.unique
  rw [← eq] at nd
  exact nd.of_map _ (fun _ _ ne eq => ne (by rw [eq]))

theorem in_rows (b : Bool) : hs.map (side t ds s b) ⊆ List.range t.live.length := by
  intro j hj
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hj
  exact List.mem_range.mpr (locate (p.hit m b)).1

theorem identify (m : e ∈ hs) :
    original hs (readBack t ds true (wire t ds s e).1) = e := by
  rw [wire,p.read m true]
  exact restore s true p.unique m

omit p in
private theorem seam_eq {r w : Word} (out : Int → Int) (hr : r ≠ []) (hw : w ≠ []) :
    seam out r w = bond (-exitSlot out r) (entry out w) := by
  cases r with
  | nil => contradiction
  | cons x r =>
    cases w with
    | nil => contradiction
    | cons y w =>
      simp [seam,exitSlot,entry,List.getLastD,List.getLast?_eq_some_getLast hr]

omit p in
theorem row_mem {j : Nat} (h : j < t.live.length) : row t j ∈ t.live := by
  simpa only [directory] using (List.mem_map_of_mem (f := row t) (List.mem_range.mpr h))

theorem seams (m : e ∈ hs) :
    (seam a.out (row t (wire t ds s e).1) (row t (wire t ds s e).2)).Perm
      (PhaseRows.both (-label ds e.1,label ds e.2)) := by
  obtain ⟨l,x⟩ := locate (p.hit m true)
  obtain ⟨r,y⟩ := locate (p.hit m false)
  change exitSlot a.out (row t (wire t ds s e).1) = _ at x
  change entry a.out (row t (wire t ds s e).2) = _ at y
  change (wire t ds s e).1 < t.live.length at l
  change (wire t ds s e).2 < t.live.length at r
  rw [seam_eq a.out (t.short _ (row_mem l)).1 (t.short _ (row_mem r)).1,x,y]
  cases q : s e.1
  · simp [chosen,q,PhaseRows.both,bond]
    exact .swap _ _ _
  · simp [chosen,q,PhaseRows.both]

theorem across (g : Graph t ls ds) (m : e ∈ hs) :
    Route g.frame (vertex ls (exitSlot a.out (row t (wire t ds s e).1)))
      (vertex ls (entry a.out (row t (wire t ds s e).2))) 1 [e] := by
  have x := (locate (p.hit m true)).2
  have y := (locate (p.hit m false)).2
  change exitSlot a.out (row t (wire t ds s e).1) = _ at x
  change entry a.out (row t (wire t ds s e).2) = _ at y
  rw [x,y]
  have ok (b : Bool) : vertex ls (label ds (chosen s b e)) = g.frame.item (chosen s b e) := by
    change _ = Graph.site _ _ _
    rw [Graph.site,if_pos (p.hit m b).1]
  rw [ok,ok]
  cases q : s e.1
  · simp only [chosen,q,Bool.false_eq_true,if_false,if_true]
    exact .backward _ _
  · simp only [chosen,q,Bool.true_eq_false,if_false,if_true]
    exact .added _ _

def matching (g : Graph t ls ds) (p : Supported t ds s hs) :
    t.Matching (connections (label ds) hs) g.frame hs where
  ids := List.range t.live.length
  row := row t
  table := List.Perm.of_eq (directory t)
  unique := List.nodup_range
  arcs := hs.map (wire t ds s)
  outgoing := by rw [List.map_map]; exact p.once true
  incoming := by rw [List.map_map]; exact p.once false
  sends := by rw [List.map_map]; exact p.in_rows true
  receives := by rw [List.map_map]; exact p.in_rows false
  seams := by
    rw [connections,both,List.flatMap_map,List.flatMap_map]
    have swap {α β : Type} (l : List α) (f g : α → List β)
        (eq : ∀ x ∈ l, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
      induction l with
      | nil => exact .nil
      | cons x l ih =>
        rw [List.flatMap_cons,List.flatMap_cons]
        exact (eq x (.head _)).append (ih (fun _ m => eq _ (.tail _ m)))
    exact swap _ _ _ (fun _ m => p.seams m)
  source j := vertex ls (entry a.out (row t j))
  target j := vertex ls (exitSlot a.out (row t j))
  trace j hj := g.trace (row_mem (List.mem_range.mp hj))
  tag z := original hs (readBack t ds true z.1)
  names := by
    rw [List.map_map]
    exact List.Perm.of_eq ((List.map_congr_left (g := id)
      (fun _ m => p.identify m)).trans (List.map_id _))
  travel := by
    intro z mz
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp mz
    rw [p.identify m]
    exact p.across g m

end Supported
end Arrows

end BurntLimit.Rate
