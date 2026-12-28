import rate.Faces

/-!
Contract exactly the common and reserved bonds. A vertex consists
of the two outside slots of one resulting piece, in physical order.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

def label (ds : Word) (i : Nat) := ds.getD i 0

theorem label_map (ds : Word) : (List.range ds.length).map (label ds) = ds := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem label_find {ds : Word} {x : Int} (m : x ∈ ds) : label ds (ds.idxOf x) = x := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    by_cases h : a = x
    · subst a
      simp [label]
    · have eq : (x ∈ ds) := (List.mem_cons.mp m).resolve_left (Ne.symm h)
      simpa [label,List.idxOf_cons,show (a == x) = false by simpa using h] using ih eq

theorem find_label {ds : Word} {i : Nat} (nd : ds.Nodup) (lt : i < ds.length) :
    ds.idxOf (label ds i) = i := by
  induction ds generalizing i with
  | nil => contradiction
  | cons x ds ih =>
    cases i with
    | zero => simp [label]
    | succ i =>
      have li : i < ds.length := Nat.lt_of_succ_lt_succ lt
      have m : label ds i ∈ ds := by
        simpa only [label_map] using (List.mem_map_of_mem (f := label ds) (List.mem_range.mpr li))
      have neq : x ≠ label ds i := by
        intro e
        exact (List.nodup_cons.mp nd).1 (e.symm ▸ m)
      change (x::ds).idxOf (label ds i) = _
      simp [List.idxOf_cons,show (x == label ds i) = false by simpa using neq,ih (List.nodup_cons.mp nd).2 li]

def vertex (ls : Word) (x : Int) := 2*(ls.idxOf x / 2)

def atVertex (ls : Word) (v : Nat) (x : Int) := decide (vertex ls x = v)

theorem capacity (ls : Word) (nd : ls.Nodup) (v : Nat) :
    (ls.filter (atVertex ls v)).length ≤ 2 := by
  let fs := ls.filter (atVertex ls v)
  have hits (x) (m : x ∈ fs) := (List.mem_filter.mp m).1
  have inv : ((fs.map (fun x => ls.idxOf x)).map (label ls)) = fs := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun x m => label_find (hits x m))).trans (List.map_id _)
  have unique : (fs.map (fun x => ls.idxOf x)).Nodup := by
    have d : ((fs.map (fun x => ls.idxOf x)).map (label ls)).Nodup := inv.symm ▸ nd.filter _
    exact d.of_map _ (fun a b ne eq => ne (by rw [eq]))
  have sub : fs.map (fun x => ls.idxOf x) ⊆ [v,v+1] := by
    intro x m
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    have : 2*(ls.idxOf y / 2) = v := of_decide_eq_true (List.mem_filter.mp h).2
    simp
    omega
  have b := Tiles.Branches.length_le unique sub
  rw [List.length_map] at b
  exact b

def cuts (a : Roster red E h) (t : Trim a) := t.live.flatMap (openings a.out)
def contacts (a : Roster red E h) (t : Trim a) := t.live.flatMap (internal a.out)

def boundary (ps : Chain) := ps.flatMap outside

theorem boundary_perm (ps : Chain) :
    (faces ps.flatten).Perm (labelsOf (ps.flatMap bonds) ++ boundary ps) := by
  induction ps with
  | nil => exact .nil
  | cons w ps ih =>
    rw [List.flatten_cons,show faces (w ++ ps.flatten) = faces w ++ faces ps.flatten from
      List.flatMap_append]
    refine ((face_inventory w).symm.append ih).trans ?_
    apply List.perm_iff_count.mpr
    intro x
    simp only [labelsOf,boundary,List.flatMap_cons,List.map_append,List.count_append]
    omega

/-- The order on the exposed common ends can be chosen from either
side. The vertex numbers are local to the current side. -/
structure Displayed (xs : Word) (t : Trim a) (ds base kept : Edges) where
  pieces : Chain
  flatten : pieces.flatten = xs
  nonempty : ∀ w ∈ pieces, w ≠ []
  inner : (pieces.flatMap bonds).Perm (base ++ both kept)
  distinct : (boundary pieces).Nodup
  cut : (labelsOf (cuts a t) ++ missing xs t ds).Perm (boundary pieces)
  installed : (labelsOf (contacts a t) ++ exposedEnds xs t ds).Perm (boundary pieces)

theorem contract (t : Trim a) (y : Trim b) (v : Valid xs)
    (inv : (bonds xs).Perm (base ++ both F ++ both red)) :
    Nonempty (Displayed xs t y.lost base y.saved) := by
  have supply := y.supply inv
  obtain ⟨ps,flat,ne,inner⟩ := start_pieces (supply.trans List.perm_append_comm)
  have eq := boundary_perm ps
  rw [flat] at eq
  have nd := (List.nodup_append.mp (eq.nodup (distinct_faces v))).2.1
  have used := inner.map (fun x : Int × Int => -x.1)
  have built : (labelsOf (contacts a t) ++ exposedEnds xs t y.lost).Perm (boundary ps) := by
    apply List.perm_iff_count.mpr
    intro x
    have := List.perm_iff_count.mp (eq.symm.trans (inventory t y inv)) x
    have := List.perm_iff_count.mp used x
    rw [contacts,← (made_all _ _).1]
    simp only [Trim.saved,labelsOf,List.map_append,List.count_append] at *
    omega
  refine ⟨ps,flat,ne,inner,nd,?_,built⟩
  have e := row_inventory t
  rw [Trim.saved,(made_all _ _).1] at e
  exact ((e.append_right _).trans (List.Perm.of_eq (List.append_assoc ..))).trans built

end BurntLimit.Rate
