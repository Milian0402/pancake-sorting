import rate.Layers

/-!
The directed cuts determine both names in a layer. Retain the first
label from each opening, then the first visit of each row. Neither
selection can introduce a repeated label.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching

private theorem recover {α : Type} [Inhabited α] (ls : List α) (f : α → Int)
    (nd : (ls.map f).Nodup) : ∃ read : Int → α, ∀ i ∈ ls, read (f i) = i := by
  induction ls with
  | nil => exact ⟨fun _ => default,by simp⟩
  | cons i ls ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨old,ok⟩ := ih tail
    refine ⟨fun z => if z = f i then i else old z,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · simp
    · have ne : f x ≠ f i := fun e => fresh (List.mem_map.mpr ⟨x,m,e⟩)
      exact (if_neg ne).trans (ok _ m)

private theorem outputs (out : Int → Int) (ws : List Word) :
    (ws.flatten.map (fun x => -out x)).Sublist (labelsOf (ws.flatMap (openings out))) := by
  have one (w : Word) :
      (w.map (fun x => -out x)).Sublist (labelsOf (openings out w)) := by
    induction w with
    | nil => exact .slnil
    | cons x w ih => exact .cons_cons _ (.cons _ ih)
  induction ws with
  | nil => exact .slnil
  | cons w ws ih =>
    rw [List.flatten_cons,List.map_append,List.flatMap_cons,labelsOf,List.map_append]
    exact (one w).append ih

private theorem starts (ids : List Nat) (row : Nat → Word)
    (ne : ∀ i ∈ ids, row i ≠ []) :
    (ids.map (fun i => (row i).headD 0)).Sublist (ids.map row).flatten := by
  induction ids with
  | nil => exact .slnil
  | cons i ids ih =>
    specialize ih (fun j m => ne j (.tail _ m))
    rw [List.map_cons,List.map_cons,List.flatten_cons]
    cases e : row i with
    | nil => exact False.elim (ne i (.head _) e)
    | cons h t => exact .cons_cons _ (List.sublist_append_of_sublist_right ih)

theorem identifiers {ids : List Nat} {row : Nat → Word} {out : Int → Int} {width : Nat}
    (_once : ids.Nodup) (rows : ∀ i ∈ ids, row i ≠ [] ∧ (row i).length = width)
    (nd : (labelsOf ((ids.map row).flatMap (openings out))).Nodup) :
    ∃ owner : Int → Nat, ∃ cutID : Int → Int,
      (∀ i ∈ ids, (row i).length = width ∧ ∃ h t, row i = h::t ∧ owner h = i) ∧
      (∀ x ∈ ids, ∀ i ∈ row x, cutID (-out i) = i) := by
  have distinct := (outputs _ _).nodup nd
  have visits : (ids.map row).flatten.Nodup := distinct.of_map _ (fun _ _ ne eq => ne (by rw [eq]))
  have heads := (starts ids row (fun i m => (rows i m).1)).nodup visits
  obtain ⟨owner,ho⟩ := recover _ _ heads
  obtain ⟨cutID,hc⟩ := recover _ _ distinct
  refine ⟨owner,cutID,?_,?_⟩
  · intro i m
    refine ⟨(rows i m).2,?_⟩
    have e := ho i m
    cases h : row i with
    | nil => exact False.elim ((rows i m).1 h)
    | cons x xs => exact ⟨x,xs,rfl,by rw [h] at e; exact e⟩
  · intro x m i mi
    exact hc i (List.mem_flatten.mpr ⟨row x,List.mem_map_of_mem m,mi⟩)

end BurntLimit.Rate.Register
