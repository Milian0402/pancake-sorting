import rate.AtColor

/-!
Split the checkpoint along the other rows in the active class.
The resulting stock depends only on the sheet and selected row.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a} {ds : Word}
    {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

open BandCode Runs
namespace Sheet.Display
variable {s : Sheet l g bounds d c} {p : Display s}
    {fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)}
    {rows : List Row} {done todo : List (List Row)} {q : Point} {bnd : Nat}
    (z : Checkpoint p fixed done (rows::todo) q bnd) {y : Row}

open Register

private theorem combine_pairs {es fs : Edges} (x : Register.Paired es)
    (y : Register.Paired fs) : Register.Paired (es ++ fs) := by
  rw [Register.Paired,List.map_append]
  exact x.append y

private theorem collect_pairs {α : Type} (f : α → Edges) (ok : ∀ a, Register.Paired (f a))
    (xs : List α) : Register.Paired (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact combine_pairs (ok x) ih

private theorem bare_pairs (s : Sheet l g bounds d c) (y : Row) : Register.Paired (bare s y) := by
  have two (a b : Int) : Register.Paired (bond a b) := by
    simp only [Register.Paired,bond,List.map_cons,List.map_nil,Orientation.turn,Int.neg_neg]
    exact .swap _ _ _
  have permanent : Register.Paired (base ++ both kept) :=
    (l.inner.symm.map Orientation.turn).trans ((collect_pairs bonds paired_bonds _).trans l.inner)
  have cut (w : Word) : Register.Paired (openings a.out w) :=
    collect_pairs _ (fun _ => two _ _) _
  have join (w : Word) : Register.Paired (internal a.out w) := by
    rw [← (made_one _ _).1]
    exact collect_pairs PhaseRows.both (fun _ => two _ _) _
  exact combine_pairs (combine_pairs (combine_pairs permanent
    (collect_pairs _ join _)) (collect_pairs _ cut _)) (cut _)

include z in
private theorem selections (my : y ∈ rows) :
    ∃ earlier later : List Row,
      done.flatten.Perm
        (s.retained.filter (fun u => decide (s.color u.2 < s.color y.2)) ++ earlier) ∧
      (rows::todo).flatten.Perm
        (s.retained.filter (fun u => decide (s.color y.2 < s.color u.2)) ++ y::later) := by
  have sorted := p.slice_order
  rw [z.split] at sorted
  obtain ⟨_,rest,before⟩ := List.pairwise_append.mp sorted
  have after := (List.pairwise_cons.mp rest).1
  let lo := fun u : Row => decide (s.color u.2 < s.color y.2)
  let hi := fun u : Row => decide (s.color y.2 < s.color u.2)
  have noHi : done.flatten.filter hi = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w m gt
    obtain ⟨us,mu,mw⟩ := List.mem_flatten.mp m
    exact Nat.not_lt.mpr (before us mu _ (.head _) w mw y my) (of_decide_eq_true gt)
  have noLo : (rows::todo).flatten.filter lo = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w m lt
    apply Nat.not_lt.mpr _ (of_decide_eq_true lt)
    obtain ⟨us,mu,mw⟩ := List.mem_flatten.mp m
    rcases List.mem_cons.mp mu with rfl|later
    · exact Nat.le_of_eq (congrArg BandType.cls ((at_class z).same _ my _ mw))
    · exact after _ later _ my _ mw
  have pm : p.groups.flatten.Perm s.retained := byType_perm p.tag s.retained
  rw [z.split,List.flatten_append] at pm
  have first := pm.filter lo
  have last := pm.filter hi
  rw [List.filter_append,noLo,List.append_nil] at first
  rw [List.filter_append,noHi,List.nil_append] at last
  have left := (List.filter_append_perm lo done.flatten).symm.trans (first.append_right _)
  have right := (List.filter_append_perm hi (rows::todo).flatten).symm.trans (last.append_right _)
  have present : y ∈ (rows::todo).flatten.filter (fun w => !hi w) :=
    List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨rows,.head _,my⟩,by simp [hi]⟩
  obtain ⟨u,v,eq⟩ := List.mem_iff_append.mp present
  rw [eq] at right
  exact ⟨_,u ++ v,left,right.trans ((List.perm_middle).append_left _)⟩

private theorem payload_edges (out : Int → Int) (gs : List (List Row)) :
    built out (payload gs) = Mounting.joins out gs.flatten ∧
    openings out (payload gs).flatten.flatten = Mounting.cuts out gs.flatten := by
  constructor
  · rw [built,payload,Mounting.joins,List.flatMap_map,List.flatMap_map]
    rfl
  · unfold payload Mounting.cuts
    generalize gs.flatten = us
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.map_cons,List.flatten_cons,List.flatten_append,List.map_cons,List.flatMap_cons,← ih]
      exact List.flatMap_append

private theorem bare_count (my : y ∈ rows) (e : Int × Int) :
    (bare s y).count e ≤ (z.pieces.flatMap bonds).count e := by
  obtain ⟨earlier,later,left,right⟩ := selections z my
  have inv := z.stock.trans (z.cuts.append_left _)
  rw [(payload_edges _ _).1,(payload_edges _ _).2] at inv
  have pre := (left.map visit).flatMap_right (internal a.out)
  have post := (right.map visit).flatMap_right (openings a.out)
  rw [List.map_append,List.flatMap_append] at pre post
  rw [List.map_cons,List.flatMap_cons] at post
  have bill := inv.trans ((pre.append_left _).append post)
  rw [List.perm_iff_count.mp bill]
  rw [bare,List.append_assoc _ _ (openings _ _)]
  simp only [List.count_append]
  exact Nat.add_le_add
    (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    (Nat.add_le_add_left (Nat.le_add_right _ _) _)

theorem strip (my : y ∈ rows) :
    ∃ us : Chain, Scan.Pieces us ∧ us.flatten = z.pieces.flatten ∧
      (us.flatMap bonds).Perm (bare s y) ∧ bare s y ⊆ z.pieces.flatMap bonds := by
  have sub := bare_count z my
  have included : Register.Contains z.pieces.flatten (bare s y) :=
    fun e => Nat.le_trans (sub e) (Register.contains_pieces z.pieces e)
  obtain ⟨us,eq,nonempty,stock⟩ := Register.split z.real.valid included (bare_pairs s y)
  refine ⟨us,⟨by rw [eq];exact z.real.valid,nonempty⟩,eq,stock,?_⟩
  intro e m
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m) (sub e))

end Sheet.Display
end Schedule
end BurntLimit.Rate
