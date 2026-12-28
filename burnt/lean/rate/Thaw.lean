import rate.SmallSeams
import rate.FrozenPieces

/-!
Glue a chosen sublist of physical seams, then release the bonds
again after a packet. Keep the scan credit for both the surviving
seams and the bonds released by the split.
-/
namespace BurntLimit.Rate.Scan
open Centers.Projection Batching Ledger Splices Tally

private theorem unique {es : Links} (nd : (ports es).Nodup) : es.Nodup := by
  have sub (ls : Links) : (ls.map Prod.fst).Sublist (ports ls) := by
    induction ls with
    | nil => exact .slnil
    | cons e ls ih =>
      obtain ⟨x,y⟩ := e
      exact .cons_cons _ (.cons _ ih)
  exact ((sub _).nodup nd).of_map _ (fun _ _ ne eq => ne (by rw [eq]))

theorem fused_inventory {ps : Chain} {es : Links} (p : Pieces ps)
    (sub : es.Sublist (seams ps.reverse)) :
    ((Freezing.fuse es ps).flatMap bonds).Perm (ps.flatMap bonds ++ bondsAt es) := by
  obtain ⟨eq,ok,left⟩ := Freezing.fuse_spec es p
  have nd := unique (seams_ports p)
  have link : (seams ps.reverse).Perm (es ++ seams (Freezing.fuse es ps).reverse) := by
    rw [left]
    simpa only [decide_not] using remove_reserved nd (sub.nodup nd) sub.subset
  have credit := link.flatMap_right (fun e => bond (-e.2) e.1)
  rw [List.flatMap_append] at credit
  have old := (seams_bonds p.nonempty).trans (credit.append_left _)
  have after := seams_bonds ok.nonempty
  rw [eq] at after
  rw [← List.append_assoc] at old
  exact (List.perm_append_right_iff _).mp (after.symm.trans old)

private theorem endpoints (es : Links) : (labelsOf (bondsAt es)).Perm (ports es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    change (- -y :: - -x :: labelsOf (bondsAt es)).Perm (x :: y :: ports es)
    rw [Int.neg_neg,Int.neg_neg]
    exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ ih))

theorem clear_seed {ps : Chain} {es : Links} {stock : Edges} (p : Pieces ps)
    (inv : (ps.flatMap bonds).Perm (stock ++ bondsAt es)) :
    (ps.flatMap exposed ++ ports es).Nodup := by
  have same : boundary ps = ps.flatMap exposed := by
    rw [boundary,List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro w m
    cases w with
    | nil => exact False.elim (p.nonempty _ m rfl)
    | cons => rfl
  have inside : (labelsOf (ps.flatMap bonds)).Perm (labelsOf stock ++ ports es) := by
    refine (inv.map (fun e => -e.1)).trans ?_
    rw [List.map_append]
    exact (endpoints _).append_left _
  have unique := (boundary_perm ps).nodup (distinct_faces p.valid)
  have next := (inside.append_right (boundary ps)).nodup unique
  rw [same,List.append_assoc] at next
  exact List.perm_append_comm.nodup (List.nodup_append.mp next).2.1

private theorem paired {ps : Chain} {es : Links} {stock : Edges}
    (inv : (ps.flatMap bonds).Perm (stock ++ bondsAt es)) :
    Register.Paired stock := by
  have all (qs : Chain) : Register.Paired (qs.flatMap bonds) := by
    induction qs with
    | nil => exact .nil
    | cons q qs ih =>
      rw [Register.Paired,List.flatMap_cons,List.map_append]
      exact (Register.paired_bonds q).append ih
  have seed (ls : Links) : Register.Paired (bondsAt ls) := by
    induction ls with
    | nil => exact .nil
    | cons e ls ih =>
      change Register.Paired (bond (-e.2) e.1 ++ bondsAt ls)
      rw [Register.Paired,List.map_append]
      refine List.Perm.append ?_ ih
      simp only [bond,List.map_cons,List.map_nil,Orientation.turn,Int.neg_neg]
      exact .swap _ _ _
  have pm := (inv.symm.map Orientation.turn).trans ((all ps).trans inv)
  rw [List.map_append] at pm
  exact (List.perm_append_right_iff _).mp
    (pm.trans ((List.Perm.refl _).append (seed es).symm))

theorem thaw {ps : Chain} {es gs : Links} {stock : Edges} {F : Ground} {g k : Nat}
    (p : Pieces ps) (inv : (ps.flatMap bonds).Perm (stock ++ bondsAt es))
    (sub : gs.Sublist (seams ps.reverse)) (cost : (seams ps.reverse).length < gs.length + k)
    (safe : F.Safe g (gs ++ es)) :
    ∃ qs : Chain, Pieces qs ∧ qs.flatten = ps.flatten ∧ (qs.flatMap bonds).Perm stock ∧
      ∃ good : Links, good.Sublist (seams qs.reverse) ∧
        (seams qs.reverse).length ≤ good.length + k ∧ (ports good).Nodup ∧ F.Safe g good := by
  have stockOK : Register.Contains ps.flatten stock := by
    intro e
    apply Nat.le_trans _ (Register.contains_pieces ps e)
    rw [List.perm_iff_count.mp inv,List.count_append]
    exact Nat.le_add_right _ _
  obtain ⟨qs,eq,nonempty,kept⟩ := Register.split p.valid stockOK (paired inv)
  have q : Pieces qs := ⟨by rw [eq]; exact p.valid,nonempty⟩
  have old := (seams_bonds p.nonempty).trans (inv.append_right _)
  have new := (seams_bonds nonempty).trans (kept.append_right _)
  rw [eq] at new
  rw [List.append_assoc] at old
  have inventory : (bondsAt (seams qs.reverse)).Perm (bondsAt (seams ps.reverse ++ es)) := by
    have split := (List.perm_append_left_iff _).mp (new.symm.trans old)
    unfold bondsAt
    rw [List.flatMap_append]
    exact split.trans List.perm_append_comm
  have len := inventory.length_eq
  rw [weight,weight,List.length_append] at len
  have count := List.Perm.countP_eq (credit (gs ++ es)) inventory
  unfold bondsAt at count
  rw [credit_weight,credit_weight] at count
  have hit := matched (sub.append (List.Sublist.refl es))
  rw [List.length_append] at hit
  have nd := seams_ports q
  refine ⟨qs,q,eq,kept,_,List.filter_sublist,?_,select_ports nd _,survive safe nd⟩
  rw [← List.countP_eq_length_filter]
  omega

end BurntLimit.Rate.Scan
