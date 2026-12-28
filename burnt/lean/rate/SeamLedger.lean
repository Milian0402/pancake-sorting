import rate.Travel
import rate.Protected

/-!
Cost and incidence of the physical seams. The scan lists pieces from
bottom to top, hence a seam (x,y) contributes the directed adjacency
(-y,x) and its reverse presentation.
-/
namespace BurntLimit.Rate.Scan
open Centers.Projection Batching Ledger Splices Tally

def bondsAt (es : Links) : Edges :=
  es.flatMap (fun e => bond (-e.2) e.1)

theorem weight (es : Links) : (bondsAt es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (bond (-e.2) e.1 ++ bondsAt es).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

private theorem join_directed (a b : Word) (x y : Int) :
    directed (a ++ x :: y :: b) = directed (a ++ [x]) ++ (x,y) :: directed (y :: b) := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    cases a with
    | nil => rfl
    | cons j a =>
      simp only [List.cons_append,directed] at ih ⊢
      rw [ih]

private theorem last? (w : Word) : w.getLastD 0 = w.getLast?.getD 0 := by
  cases w with
  | nil => rfl
  | cons x xs =>
    rw [List.getLast?_eq_some_getLast (by simp)]
    rfl

private theorem join {a b : Word} (left : a ≠ []) (right : b ≠ []) :
    (bonds (a ++ b)).Perm
      (bonds a ++ bonds b ++ bond (a.getLastD 0) (b.headD 0)) := by
  obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast left)
  generalize a.getLast left = x at eq
  subst a
  cases b with
  | nil => contradiction
  | cons y ys =>
    have e : (xs ++ [x]).getLastD 0 = x := by rw [last?,List.getLast?_append];rfl
    refine (bonds_both _).trans ?_
    rw [List.append_assoc,List.singleton_append,join_directed,e]
    rw [both,List.flatMap_append,List.flatMap_cons]
    refine List.Perm.trans (List.Perm.append (.refl _) List.perm_append_comm) ?_
    rw [← List.append_assoc]
    exact ((bonds_both _).symm.append (bonds_both _).symm).append_right _

private theorem scan_bonds {rs : Chain} (nonempty : ∀ w ∈ rs, w ≠ []) :
    (bonds rs.reverse.flatten).Perm (rs.reverse.flatMap bonds ++ bondsAt (seams rs)) := by
  induction rs with
  | nil => exact .nil
  | cons x rs ih =>
    cases rs with
    | nil => simp [bondsAt,seams]
    | cons y rs =>
      let zs := (y::rs).reverse
      have ne := nonempty y (.tail _ (.head _))
      have tail : zs.flatten = rs.reverse.flatten ++ y := by
        simp [zs,List.flatten_append]
      have prev : zs.flatten ≠ [] := tail.symm ▸
        List.append_ne_nil_of_right_ne_nil _ ne
      have top : zs.flatten.getLastD 0 = y.getLastD 0 := by
        rw [tail]
        rw [last?,last?,List.getLast?_append,List.getLast?_eq_some_getLast ne]
        rfl
      have q := join prev (nonempty x (.head _))
      rw [top] at q
      have old := ih (fun w m => nonempty w (.tail _ m))
      rw [List.reverse_cons,List.flatten_append,List.flatMap_append]
      change (bonds (zs.flatten ++ (x ++ []))).Perm
        (zs.flatMap bonds ++ (bonds x ++ []) ++
          (bond (- -y.getLastD 0) (x.headD 0) ++ bondsAt (seams (y::rs))))
      rw [Int.neg_neg,List.append_nil,List.append_nil]
      refine q.trans ?_
      apply List.perm_iff_count.mpr
      intro e
      have t := List.perm_iff_count.mp old e
      simp only [zs,List.count_append] at t ⊢
      omega

theorem seams_bonds {ps : Chain} (nonempty : ∀ w ∈ ps, w ≠ []) :
    (bonds ps.flatten).Perm (ps.flatMap bonds ++ bondsAt (seams ps.reverse)) := by
  have pm := scan_bonds (rs := ps.reverse)
    (fun w m => nonempty w (List.mem_reverse.mp m))
  rwa [List.reverse_reverse] at pm

private theorem tail_ports (x : Word) (xs : Chain) :
    (ports (seams (x::xs))).Sublist (x.headD 0 :: xs.flatMap (List.reverse ∘ exposed)) := by
  induction xs generalizing x with
  | nil => exact List.nil_sublist _
  | cons y ys ih => exact .cons_cons _ (.cons_cons _ (ih y))

theorem seams_ports {ps : Chain} (p : Pieces ps) :
    (ports (seams ps.reverse)).Nodup := by
  have nd := (List.reverse_perm _).symm.nodup p.nodup
  rw [List.reverse_flatMap] at nd
  apply List.Nodup.sublist _ nd
  cases ps.reverse with
  | nil => exact .slnil
  | cons x xs => exact .cons _ (tail_ports x xs)

end BurntLimit.Rate.Scan
