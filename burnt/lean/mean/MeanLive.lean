import mean.MeanEnum
import mean.MeanBudget

/-! Relate the physical windows to the board, charging each list of
names at most once for each direction of traversal. -/
namespace BurntMean

theorem mass_encode {α β : Type} {xs : List α} {ys : List β} {f : α → Nat} {g : β → Nat}
    (R : α → β → Prop) (nd : xs.Nodup)
    (total : ∀ x ∈ xs, ∃ y ∈ ys, R x y ∧ f x ≤ g y)
    (unique : ∀ x ∈ xs, ∀ z ∈ xs, ∀ y, R x y → R z y → x = z) :
    mass xs f ≤ mass ys g := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨y,mem,wit,pay⟩ := total x (.head _)
    obtain ⟨p,q,rfl⟩ := List.append_of_mem mem
    have rest : ∀ z ∈ xs, ∃ u ∈ p ++ q, R z u ∧ f z ≤ g u := by
      intro z hz
      obtain ⟨u,hu,claim,small⟩ := total _ (.tail _ hz)
      refine ⟨u,?_,claim,small⟩
      rw [List.mem_append,List.mem_cons] at hu
      rcases hu with h|rfl|h
      · exact List.mem_append.mpr (.inl h)
      · exact False.elim (fresh ((unique z (.tail _ hz) x (.head _) u claim wit) ▸ hz))
      · exact List.mem_append.mpr (.inr h)
    have bound := ih tail rest (fun _ h _ j => unique _ (.tail _ h) _ (.tail _ j))
    simp only [mass_append, mass_cons] at bound ⊢
    omega

namespace Named
open Coins Names Gaps

variable {t k a s l j n d : Nat} {z : State}

def Covered (t k : Nat) (z : State) : Prop :=
  ∀ u, Window z.word k u → ∃ xs ∈ z.board.ordinary k, xs ∈ Gaps.draws (t-1) k ∧
    positions z.order xs = u.map Prod.fst

private theorem payment {u : Row} (valid : Valid t z) (row : Window z.word k u) (d : Nat) :
    blocked t d u - 1 ≤ gapCost (t-1) d (u.map Prod.fst) := by
  have nd := row.fresh.filter (fun x => decide (Bad t d (u.map Prod.fst) x))
  have cmp : ineligible t d (u.map Prod.fst) ≤ ineligible (t-1) d (u.map Prod.fst) := by
    unfold ineligible
    suffices h : (u.map Prod.fst).filter (fun x => decide (Bad t d (u.map Prod.fst) x)) ⊆
        (u.map Prod.fst).filter (fun x => decide (Bad (t-1) d (u.map Prod.fst) x)) by
      simpa only [mass_const,Nat.mul_one] using mass_subset nd h (fun _ => 1)
    intro i hi
    obtain ⟨m,h⟩ := List.mem_filter.mp hi
    refine List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩
    rcases of_decide_eq_true h with h|h
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      have lt := (row.bounds _ mx).2
      rw [valid.len] at lt
      exact .inl (by unfold Near at *; omega)
    · exact .inr h
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) 1

private def codes (z : State) (k : Nat) :=
  ((z.board.ordinary k).map fun x => (x,true)) ++ ((z.board.ordinary k).map fun x => (x,false))

theorem blocked_one (valid : Valid t z) (cov : Covered t k z) (pos : 0 < k) (d : Nat) :
    mass (windows z.word k) (blocked t d) ≤
      2*t + 2*cost (t-1) d k z.board z.order := by
  let c := windows z.word k
  have count := window_count valid.stack pos (windows_nd z.word k) (fun _ h => mem_windows.mp h)
  rw [valid.len] at count
  let excess := fun u => blocked t d u - 1
  have exactB : blocked t d = fun u => 1 + excess u := by
    funext u
    have pp : 0 < blocked t d u := Nat.pow_pos (by decide)
    unfold excess
    omega
  rw [exactB,mass_add,mass_const,Nat.mul_one]
  apply Nat.add_le_add count
  let g := fun p : Order × Bool => chargeNames (t-1) d k z.order p.1
  have eq : 2*cost (t-1) d k z.board z.order = mass (codes z k) g := by
    simp only [codes,g,mass_append,mass_map,Nat.two_mul,cost]
  rw [eq]
  let R := fun (u : Row) (p : Order × Bool) => ∃ i r, u = (i,p.2) :: r ∧
    positions z.order p.1 = u.map Prod.fst
  apply mass_encode R (windows_nd _ _)
  · intro u hu
    have w := mem_windows.mp hu
    obtain ⟨xs,mem,inD,eq⟩ := cov u w
    obtain ⟨⟨i,b⟩,r,rfl⟩ : ∃ m r, u = m :: r := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (w.length.symm ▸ pos))
    refine ⟨(xs,b),?_,⟨i,r,rfl,eq⟩,?_⟩
    · cases b <;> simp [codes,mem]
    · simp only [g,chargeNames,if_pos inD,eq]
      exact payment valid w d
  · rintro u hu v hv p ⟨i,r,rfl,hi⟩ ⟨j,s,rfl,hj⟩
    have ij : i = j := (List.cons.inj (hi.symm.trans hj)).1
    subst j
    exact window_unique (p := []) (q := []) valid.stack (mem_windows.mp hu) (mem_windows.mp hv) rfl

end Named
end BurntMean
