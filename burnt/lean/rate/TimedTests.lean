import rate.ReadLinks
import rate.SignTest
import rate.ShortTarget

/-!
One-sided criteria on the signed clock. No path layouts, retained
classes, bands, boards or physical execution are required as inputs.
On the target, it suffices to rule out access to the second input.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Mounting
def InputsOK (base : Edges) (out : Int → Int) (ws : Chain) (c : Int → Nat) : Prop :=
  ∀ τ, Refined out ws c τ → ∀ w ∈ ws,
    let R := LinkedAt base out ws τ (τ w)
    Few w R ∧ Proper w R

def TargetsOK (base : Edges) (out : Int → Int) (ws : Chain) (c : Int → Nat) : Prop :=
  ∀ τ, Refined out ws c τ → ∀ x y, [x,y] ∈ ws →
    ∀ p : Int, p.natAbs = x.natAbs → ¬ LinkedAt base out ws τ (τ [x,y]) p (-y)

theorem InputsOK.test {base : Edges} {out : Int → Int} {ws : Chain} {c : Int → Nat}
    (ok : InputsOK base out ws c) : RosterTest base out ws c := by
  intro τ ord w m
  obtain ⟨few,fit⟩ := ok τ ord w m
  exact link_test few fit (fun _ _ => reverse_link)

theorem TargetsOK.test {base : Edges} {out : Int → Int} {ws : Chain} {c : Int → Nat}
    (ok : TargetsOK base out ws c) (small : ∀ w ∈ ws, w.length ≤ 2) :
    RosterTest base out ws c := by
  intro τ ord w m
  have bound := small _ m
  apply link_test (few_short bound) _ (fun _ _ => reverse_link)
  intro a b c x y eq p q hp hq link
  rw [eq] at bound
  simp only [Centers.Projection.row,List.length_append,List.length_cons] at bound
  have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hc : c = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst a b c
  rw [if_pos rfl]
  rcases Int.natAbs_eq_natAbs_iff.mp hq with e|e
  · exact e
  change w = [x,y] at eq
  rw [eq,e] at link
  exact (ok τ ord x y (eq ▸ m) p hp link).elim

end BurntLimit.Rate
