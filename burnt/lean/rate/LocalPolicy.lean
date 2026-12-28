import rate.CycleOrder
import rate.OneDirection

/-!
Choose cycle openings and traversal signs before sampling. The model
may inspect the component view and the proposed order. Its signs work
for every subrelation of the proposed single link on that row.
-/
namespace BurntLimit.Rate.ComponentOrder
open Centers.Projection Mounting

structure Model where
  rank : View → Nat → Nat
  visits : View → List Nat → Nat → Word
  link : View → List Nat → Nat → Int → Int → Prop

namespace Model
variable (M : Model) (d : View)

def test : Test := fun d rows sign =>
  Ranked d.arcs (M.rank d) rows ∧
  ∀ x ∈ rows, SingleLink (M.visits d rows x) (M.link d rows x) →
    LinkTest (if sign x then turn (M.visits d rows x) else M.visits d rows x) (M.link d rows x)

theorem feasible : ∃ a : Schedule d, M.test d a.rows a.sign := by
  obtain ⟨rows,perm,ok⟩ := ranked d.arcs (M.rank d) d.rows
  have work : ∀ x, ∃ b : Bool, SingleLink (M.visits d rows x) (M.link d rows x) →
      LinkTest (if b then turn (M.visits d rows x) else M.visits d rows x) (M.link d rows x) := by
    intro x
    by_cases h : SingleLink (M.visits d rows x) (M.link d rows x)
    · obtain ⟨b,f⟩ := Mounting.direction h
      exact ⟨b,fun _ => f⟩
    exact ⟨false,fun m => (h m).elim⟩
  obtain ⟨sign,all⟩ := Classical.axiomOfChoice work
  exact ⟨⟨rows,sign,perm,ok.greedy⟩,ok,fun x _ => all x⟩

noncomputable def selected := choose M.test d

theorem ranked_order : Ranked d.arcs (M.rank d) (M.selected d).rows :=
  (preferred (M.feasible d)).1

noncomputable def row (x : Nat) :=
  let v := M.visits d (M.selected d).rows x
  if (M.selected d).sign x then turn v else v

/-- Only links actually realized on distinct names have to lift into
the model. The same choice at this view covers all clock refinements. -/
def Realizes (u : Word) (R : Int → Int → Prop) : Prop :=
  ∃ x ∈ (M.selected d).rows,
    let rows := (M.selected d).rows
    u = M.row d x ∧ SingleLink (M.visits d rows x) (M.link d rows x) ∧
    ∀ p q : Int, p.natAbs ∈ u.map Int.natAbs → q.natAbs ∈ u.map Int.natAbs →
      p.natAbs ≠ q.natAbs → R p q → M.link d rows x p q

theorem accepted {u : Word} {R : Int → Int → Prop} (h : M.Realizes d u R) :
    LinkTest u R := by
  obtain ⟨x,m,eq,one,sub⟩ := h
  have check : LinkTest (M.row d x) (M.link d (M.selected d).rows x) :=
    (preferred (M.feasible d)).2 x m one
  rw [← eq] at check
  exact check.weaken sub

end Model

end BurntLimit.Rate.ComponentOrder
