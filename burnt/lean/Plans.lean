import Pipeline
import Identities
import Routing
import Settlement

/-!
Geometric input to the two cost theorems. Each side gives a directed
partial matching on the rows, with a base-graph trace for each row.
The greedy joins are the same on both sides. The choice of orders
and the resulting walk are outputs of the proof.
-/
namespace BurntLimit.Payment
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing
open Phases Incidences Assembly FinalSteps

variable {xs ys : Word} {h i N R L : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

def radius (h : Nat) := horizon h (h*h) + 2*(h*h)

theorem Table.sparse {l r : Nat} (t : Table cols i N l r (radius h)) :
    Sparse t.a (radius h) t.joins ∧ Sparse t.b (radius h) t.joins :=
  sparse_both t.count.1 t.count.2.1

theorem reach (h : Nat) : 2*(h*h) ≤ radius h + 1 := by unfold radius; omega

/-- A fired job names visits. A fired target probe can refer to a
row with two visits. Record the owner of each cancelled cut, without
assigning distinct tickets to visits of the same row. -/
structure Owners (t : Trim a) (fired : List Nat) where
  owner : Nat → Nat
  hit : ∀ j ∈ t.gone.flatten.map visitIndex, owner j ∈ fired
  twice : ∀ j, ((t.gone.flatten.map visitIndex).map owner).count j ≤ 2

theorem Owners.tickets {t : Trim a} (o : Owners t fired)
    (nd : (red.flatMap ports).Nodup) : Nonempty (Tagged t.gone fired) := by
  obtain ⟨tag,distinct,owns⟩ := t.encode_tags nd o.owner o.twice
  refine ⟨tag,distinct,?_⟩
  intro x m
  rw [owns x m]
  exact o.hit _ (List.mem_map_of_mem m)

/-- Cancel rows, label the endpoints and give the local certificates
for each side of the common matching. -/
structure Plan (xs ys : Word) (a : Roster red E h) (b : Roster blue F h)
    (base : Edges) (N : Nat) (cols : Columns) (i R L : Nat) (fired : List Nat) where
  x : Trim a
  y : Trim b
  badX : Owners x fired
  badY : Owners y fired
  ends : Table cols i (N-x.saved.length-y.saved.length)
    (1+(x.separated y.lost).length) (1+(y.separated x.lost).length) (radius h)
  labels : Nat → Int
  input : x.Matching (connections labels ends.joins) ends.a ends.joins
  goal : y.Matching (connections labels ends.joins) ends.b ends.joins
  first : Present xs (x.lane y.lost (input.routing ends.sparse.1 (reach h)))
    base y.saved ends.a ends.joins xs.length R L
  second : Present ys (y.lane x.lost (goal.routing ends.sparse.2 (reach h)))
    base x.saved ends.b ends.joins xs.length R L

noncomputable def Plan.pair (p : Plan xs ys a b base N cols i R L fired)
    (hp : 0 < h) (big : Runs.start h R L (Runs.recordSize h R) ≤ xs.length)
    (ndX : (red.flatMap ports).Nodup) (ndY : (blue.flatMap ports).Nodup)
    (left : (bonds xs).Perm (base ++ both F ++ both red))
    (right : (bonds ys).Perm (base ++ both E ++ both blue)) :
    Pair xs ys a b N cols i (radius h) R L fired where
  x := p.x
  y := p.y
  badX := Classical.choice (p.badX.tickets ndX)
  badY := Classical.choice (p.badY.tickets ndY)
  ends := p.ends
  labels := p.labels
  input := p.input.routing p.ends.sparse.1 (reach h)
  goal := p.goal.routing p.ends.sparse.2 (reach h)
  readyX := Lane.realize _ (p.y.supply left) hp hp big
    p.ends.sparse.1 (Nat.le_refl _) p.first
  readyY := Lane.realize _ (p.x.supply right) hp hp big
    p.ends.sparse.2 (Nat.le_refl _) p.second

end BurntLimit.Payment
