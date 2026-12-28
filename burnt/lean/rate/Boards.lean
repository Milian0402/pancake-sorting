import rate.SheetPaths

/-!
Large groups from local item data. Neither a provisional path list,
a selection of links, a search transcript, nor a packet bound is part
of the input. The continuation receives the actual fused stack, and
the separation and acyclicity of every retained physical graph.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan Runs Centers.Projection

variable {n h k r L b : Nat} {D : Data h L k r} {S : Signals}
    {xs : List Word} {p : Point}

abbrev Boards (n : Nat) (D : Data h L k r) (S : Signals) :=
  ∀ v ∈ draw D.ws, ∀ t, Sheet n D S v t

namespace Boards

variable (B : Boards n D S)

noncomputable def study : Study n (D.instrument S) := fun v m =>
  (Roads.construct (fun t => (B v m t).road)).choose

theorem clear (v : State) (m : v ∈ draw D.ws) :
    Clear (B v m) (B.study v m).frozen :=
  Freezing.clear _ (Roads.construct (fun t => (B v m t).road)).choose_spec

theorem select (hh : 4 ≤ h) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L) (real : Pieces xs)
    (good : D.good.Sublist (seams xs.reverse))
    (loss : (seams xs.reverse).length ≤ D.good.length+b) :
    ∃ v, ∃ mem : v ∈ draw D.ws, ∃ frozen : Links,
      let pieces := fuse frozen xs
      frozen.Sublist D.good ∧ D.good.length ≤ frozen.length + 10*k ∧
      pieces.flatten = xs.flatten ∧ Pieces pieces ∧ pieces.length ≤ 1+b+10*k ∧
      Clear (B v mem) frozen ∧ D.ground.Safe (girth h L) frozen := by
  obtain ⟨v,m,small⟩ := choose B.study hh rh hl big
  let G := B.study v m
  have cap : G.removed.length ≤ 10*k := small
  have sum : G.removed.length + G.frozen.length = D.good.length := by
    simpa only [List.length_append] using G.partition.length_eq
  obtain ⟨eq,ok,bound⟩ := G.fused real good loss
  exact ⟨v,m,G.frozen,List.filter_sublist,by omega,eq,ok,by omega,B.clear v m,G.safe⟩

theorem restart (hp : 0 < h)
    (real : Pieces xs) (stack : xs.flatten = p.stack)
    (good : D.good.Sublist (seams xs.reverse))
    (loss : (seams xs.reverse).length ≤ D.good.length+b)
    (accept : Point → Prop)
    (build : ∀ v, ∀ m : v ∈ draw D.ws, ∀ frozen : Links, frozen.Sublist D.good →
      (∀ e ∈ frozen, D.unmarked v e) → Clear (B v m) frozen →
      let pieces := fuse frozen xs
      Pieces pieces →
      ∃ (layers : Nat → Layer) (after : List Word) (done : List Nat),
        let Q := layers (rounds h)
        layers 0 = resetLayer p pieces ∧
        (∀ j < rounds h, Round n k h r (rack r) (assigned k v j).length
          (layers j) (layers (j+1))) ∧
        Pieces after ∧ Registered Q after done ∧
        (after.flatMap exposed ++ ports frozen).Nodup ∧
        ∀ x ∈ Q.states, ∀ extra : Links,
          let joins := seams (arrange after x).reverse
          extra.Sublist joins → joins.length < extra.length+k →
          (ports (extra ++ frozen)).Nodup →
          D.ground.Safe (girth h L) (extra ++ frozen) → accept (Q.atState x)) :
    ∃ F : Survey n h L k r, ∀ v ∈ draw F.wheels,
      ∃ (pieces : List Word) (t : Nat) (Q : Layer),
      pieces.flatten = p.stack ∧ pieces.length ≤ 1+b+F.opened v ∧ t ≤ rounds h ∧ Q.size ≤ n ∧
      Session n k h r (rack r) t k (resetLayer p pieces) Q ∧ Exposes h L k Q accept := by
  apply Freezing.restart B.study hp real stack good loss accept
  intro v m G pieces valid _ _
  exact build v m G.frozen List.filter_sublist G.avoids_marks (B.clear v m) valid

end Boards
end BurntLimit.Rate.Freezing
