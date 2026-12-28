import rate.Realization

/-! Each marked band has its own whole piece, up to signed reversal. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Band} {rows : List Row} {y z : Row} {b c : Band}
    {u w : Word} {x a : Int} {i j : Nat}

def pairs (bands : Row → List Band) (rows : List Row) :=
  rows.flatMap (fun y => (bands y).map (Prod.mk y))

@[simp] theorem pair {p : Row × Band} :
    p ∈ pairs bands rows ↔ p.1 ∈ rows ∧ p.2 ∈ bands p.1 := by
  obtain ⟨y,b⟩ := p
  simp [pairs]

theorem unique_part {α β : Type} {xs : List α} {f : α → List β}
    (nd : (xs.flatMap f).Nodup) {x y : α} (mx : x ∈ xs) (my : y ∈ xs)
    {z : β} (zx : z ∈ f x) (zy : z ∈ f y) : x = y := by
  have apart := (List.pairwise_flatMap.mp nd).2
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun a b => z ∈ f a → z ∈ f b → a = b)
    (fun _ _ _ _ => rfl)
    (apart.imp (fun d ma mb => (d z ma z mb rfl).elim))
    (apart.imp (fun d mb ma => (d z ma z mb rfl).elim)) mx my zx zy

theorem same_key (same : blockKey u = blockKey w) :
    (u.map Int.natAbs).Perm (w.map Int.natAbs) ∧ (bonds u).Perm (bonds w) := by
  rcases blockKey_eq.mp same with rfl|e
  · exact ⟨.refl _,.refl _⟩
  rw [e]
  constructor
  · simp [flip,List.map_map,Function.comp_def,List.map_reverse]
  · simp only [bonds,flip_flip]; exact List.perm_append_comm

theorem key_of_item (real : Scan.Pieces ps)
    (ku : blockKey u ∈ ps.map blockKey) (kw : blockKey w ∈ ps.map blockKey)
    (mu : i ∈ u.map Int.natAbs) (mw : i ∈ w.map Int.natAbs) : blockKey u = blockKey w := by
  obtain ⟨z,mz,ez⟩ := List.mem_map.mp ku
  obtain ⟨v,mv,ev⟩ := List.mem_map.mp kw
  have nd : (ps.flatMap (List.map Int.natAbs)).Nodup := by
    simpa only [List.flatMap_def,List.map_flatten] using real.valid.1
  have eq := unique_part nd mz mv ((same_key ez).1.symm.subset mu) ((same_key ev).1.symm.subset mw)
  rw [← ez, ← ev, eq]

structure Holders (bands : Row → List Band) (rows : List Row) (ps : Chain) where
  full : Row × Band → Word
  span : ∀ p ∈ pairs bands rows, ∃ l r, full p = l ++ p.2.word ++ r
  distinct : ((pairs bands rows).map (blockKey ∘ full)).Nodup
  whole : ∀ p ∈ pairs bands rows, blockKey (full p) ∈ ps.map blockKey

theorem holders (place : Located bands ps rows) : Nonempty (Holders bands rows ps) := by
  obtain ⟨f,loc,nd,sub⟩ := place
  let full := fun p : Row × Band => f p.1 p.2
  have eq : (pairs bands rows).map (blockKey ∘ full) =
      (rows.flatMap (fun y => (bands y).map (f y))).map blockKey := by
    simp [pairs,List.map_flatMap,List.map_map,Function.comp_def,full]
  exact ⟨⟨full,fun p m => loc _ (pair.mp m).1 _ (pair.mp m).2,
    eq.symm ▸ nd,fun p m => sub (eq ▸ List.mem_map_of_mem (f := blockKey ∘ full) m)⟩⟩

namespace Holders
variable (H : Holders bands rows ps) {p q : Row × Band}

theorem point (m : p ∈ pairs bands rows) :
    p.2.word.map Int.natAbs ⊆ (H.full p).map Int.natAbs := by
  obtain ⟨l,r,eq⟩ := H.span _ m
  rw [eq,List.map_append,List.map_append]
  exact List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _)

theorem unique (m : p ∈ pairs bands rows) (u : q ∈ pairs bands rows)
    (eq : blockKey (H.full p) = blockKey (H.full q)) : p = q := by
  have d := List.pairwise_map.mp H.distinct
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun a b => blockKey (H.full a) = blockKey (H.full b) → a = b)
    (fun _ _ _ => rfl) (d.imp (fun ne e => (ne e).elim))
    (d.imp (fun ne e => (ne e.symm).elim)) m u eq

end Holders

end Mounting
end BurntLimit.Rate
