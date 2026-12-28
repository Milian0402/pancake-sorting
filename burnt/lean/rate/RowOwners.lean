import rate.Holders

/-! Row ownership is constant on each of the initial physical pieces. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Band} {rows : List Row} {y z : Row} {b c : Band}
    {u w : Word} {x a : Int} {i j : Nat}

open scoped Classical
namespace Holders
variable (H : Holders bands rows ps) {p q : Row × Band}

def Covers (H : Holders bands rows ps) (p : Row × Band) (i : Nat) :=
  p ∈ pairs bands rows ∧ i ∈ (H.full p).map Int.natAbs

noncomputable def owner (i : Nat) : Option Nat :=
  if yes : ∃ p, H.Covers p i then some (rows.idxOf yes.choose.1) else none

theorem owns (real : Scan.Pieces ps) (m : p ∈ pairs bands rows)
    (u : i ∈ (H.full p).map Int.natAbs) : H.owner i = some (rows.idxOf p.1) := by
  have yes : ∃ q, H.Covers q i := ⟨p,m,u⟩
  have spec := yes.choose_spec
  have eq := key_of_item real (H.whole _ spec.1) (H.whole _ m) spec.2 u
  rw [owner,dif_pos yes,H.unique spec.1 m eq]

theorem find (eq : H.owner i = some j) :
    ∃ p ∈ pairs bands rows, i ∈ (H.full p).map Int.natAbs ∧ rows.idxOf p.1 = j := by
  unfold owner at eq
  split at eq
  · rename_i h
    exact ⟨_,h.choose_spec.1,h.choose_spec.2,Option.some.inj eq⟩
  contradiction

theorem bounded (eq : H.owner i = some j) : j < rows.length := by
  obtain ⟨p,m,_,rfl⟩ := H.find eq
  exact List.idxOf_lt_length_iff.mpr (pair.mp m).1

theorem uniform (real : Scan.Pieces ps) (mw : w ∈ ps)
    (a : i ∈ w.map Int.natAbs) (b : j ∈ w.map Int.natAbs) :
    H.owner i = H.owner j := by
  have step {u v k : Nat} (l : u ∈ w.map Int.natAbs) (r : v ∈ w.map Int.natAbs)
      (owned : H.owner u = some k) : H.owner v = some k := by
    obtain ⟨p,m,hit,rfl⟩ := H.find owned
    have eq := key_of_item real (List.mem_map_of_mem mw) (H.whole _ m) l hit
    exact H.owns real m ((same_key eq).1.subset r)
  cases eq : H.owner i with
  | some k => exact (step a b eq).symm
  | none =>
    cases h : H.owner j with
    | none => rfl
    | some k => rw [step b a h] at eq;contradiction

theorem ends {a b : Int} (e : (a,b) ∈ bonds w) :
    a.natAbs ∈ w.map Int.natAbs ∧ b.natAbs ∈ w.map Int.natAbs := by
  have left {x y : Int} (hit : (x,y) ∈ bonds w) : x.natAbs ∈ w.map Int.natAbs := by
    have m : -x ∈ faces w := (face_inventory w).subset
      (List.mem_append_right _ (List.mem_map_of_mem hit))
    obtain ⟨u,mu,h⟩ := List.mem_flatMap.mp m
    exact List.mem_map.mpr ⟨_,mu,by simp at h;omega⟩
  exact ⟨left e,by simpa using left (Fragments.swap e)⟩

end Holders

end Mounting
end BurntLimit.Rate
