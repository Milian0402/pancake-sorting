import rate.Sites

/-!
Project the contacts of each displayed band onto the physical stock.
A playable band contains at least one cut and therefore at least two
items, independently of any padding in its whole piece.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet

namespace Mounting
variable {ps : Chain} {out : Int → Int} {r : Nat} {code : List BandEntry}
    {bands : Row → List Band} {rows : List Row} {y : Row} {b : Band}

theorem placed_bonds (place : Located bands ps rows) (my : y ∈ rows) (mb : b ∈ bands y) :
    bonds b.word ⊆ ps.flatMap bonds := by
  obtain ⟨full,loc,_,sub⟩ := place
  obtain ⟨l,u,eq⟩ := loc y my b mb
  have key : blockKey (full y b) ∈ ps.map blockKey :=
    sub (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨y,my,List.mem_map_of_mem mb⟩))
  obtain ⟨w,mw,same⟩ := List.mem_map.mp key
  have orient : (bonds (full y b)).Perm (bonds w) := by
    rcases blockKey_eq.mp same with rfl | rfl
    · exact .refl _
    · simp only [bonds,flip_flip]
      exact List.perm_append_comm
  intro e me
  refine List.mem_flatMap.mpr ⟨w,mw,orient.subset ?_⟩
  have inside : e ∈ [l,b.word,u].flatMap bonds :=
    List.mem_flatMap.mpr ⟨_,.tail _ (.head _),me⟩
  have hit := List.count_pos_iff.mp
    (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr inside)
      (Register.contains_pieces [l,b.word,u] e))
  rw [eq]
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hit

theorem long (common : Same bands out r code rows) (my : y ∈ rows) (mb : b ∈ bands y) :
    2 ≤ b.word.length := by
  obtain ⟨e,_,m⟩ := (common y my).1.touched b mb
  have len := List.length_pos_iff.mpr (List.ne_nil_of_mem m)
  rw [bond_length] at len
  omega

end Mounting
end BurntLimit.Rate
