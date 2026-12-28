import rate.Sites

/-!
Physical adjacency propagates sheet connectivity along a whole piece,
in either orientation. A bond in a retained seam automatically gives
the corresponding link of the sheet.
-/
namespace BurntLimit.Rate.Freezing.Sheet
open Centers.Projection Batching Ledger Splices Clocks Scan

variable {n h k r L t : Nat} {D : Data h L k r} {v : State} {S : Signals}
    {P : Sheet n D S v t} {ps : Chain} {seed : Scan.Links} {w u : Word}
    {x y z : Nat} {a b : Int}

theorem seed_joined (m : (a,b) ∈ Scan.bondsAt seed) :
    P.Joined seed (decode (-a)) (decode b) := by
  obtain ⟨e,me,hit⟩ := List.mem_flatMap.mp m
  refine .inr ⟨e,me,?_⟩
  simp only [bond,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Int.neg_neg] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Int.neg_neg]; exact .inr ⟨rfl,rfl⟩
  · rw [Int.neg_neg]; exact .inl ⟨rfl,rfl⟩

theorem Connected.trans (p : P.Connected seed x y) (q : P.Connected seed y z) :
    P.Connected seed x z := by
  induction q with
  | root => exact p
  | cross _ e ih => exact .cross ih e

theorem Connected.symm (p : P.Connected seed x y) : P.Connected seed y x := by
  induction p with
  | root => exact .root
  | cross _ e ih => exact Connected.trans (.cross .root e.symm) ih

private theorem from_head {a₀ : Int} (edges : ∀ a b, (a,b) ∈ directed (a₀ :: w) →
    P.Joined seed (decode (-a)) (decode b)) (m : y ∈ (a₀ :: w).map Int.natAbs) :
    P.Connected seed a₀.natAbs y := by
  induction w generalizing a₀ with
  | nil =>
    rw [List.map_singleton,List.mem_singleton] at m
    rw [m]; exact .root
  | cons b w ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact .root
    have step := edges a₀ b (.head _)
    have first : P.Connected seed a₀.natAbs b.natAbs := by
      apply Connected.cross _ step
      simp only [decode,Int.natAbs_neg]
      exact .root
    exact first.trans (ih (fun a c hit => edges a c (.tail _ hit)) m)

private theorem members (eq : blockKey w = blockKey u) (hit : x ∈ w.map Int.natAbs) :
    x ∈ u.map Int.natAbs := by
  rcases blockKey_eq.mp eq with rfl | rfl
  · exact hit
  · simpa [flip,List.map_reverse,Function.comp_def] using hit

theorem together
    (edges : ∀ a b, (a,b) ∈ ps.flatMap bonds → P.Joined seed (decode (-a)) (decode b))
    (key : blockKey w ∈ ps.map blockKey) (eq : blockKey w = blockKey u)
    (l : x ∈ w.map Int.natAbs) (r : y ∈ u.map Int.natAbs) : P.Connected seed x y := by
  obtain ⟨p,mp,kp⟩ := List.mem_map.mp key
  have left := members kp.symm l
  have right := members (kp.trans eq).symm r
  cases p with
  | nil => contradiction
  | cons a p =>
    have inside : ∀ i j, (i,j) ∈ directed (a :: p) → P.Joined seed (decode (-i)) (decode j) :=
      fun i j m => edges i j (List.mem_flatMap.mpr ⟨_,mp,List.mem_append_left _ m⟩)
    exact (from_head inside left).symm.trans (from_head inside right)

end BurntLimit.Rate.Freezing.Sheet
