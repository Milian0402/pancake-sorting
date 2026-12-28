import rate.Realization

/-!
Physical contraction in the original displayed order. The two exposed
slots of a piece have consecutive indices starting at an even index.
Its interior bonds propagate any invariant of physical items.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Splices Incidences

variable {ps : Chain} {u : Word} {x y : Nat} {a b : Int}

private theorem on_word {P : Nat → Prop} (ne : u ≠ [])
    (along : ∀ a b, (a,b) ∈ directed u → (P a.natAbs ↔ P b.natAbs))
    (l : x ∈ u.map Int.natAbs) (r : y ∈ u.map Int.natAbs) : P x ↔ P y := by
  induction u generalizing x y with
  | nil => contradiction
  | cons i u ih =>
    cases u with
    | nil =>
      rw [List.map_singleton,List.mem_singleton] at l r
      rw [l,r]
    | cons j u =>
      have first := along i j (.head _)
      have tail : ∀ a b, (a,b) ∈ directed (j :: u) → (P a.natAbs ↔ P b.natAbs) :=
        fun a b m => along _ _ (.tail _ m)
      rcases List.mem_cons.mp l with rfl|v <;> rcases List.mem_cons.mp r with rfl|w
      · exact Iff.rfl
      · exact first.trans (ih (List.cons_ne_nil j u) tail (.head _) w)
      · exact (ih (List.cons_ne_nil j u) tail v (.head _)).trans first.symm
      · exact ih (List.cons_ne_nil j u) tail v w

theorem spread {P : Nat → Prop} (real : Scan.Pieces ps)
    (step : ∀ a b, (a,b) ∈ ps.flatMap bonds → P a.natAbs → P b.natAbs)
    {u : Word} (mu : u ∈ ps) {x y : Nat}
    (l : x ∈ u.map Int.natAbs) (r : y ∈ u.map Int.natAbs) (px : P x) : P y := by
  refine (on_word (P := P) (real.nonempty _ mu) ?_ l r).mp px
  intro a b m
  have e : (a,b) ∈ bonds u := List.mem_append_left _ m
  exact ⟨step a b (List.mem_flatMap.mpr ⟨_,mu,e⟩),
    by simpa using step (-b) (-a) (List.mem_flatMap.mpr ⟨_,mu,Fragments.swap e⟩)⟩

private theorem slot_vertex (nd : (boundary ps).Nodup)
    (mu : u ∈ ps) (ma : a ∈ outside u) (mb : b ∈ outside u) :
    vertex (boundary ps) a = vertex (boundary ps) b := by
  induction ps with
  | nil => contradiction
  | cons w ps ih =>
    rw [boundary,List.flatMap_cons] at nd ⊢
    obtain ⟨nw,np,apart⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp mu with rfl|m
    · cases u with
      | nil => contradiction
      | cons i us =>
        let j := -(i::us).getLastD 0
        have ne : i ≠ j := fun e => (List.nodup_cons.mp nw).1 (List.mem_singleton.mpr e)
        have zero (t : Int) (m : t ∈ [i,j]) : vertex ([i,j] ++ ps.flatMap outside) t = 0 := by
          rcases List.mem_cons.mp m with e|e
          · rw [e];simp [vertex]
          · rw [List.mem_singleton.mp e]
            simp [vertex,List.idxOf_cons,show (i == j) = false by simpa using ne]
        exact (zero a ma).trans (zero b mb).symm
    · have eq := ih np m
      have move (t : Int) (mt : t ∈ outside u) :
          (outside w ++ ps.flatMap outside).idxOf t = (boundary ps).idxOf t + (outside w).length := by
        have no : t ∉ outside w := fun bad =>
          apart t bad t (List.mem_flatMap.mpr ⟨u,m,mt⟩) rfl
        cases w with
        | nil => simp [outside,boundary]
        | cons i ws =>
          let j := -(i::ws).getLastD 0
          have li : i ≠ t := fun e => no (e ▸ List.Mem.head _)
          have lj : j ≠ t := fun e => no (e ▸ List.Mem.tail _ (.head _))
          change (i::j::ps.flatMap outside).idxOf t = (boundary ps).idxOf t + 2
          simp [List.idxOf_cons,show (i == t) = false by simpa using li,
            show (j == t) = false by simpa using lj,boundary]
      unfold vertex at eq ⊢
      rw [move a ma,move b mb]
      cases w <;> simp only [outside,List.length_cons,List.length_nil] <;> omega

private theorem item_of_slot (m : a ∈ outside u) : a.natAbs ∈ u.map Int.natAbs := by
  cases u with
  | nil => contradiction
  | cons i us =>
    rcases List.mem_cons.mp m with rfl|m
    · exact .head _
    rw [List.mem_singleton.mp m,Int.natAbs_neg]
    exact List.mem_map_of_mem (List.getLast_mem (List.cons_ne_nil i us))

private theorem item_of_bond (m : (a,b) ∈ bonds u) : a.natAbs ∈ u.map Int.natAbs := by
  have hit : -a ∈ faces u := (face_inventory u).subset
    (List.mem_append_right _ (List.mem_map_of_mem m))
  obtain ⟨v,mv,h⟩ := List.mem_flatMap.mp hit
  exact List.mem_map.mpr ⟨v,mv,by simp at h;omega⟩

theorem contracted (real : Scan.Pieces ps) :
    ∃ node : Nat → Nat, (∀ a ∈ boundary ps, node a.natAbs = vertex (boundary ps) a) ∧
      (∀ a b, (a,b) ∈ ps.flatMap bonds → node a.natAbs = node b.natAbs) := by
  let owner (i : Nat) := Classical.epsilon (fun z : Word => z ∈ ps ∧ i ∈ z.map Int.natAbs)
  have pick {i : Nat} {z : Word} (mz : z ∈ ps) (hit : i ∈ z.map Int.natAbs) : owner i = z := by
    have nd := real.valid.1
    rw [List.map_flatten] at nd
    have apart := List.pairwise_map.mp (List.pairwise_flatten.mp nd).2
    have chosen : owner i ∈ ps ∧ i ∈ (owner i).map Int.natAbs :=
      Classical.epsilon_spec (show ∃ u ∈ ps, i ∈ u.map Int.natAbs from ⟨z,mz,hit⟩)
    exact List.Pairwise.forall_of_forall_of_flip
      (R := fun u w => i ∈ u.map Int.natAbs → i ∈ w.map Int.natAbs → u = w)
      (fun _ _ _ _ => rfl)
      (apart.imp (fun d ma mb => (d i ma i mb rfl).elim))
      (apart.imp (fun d mb ma => (d i ma i mb rfl).elim))
      chosen.1 mz chosen.2 hit
  have nd := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces real.valid))).2.1
  refine ⟨fun i => vertex (boundary ps) ((owner i).headD 0),?_,?_⟩
  · intro a m
    obtain ⟨w,mw,hit⟩ := List.mem_flatMap.mp m
    dsimp only
    rw [pick mw (item_of_slot hit)]
    apply slot_vertex nd mw _ hit
    cases w with
    | nil => contradiction
    | cons => exact .head _
  · intro a b m
    obtain ⟨w,mw,hit⟩ := List.mem_flatMap.mp m
    have last := item_of_bond (Fragments.swap hit)
    rw [Int.natAbs_neg] at last
    dsimp only
    rw [pick mw (item_of_bond hit),pick mw last]

end BurntLimit.Rate.Mounting
