import rate.Unjoined

/-!
The cut slots of an active row are free at its own time. Initial
bonds occupy internal slots, while every other row can use only its
own opening slots, even after its contacts have replaced its cuts.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Ledger Splices Payment

variable {xs w : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a}

theorem clear_port (l : Displayed xs x more base kept) (valid : Valid xs)
    (m : w ∈ x.live) (τ : Word → Nat) (e : Int × Int)
    (edge : EdgeAt (base ++ Tally.both kept) a.out x.live τ (τ w) e) :
    -e.1 ∉ labelsOf (openings a.out w) := by
  intro hit
  have inv : labelsOf (Rate.cuts a x) = x.live.flatMap (fun v => labelsOf (openings a.out v)) :=
    List.map_flatMap
  have clean := l.cut.symm.nodup l.distinct
  rw [inv] at clean
  have nd := (List.nodup_append.mp clean).1
  rcases edge with inner | ⟨v,mv,act⟩
  · have all := boundary_perm l.pieces
    rw [l.flatten] at all
    have old : -e.1 ∈ labelsOf (l.pieces.flatMap bonds) :=
      List.mem_map_of_mem (l.inner.symm.subset inner)
    have current : -e.1 ∈ boundary l.pieces := by
      apply l.cut.subset
      rw [inv]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,m,hit⟩)
    exact (List.nodup_append.mp (all.nodup (distinct_faces valid))).2.2 _ old _ current rfl
  · have other : -e.1 ∈ labelsOf (openings a.out v) := by
      rcases act with ⟨_,installed⟩ | ⟨_,waiting⟩
      · exact (row_ports a.out v (x.short v mv).1).symm.subset
          (List.mem_append_left _ (List.mem_map_of_mem installed))
      · exact List.mem_map_of_mem waiting
    have eq := unique_part nd m mv hit other
    subst v
    rcases act with ⟨lt,_⟩ | ⟨lt,_⟩ <;> exact Nat.lt_irrefl _ lt

theorem clear_slots (l : Displayed xs x more base kept) (valid : Valid xs)
    (m : w ∈ x.live) (τ : Word → Nat) (e : Int × Int)
    (edge : EdgeAt (base ++ Tally.both kept) a.out x.live τ (τ w) e) :
    e ∉ openings a.out w :=
  fun hit => clear_port l valid m τ e edge (List.mem_map_of_mem hit)

end BurntLimit.Rate.Mounting
