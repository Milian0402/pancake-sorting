import rate.Compiled

/-!
Physical paths between the supports of retained blocks. An earlier
block contributes its installed bonds, and a later one contributes
its unopened cuts. Contracting a piece costs zero steps.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Supports
namespace Schedule
variable {bs : Group} {out : Int → Int} {ls : Word} {h i j c u v : Nat}
    {x y : Int} {color : Nat → Nat} {skip : Nat → Bool}

inductive Outside (out : Int → Int) (ls : Word) (bs : Group)
    (color : Nat → Nat) (skip : Nat → Bool) (c : Nat) : Nat → Nat → Prop
  | same (v : Nat) : Outside out ls bs color skip c v v
  | step {i : Nat} {x y : Int} {v : Nat}
      (hi : i < bs.length) (alive : skip i = false) (other : color i ≠ c)
      (edge : (-x,y) ∈ Supports.edges out (decide (color i < c)) bs[i])
      (tail : Outside out ls bs color skip c (vertex ls y) v) :
      Outside out ls bs color skip c (vertex ls x) v

variable (p : Pack out bs ls (2*h))

theorem used (hi : i < bs.length) (m : x ∈ slotsOf out bs[i]) :
    Pack.number ls x ∈ p.model.used i := by
  change _ ∈ Pack.onBlock out ls bs i
  rw [Pack.onBlock,dif_pos hi]
  exact List.mem_map_of_mem m

theorem Outside.walk (p : Pack out bs ls (2*h)) (a : Outside out ls bs color skip c u v) :
    ∃ ds, (p.model.scene color).Walk c u v ds ∧ (p.model.scene color).Survives skip ds := by
  induction a with
  | same v => exact ⟨[],.stop _,by simp [Scene.Survives]⟩
  | @step i x y v hi alive other edge _ ih =>
    let b := decide (color i < c)
    let j := Pack.number ls x
    let k := Pack.number ls y
    have mate : p.model.mate b j = some k := p.mate_spec.mpr
      ⟨x,y,List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,edge⟩,rfl,rfl⟩
    have pos : p.model.block j = i := p.model.localSlot _ _ (used p hi (present edge).1)
    have pos' : p.model.block k = i := p.model.localSlot _ _ (used p hi (present edge).2)
    have first : Slots.code b j ∈ p.model.out color c (vertex ls x) := by
      exact p.model.mem_out.mpr ⟨b,j,k,rfl,mate,by rw [pos];rfl,by rw [pos];exact other,rfl⟩
    obtain ⟨ds,path,live⟩ := ih
    refine ⟨Slots.code b j :: ds,.go first ?_,?_⟩
    · change (p.model.scene color).Walk c (p.model.dest _) _ _
      rw [p.model.dest_eq mate]
      exact path
    intro d md
    rcases List.mem_cons.mp md with rfl|m
    · change skip (p.model.owner (p.model.edge _)) = false
      rw [p.model.edge_eq mate,Slots.owner,Slots.key_code]
      rcases Nat.le_total j k with e|e
      · rw [Nat.min_eq_left e,pos,alive]
      · rw [Nat.min_eq_right e,pos',alive]
    exact live _ m

variable {frame : Frame} {hs : History} {pos : p.model.Placement frame hs}

theorem isolated (sep : Separated p.model pos color skip)
    (hi : i < bs.length) (hj : j < bs.length) (same : color i = color j)
    (live : skip i = false) (mx : x ∈ slotsOf out bs[i]) (my : y ∈ slotsOf out bs[j])
    (path : Outside out ls bs color skip (color i) (vertex ls x) (vertex ls y)) :
    i = j := by
  obtain ⟨ds,w,s⟩ := path.walk p
  exact (sep i hi j hj same live _ (used p hi mx) _ (used p hj my) ds w s).1

end Schedule
end BurntLimit.Rate
