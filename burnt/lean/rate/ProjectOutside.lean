import rate.Isolate

/-!
Project a return between slots of one row to a path using no
inter-row joins. The signed slots recover each surviving physical
edge from the abbreviated walk in the separation certificate.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a} {ds : Word}
    {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

open BandCode Runs
namespace Sheet.Display
variable {s : Sheet l g bounds d c} {p : Display s}
    {fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)}
    {rows : List Row} {done todo : List (List Row)} {q : Point} {bnd : Nat}
    (z : Checkpoint p fixed done (rows::todo) q bnd) {y : Row}

variable {u : Word} {j k : Int}

inductive Plain (s : Sheet l g bounds d c) (color : Nat) : Nat → Nat → Prop
  | same (v : Nat) : Plain s color v v
  | step {i : Nat} {u v : Int} {t : Nat}
      (hi : i < s.blocks.length) (alive : s.skip i = false) (other : s.color i ≠ color)
      (edge : (-u,v) ∈ Supports.edges a.out (decide (s.color i < color)) s.blocks[i])
      (old : s.color i < color → ∃ w ∈ s.blocks[i], (-u,v) ∈ internal a.out w)
      (tail : Plain s color (vertex (boundary l.pieces) v) t) :
      Plain s color (vertex (boundary l.pieces) u) t

private def layoutPack (s : Sheet l g bounds d c) :=
  packed l s.split s.short

private noncomputable def site (s : Sheet l g bounds d c) :=
  place g (layoutPack s) bounds (opening s.split).subset (included s.split s.short)

private theorem local_edge {i : Nat} {u v : Int} (hi : i < s.blocks.length)
    (edge : (-u,v) ∈ Supports.edges a.out true s.blocks[i])
    (none : (site s).label (Slots.code true (min (Pack.number (boundary l.pieces) u)
      (Pack.number (boundary l.pieces) v))) = Option.none) :
    ∃ w ∈ s.blocks[i], (-u,v) ∈ internal a.out w := by
  rcases List.mem_append.mp ((roll a.out s.blocks[i]).subset edge) with original|bridge
  · exact List.mem_flatMap.mp original
  obtain ⟨e,mem,side⟩ := List.mem_flatMap.mp (surviving_seams s
    (List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,bridge⟩))
  obtain ⟨⟨j,k⟩,mz,rfl⟩ := List.mem_map.mp mem
  have act : (-u,v) ∈ allEdges a.out true s.blocks :=
    List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,edge⟩
  apply False.elim
  apply (List.find?_eq_none.mp none) (j,k)
  · refine List.mem_filter.mpr ⟨mz,decide_eq_true ?_⟩
    simp [PhaseRows.both,bond] at side
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact act
    · exact Supports.flip_edge act
  · apply beq_iff_eq.mpr
    change Slots.code true (min (Pack.number (boundary l.pieces) (label ds j))
      (Pack.number (boundary l.pieces) (label ds k))) = _
    simp [PhaseRows.both,bond] at side
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · rw [Nat.min_comm]

private theorem unpack {color start goal : Nat} {steps : List Nat}
    (walk : ((layoutPack s).model.scene s.color).Walk color start goal steps)
    (live : ((layoutPack s).model.scene s.color).Survives s.skip steps)
    (noJoin : ∀ d ∈ steps, (site s).label ((layoutPack s).model.edge d) = none) :
    Plain s color start goal := by
  let pack := layoutPack s
  induction walk with
  | stop => exact .same _
  | @go start goal step steps active _ ih =>
    have tail := ih (fun _ m => live _ (.tail _ m)) (fun _ m => noJoin _ (.tail _ m))
    have skip := live step (.head _)
    have no := noJoin step (.head _)
    obtain ⟨b,j,k,rfl,mate,role,diff,rfl⟩ := pack.model.mem_out.mp active
    obtain ⟨u,v,pair,rfl,rfl⟩ := pack.mate_spec.mp mate
    obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp pair
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mw
    let j := Pack.number (boundary l.pieces) u
    let k := Pack.number (boundary l.pieces) v
    have pos : pack.model.block j = i := pack.model.localSlot _ _ (used pack hi (present e).1)
    have pos' : pack.model.block k = i := pack.model.localSlot _ _ (used pack hi (present e).2)
    change Plain s color (pack.model.dest (Slots.code b j)) goal at tail
    change s.skip (pack.model.owner (pack.model.edge (Slots.code b j))) = false at skip
    change (site s).label (pack.model.edge (Slots.code b j)) = none at no
    rw [pack.model.dest_eq mate] at tail
    rw [pack.model.edge_eq mate] at no skip
    rw [Slots.owner,Slots.key_code] at skip
    have alive : s.skip i = false := by
      rcases Nat.le_total j k with h|h
      · rwa [Nat.min_eq_left h,pos] at skip
      · rwa [Nat.min_eq_right h,pos'] at skip
    change b = Slots.side s.color color (pack.model.block j) at role
    change s.color (pack.model.block j) ≠ color at diff
    rw [pos] at role diff
    change b = decide (s.color i < color) at role
    refine .step (u := u) (v := v) hi alive diff (by rw [← role];exact e) ?_ tail
    intro lt
    have eq : b = true := role.trans (decide_eq_true lt)
    rw [eq] at e no
    exact local_edge (s := s) hi e no

theorem project_outside (m : y ∈ s.retained) (mu : u ∈ y.1)
    (mj : j ∈ labelsOf (openings a.out u)) (mk : k ∈ labelsOf (openings a.out u))
    (path : Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
      (vertex (boundary l.pieces) j) (vertex (boundary l.pieces) k)) :
    Plain s (s.color y.2) (vertex (boundary l.pieces) j) (vertex (boundary l.pieces) k) := by
  obtain ⟨hi,alive,eq⟩ := index_of_row m
  let pack := layoutPack s
  obtain ⟨cost,lt,inside⟩ := in_row (node := vertex (boundary l.pieces)) (f := g.frame)
    (fun _ _ => row_old m mu) mj mk
  obtain ⟨steps,track,valid⟩ := path.walk pack
  have hit {j : Int} (h : j ∈ slotsOf a.out y.1) :=
    used pack hi (x := j) (eq.symm ▸ h)
  have close := (s.separated y.2 hi y.2 hi rfl alive _ (hit (included_slot mu mj))
    _ (hit (included_slot mu mk)) steps track valid).2
  have len := (x.short _ (block_live m mu)).2
  obtain ⟨_,es,sub,walk,_,quiet,_⟩ := close cost [] inside (by omega)
    (by simp) .nil (by simp)
  refine unpack walk (valid.sub sub) ?_
  intro step act
  cases ok : (site s).label (pack.model.edge step) with
  | none => rfl
  | some e =>
    have name : e ∈ ((site s).tags s.color).joins es :=
      List.mem_filterMap.mpr ⟨_,List.mem_map_of_mem act,ok⟩
    exact False.elim (List.not_mem_nil (quiet ▸ name))

end Sheet.Display
end Schedule
end BurntLimit.Rate
