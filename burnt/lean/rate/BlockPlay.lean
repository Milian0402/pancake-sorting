import rate.Shield
import rate.StripColor
import rate.ReferenceBands

/-! The only test needed on a sheet is playability of one block in its own class inventory. -/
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
    (z : Checkpoint p fixed done (rows::todo) q bnd)
open Register Freezing Clocks

open Mounting
variable {r : Nat} {code : List BandEntry}

variable {y : Row}

def Reference (s : Sheet l g bounds d c) (y : Row) (ps : Chain) :=
  Scan.Pieces ps ∧ (ps.flatten.map Int.natAbs).Perm (xs.map Int.natAbs) ∧
  (ps.flatMap bonds).Perm (bare s y)

def Playable (s : Sheet l g bounds d c) :=
  ∀ y ∈ s.retained, ∀ ps, Reference s y ps → ∃ bs, Shows a.out (visit y) ps bs

theorem choose_block (act : Playable s) (m : y ∈ s.retained) :
    ∃ bs, Working a.out (visit y) bs ∧ ∀ ps, Reference s y ps → Shows a.out (visit y) ps bs := by
  by_cases live : ∃ ps, Reference s y ps
  · obtain ⟨ps,ref⟩ := live
    obtain ⟨bs,ok⟩ := act y m ps ref
    refine ⟨bs,ok.1,?_⟩
    intro qs here
    have eq := same_pieces ref.1 here.1 (ref.2.1.trans here.2.1.symm) (ref.2.2.trans here.2.2.symm)
    obtain ⟨work,f,span,nd,cover⟩ := ok
    exact ⟨work,f,span,nd,List.Subset.trans cover eq.subset⟩
  obtain ⟨bs,work⟩ := default_working a.out (visit y) (s.data m).2.1 (s.data m).2.2.1
  exact ⟨bs,work,fun ps ok => (live ⟨ps,ok⟩).elim⟩

theorem install (my : y ∈ rows) (chosen : ∀ ps, Reference s y ps →
    Shows a.out (visit y) ps (p.bands y)) : Located p.bands z.pieces [y] := by
  obtain ⟨us,real,eq,inv,sub⟩ := strip z my
  have lab : (us.flatten.map Int.natAbs).Perm (xs.map Int.natAbs) := by
    rw [eq,z.stack];exact z.names
  have cover : openings a.out (visit y) ⊆ z.pieces.flatMap bonds :=
    List.Subset.trans (List.subset_append_right _ _) sub
  have keep : ∀ w ∈ z.pieces, ∀ j ∈ slotsOf a.out y.1, j.natAbs ∈ w.map Int.natAbs →
      blockKey w ∈ us.map blockKey := by
    intro w mw j mj inside
    apply Register.intact z.real real (by rw [eq]) _ mw
    · exact List.Subset.trans (shield z my mw mj inside) inv.symm.subset
    · exact List.map_subset _ (List.Subset.trans inv.subset sub)
  obtain ⟨_,f,span,nd,all⟩ := transfer (chosen _ ⟨real,lab,inv⟩) real z.real cover keep
  refine ⟨fun _ => f,?_,?_⟩
  · intro j m
    rw [List.mem_singleton.mp m]
    exact span
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using And.intro nd all

theorem Playable.shown (act : Playable s) (labels : xs.map Int.natAbs ⊆ List.range' 1 xs.length) :
    s.Shown := by
  intro fixed
  let bs (y : Row) := if m : y ∈ s.retained then (choose_block act m).choose else []
  have ok (y : Row) (m : y ∈ s.retained) :
      Working a.out (visit y) (bs y) ∧ ∀ ps, Reference s y ps → Shows a.out (visit y) ps (bs y) := by
    rw [show bs y = _ from dif_pos m]
    exact (choose_block act m).choose_spec
  let p : Display s := ⟨bs,fun y m => (ok y m).1.used,
    fun y m => (ok y m).1.safe,fun y m => (ok y m).1.play⟩
  refine ⟨p,Placed.starts labels ?_⟩
  intro done rows todo q bnd z
  exact combine z (fun y m => install z m (ok y ((at_class z).used m)).2)

end Sheet.Display
end Schedule
end BurntLimit.Rate
