import rate.Outside

/-!
The actual separated blocks at a given cut of the shared clock, with
their starting pieces. Construct these before assuming any subround
implementation. The second use is to reduce WorkOrder to local play
on such a layout.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs ys : Word} {h i j N : Nat} {red blue E F base more kept : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {x : Trim a} {y : Trim b} {ds la lb : Word}
    {hs : History} {c : Int → Nat} {gs : List Group}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

structure Sheet (l : Displayed xs x more base kept) (g : Graph x (boundary l.pieces) ds)
    (bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length)
    (d : x.Routing (connections (label ds) hs)) (c : Int → Nat) where
  groups : List Group
  split : groups.map List.flatten = d.paths ++ d.cycles
  short : ∀ b ∈ groups.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h
  ranks : Classes.Numbered a.out groups.flatten h c
  color : Nat → Nat
  skip : Nat → Bool
  order : Scene.Refines (Classes.assign a.out groups.flatten c) color groups.flatten.length
  cap : ∀ j < groups.flatten.length, color j < refinedClasses h
  separated :
    let pack := packed l split short
    let pos := place g pack bounds (opening split).subset (included split short)
    Separated pack.model pos color skip
  cost : (dropped groups.flatten skip).flatten.flatten.length ≤ xs.length/h
  layout : Layout xs a.out (x.separated more) (dropped groups.flatten skip)
  initial : layout.after = layout.before
  inventory : (layout.before.flatMap bonds).Perm
    (base ++ both kept ++ openings a.out (Blocks.kept groups.flatten skip).flatten.flatten)

namespace Sheet
variable (s : Sheet l g bounds d c)

def blocks := s.groups.flatten
def retained := s.blocks.zipIdx.filter (fun z => !s.skip z.2)

theorem apart (hi : i < s.blocks.length) (hj : j < s.blocks.length)
    (same : s.color i = s.color j) (live : s.skip i = false)
    {z u : Int} (mz : z ∈ slotsOf a.out s.blocks[i]) (mu : u ∈ slotsOf a.out s.blocks[j])
    (path : Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color i)
      (vertex (boundary l.pieces) z) (vertex (boundary l.pieces) u)) : i = j :=
  isolated (packed l s.split s.short) s.separated hi hj same live mz mu path

theorem earlier (hi : i < s.blocks.length) (hj : j < s.blocks.length)
    {z u : Int} (mz : z ∈ slotsOf a.out s.blocks[i]) (mu : u ∈ slotsOf a.out s.blocks[j])
    (lt : c z < c u) : s.color i < s.color j :=
  Classes.earlier s.ranks s.order hi hj mz mu lt

theorem synchrony (hi : i < s.blocks.length) (hj : j < s.blocks.length)
    {z u : Int} (mz : z ∈ slotsOf a.out s.blocks[i]) (mu : u ∈ slotsOf a.out s.blocks[j])
    (eq : s.color i = s.color j) : c z = c u := by
  rcases Nat.lt_trichotomy (c z) (c u) with a|a|a
  · exact False.elim (Nat.ne_of_lt (s.earlier hi hj mz mu a) eq)
  · exact a
  exact False.elim (Nat.ne_of_lt (s.earlier hj hi mu mz a) eq.symm)

theorem pieces : s.layout.before.length ≤ 1 + (x.separated more).length + xs.length/h := by
  have t := s.layout.start.1
  rw [s.initial] at t
  exact Nat.le_trans t (Nat.add_le_add_left s.cost _)

theorem construct (l : Displayed xs x more base kept) (g : Graph x (boundary l.pieces) ds)
    (bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length)
    (d : x.Routing (connections (label ds) hs)) (hp : 0 < h)
    (inv : (bonds xs).Perm (base ++ both kept ++ both (red ++ more)))
    (amount : (red ++ more).length ≤ xs.length)
    (time : Classes.Same c (red ++ E))
    (joined : Classes.Same c (connections (label ds) hs))
    (cap : ∀ z, c z < numClasses h)
    (safe : Sparse g.frame (Rate.radius h) hs) :
    ∃ t : Sheet l g bounds d c, t.blocks.length ≤ d.paths.length + 2*(xs.length/h) := by
  let p := x.lane more d
  have paid := p.paid
  unfold Lane.visits at paid
  have total : (p.paths ++ p.cycles).flatten.flatten.length ≤ xs.length := by omega
  have long (z) (mz : z ∈ p.cycles) : h < z.flatten.length := by
    have row : ∀ x ∈ z, x ≠ [] ∧ x.length ≤ h :=
      fun x mx => p.short x (List.mem_flatten.mpr ⟨_,List.mem_append_right _ mz,mx⟩)
    exact Nat.lt_of_lt_of_le (p.long _ mz) (flatten_bounds row).1
  obtain ⟨gs,split,short,count⟩ :=
    divide_groups hp p.paths p.cycles long p.short total
  have eq : gs.flatten.flatten = (p.paths ++ p.cycles).flatten := by
    rw [List.flatten_flatten,split]
  change gs.map List.flatten = d.paths ++ d.cycles at split
  have numbered := Classes.numbered time joined cap split short
  let pack := packed l split short
  let pos := place g pack bounds (opening split).subset (included split short)
  obtain ⟨color,skip,refines,small,less,clear⟩ :=
    Rate.select hp (by omega : 0 < 2*h) gs.flatten (n := xs.length) (by rw [eq]; exact total)
      pack.model _ numbered.1 pos safe (Nat.le_refl _)
  have part := (Blocks.partition gs.flatten skip).flatten.flatten
  rw [eq] at part
  obtain ⟨layout,initial,stock⟩ := p.layout inv part
  exact ⟨⟨gs,split,short,numbered,color,skip,refines,small,clear,less,layout,initial,stock⟩,count⟩

theorem work (time : Classes.Same c (red ++ E))
    (joined : Classes.Same c (connections (label ds) hs))
    (cap : ∀ z, c z < numClasses h)
    (play : ∀ s : Sheet l g bounds d c, Stages a.out xs.length h s.retained s.color s.layout.before) :
    WorkOrder l g bounds d (Stages a.out xs.length h) := by
  intro gs split short
  have numbered := Classes.numbered time joined cap split short
  refine ⟨_,numbered.1,?_⟩
  intro color skip ref few sep cost k lay eq inv
  exact play ⟨gs,split,short,numbered,color,skip,ref,few,sep,cost,lay,eq,inv⟩

end Sheet

end Schedule
end BurntLimit.Rate
