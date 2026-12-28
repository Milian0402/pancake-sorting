import rate.TotalBlocks
import rate.ShortHorizon
import StartPieces
import Routing

/-!
Quantitative execution of one side. The batching hypothesis concerns
only the surviving blocks in their separated classes. It charges A
packets per surviving block plus A times the size allowance n/h.
The starting order, discarded visits, opened joins and directed bond
losses are charged separately below.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment

variable {src : Word} {h n g A : Nat} {free goal links kept base : Edges}
    {frame : Frame} {hs : History}

def radius (h : Nat) := horizon h (2*h) + 2*(2*h)

theorem reach (h : Nat) : 2*(h*h) ≤ radius h + 1 := by
  have t := Nat.mul_le_mul_right (2*h)
    (Nat.le_mul_of_pos_right (2*h) (by omega : 0 < (8*h*(2*h)).log2+1))
  unfold radius horizon
  rw [show 2*h*(2*h) = 4*(h*h) by grind] at t
  omega

theorem radius_le (hp : 0 < h) : radius h ≤ 28*h^2*(h.log2 + 1) := by
  have h2 : h ≤ h^2*(h.log2+1) := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) h)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos h.log2))
  have hl := horizon_le hp
  rw [Nat.mul_assoc 24] at hl
  rw [radius,Nat.mul_assoc 28]
  omega

/-- Distinct surviving blocks in a class have no outside connection.
Every return to a support has a short representative using no joins. -/
def Separated {m : Nat} (f : Slots m (2*h)) (p : f.Placement frame hs)
    (color : Nat → Nat) (drop : Nat → Bool) : Prop :=
  let s := f.scene color
  ∀ i < m, ∀ j < m, color i = color j → drop i = false →
    ∀ x ∈ f.used i, ∀ y ∈ f.used j, ∀ ds, s.Walk (color i) (f.item x) (f.item y) ds →
      s.Survives drop ds →
      i = j ∧ ∀ k js, Route frame (f.item x) (f.item y) k js → k ≤ 2*(2*h) →
        (∀ e ∈ js, f.owner (p.name e) = i) → js.Nodup → js ⊆ hs →
        js = [] ∧ ∃ es : List Nat, es.Sublist ds ∧
          s.Walk (color i) (f.item x) (f.item y) es ∧ es.length < horizon h (2*h) ∧
          (p.tags color).joins es = [] ∧ Route frame (f.item x) (f.item y) es.length []

/-- The quantitative batching estimate, needed only on a
signed order of the actual starting pieces. -/
def Batched (before : List Word) (out : Int → Int) (keep : Group) (n h A : Nat) : Prop :=
  ∃ (after : List Word) (dst : Word) (packets : Nat),
    (before.map blockKey).Perm (after.map blockKey) ∧
    packets ≤ A*(keep.length + n/h) ∧
    Walk after.flatten dst keep.flatten.flatten.length packets
      (openings out keep.flatten.flatten) (built out keep)

/-- Local transitions can cover any number of consecutive blocks,
including an empty group for a restart. -/
def BatchStep (out : Int → Int) (src dst : Word) (bs : Group) (q : Nat) : Prop :=
  Walk src dst bs.flatten.flatten.length q (openings out bs.flatten.flatten) (built out bs)

variable {out : Int → Int} {mid dst : Word} {bs cs : Group} {q r : Nat}

/-- Execute one packet preparation followed by its visible batch. -/
theorem BatchStep.of_packets {us vs : List (List Word)}
    (vis : Visible us.flatten src) (perm : (us.map key).Perm (vs.map key))
    (batch : Batch out vs.flatten (bs.map List.flatten)) :
    ∃ dst, BatchStep out src dst bs vs.length := by
  have act := Walk.ofProgram (Program.pack perm (Program.ofBatch batch)) vis
  have cut : (bs.map List.flatten).flatMap (openings out) =
      openings out bs.flatten.flatten := by
    clear act batch
    induction bs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.flatMap_cons,ih,List.flatten_cons,List.flatten_append,openings_cat]
  rw [cut,← List.flatten_flatten,Nat.add_zero,List.flatMap_map] at act
  exact act

theorem BatchStep.append (first : BatchStep out src mid bs q)
    (second : BatchStep out mid dst cs r) :
    BatchStep out src dst (bs ++ cs) (q+r) := by
  unfold BatchStep built at *
  rw [List.flatten_append,List.flatten_append,List.length_append,openings_cat,List.flatMap_append]
  exact first.trans second

/-- Executing the surviving blocks in another order does not change
the multiset of cuts opened or contacts requested. -/
theorem Batched.of_steps {after before : List Word}
    (start : (before.map blockKey).Perm (after.map blockKey))
    (perm : bs.Perm cs) (steps : BatchStep out after.flatten dst bs q)
    (bill : q ≤ A*(cs.length + n/h)) :
    Batched before out cs n h A := by
  obtain ⟨t,damage,extra,path,cost,tax,bal⟩ := steps
  have visits := perm.flatten.flatten
  rw [visits.length_eq] at path
  have cuts := openings_perm (out := out) visits
  have made : (built out bs).Perm (built out cs) := perm.flatMap_right _
  exact ⟨after,dst,q,start,bill,t,damage,extra,path,cost,tax,
    ((cuts.symm.append_left _).append_right _).trans
      (bal.trans ((made.append_left _).append_right _))⟩

/-- Provide a placement for any allowed packing. After refining the
colors and deleting blocks, the batches may use the resulting order,
the surviving supports and the actual uncut starting inventory. -/
def Present (src : Word) (p : Lane free goal links h h) (base kept : Edges)
    (frame : Frame) (hs : History) (n A : Nat) : Prop :=
  ∀ gs : List Group, gs.map List.flatten = p.paths ++ p.cycles →
    (∀ x ∈ gs.flatten, x ≠ [] ∧ x.length ≤ 2*h ∧ x.flatten.length ≤ 2*h) →
    ∃ (f : Slots gs.flatten.length (2*h)) (pos : f.Placement frame hs) (cls : Nat → Nat)
      (C : Nat), (∀ i < gs.flatten.length, cls i < C) ∧
      ∀ color skip, Scene.Refines cls color gs.flatten.length →
        (∀ i < gs.flatten.length, color i < C * palette (horizon h (2*h)) (2*h)) →
        Separated f pos color skip →
        (dropped gs.flatten skip).flatten.flatten.length ≤ n/h →
        let k := Blocks.kept gs.flatten skip
        ∀ l : Layout src p.out p.splits (dropped gs.flatten skip), l.after = l.before →
          (l.before.flatMap bonds).Perm (base ++ both kept ++ openings p.out k.flatten.flatten) →
          Batched l.before p.out k n h A

/-- Execute all retained visits. Every omitted visit saves one step
but may add an initial piece. The exact splice identity cancels the
path count when bounding the damage from opening and dropping blocks. -/
theorem execute (p : Lane free goal links h h)
    (inv : (bonds src).Perm (base ++ both kept ++ both free))
    (hp : 0 < h) (amount : free.length ≤ n)
    (safe : Sparse frame g hs) (room : radius h ≤ g)
    (plan : Present src p base kept frame hs n A) :
    ∃ (dst : Word) (time : Nat) (damage extra : Edges), Path src dst time ∧
      time ≤ free.length + 2 + p.splits.length + n/h + 2*A*(p.paths.length + 3*(n/h)) ∧
      damage.length ≤ 4*(1+p.splits.length) + 10*(n/h) + 4*A*(p.paths.length + 3*(n/h)) ∧
      (bonds dst ++ damage).Perm (target base kept goal links ++ extra) := by
  have paid := p.paid
  unfold Lane.visits at paid
  have total : (p.paths ++ p.cycles).flatten.flatten.length ≤ n := by omega
  have long (c) (mc : c ∈ p.cycles) : h < c.flatten.length := by
    have row : ∀ x ∈ c, x ≠ [] ∧ x.length ≤ h :=
      fun x mx => p.short x (List.mem_flatten.mpr ⟨_,List.mem_append_right _ mc,mx⟩)
    exact Nat.lt_of_lt_of_le (p.long _ mc) (flatten_bounds row).1
  obtain ⟨gs,split,short,count⟩ :=
    divide_groups hp p.paths p.cycles long p.short total
  have eq : gs.flatten.flatten = (p.paths ++ p.cycles).flatten := by
    rw [List.flatten_flatten,split]
  obtain ⟨f,pos,cls,C,bound,stage⟩ := plan gs split short
  obtain ⟨color,skip,refines,small,less,clear⟩ :=
    select hp (by omega : 0 < 2*h) gs.flatten (n := n) (by rw [eq]; exact total)
      f cls bound pos safe room
  let d := dropped gs.flatten skip
  let k := Blocks.kept gs.flatten skip
  have part : (d ++ k).Perm gs.flatten := Blocks.partition _ _
  have partition := part.flatten.flatten
  rw [eq] at partition
  have sizes := partition.length_eq
  rw [List.flatten_append,List.flatten_append,List.length_append] at sizes
  have live (b) (mb : b ∈ k) : b.flatten ≠ [] := by
    have m := part.mem_iff.mp (List.mem_append_right _ mb)
    obtain ⟨r,mr⟩ := List.exists_mem_of_ne_nil _ (short _ m).1
    have hr : r ∈ (p.paths ++ p.cycles).flatten := by
      rw [← eq]
      exact List.mem_flatten.mpr ⟨_,m,mr⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (p.short _ hr).1
    exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨r,mr,hi⟩ : i ∈ b.flatten)
  obtain ⟨lost,loss,exactLoss⟩ := skipped p.out p.live split part live
  obtain ⟨l,order,stock⟩ := p.layout inv partition
  obtain ⟨after,dst,packets,perm,bill,walk⟩ :=
    stage color skip refines small clear less l order stock
  let layout : Layout src p.out p.splits d := {l with after := after, order := perm}
  obtain ⟨first,setup⟩ := layout.start
  change after.length ≤ 1 + p.splits.length + d.flatten.flatten.length at first
  change Walk src after.flatten 0 after.length [] [] at setup
  change Walk after.flatten dst k.flatten.flatten.length packets
    (openings p.out k.flatten.flatten) (built p.out k) at walk
  have combined := setup.trans walk
  rw [Nat.zero_add,List.nil_append,List.nil_append] at combined
  obtain ⟨time,damage,extra,path,cost,tax,bal⟩ :=
    combined.pay (p.cover inv partition loss)
  have pc := part.length_eq
  rw [List.length_append] at pc
  change packets ≤ A*(k.length + n/h) at bill
  change d.flatten.flatten.length ≤ n/h at less
  have cap : packets ≤ A*(p.paths.length + 3*(n/h)) :=
    Nat.le_trans bill (Nat.mul_le_mul_left _ (by omega))
  refine ⟨dst,time,damage,extra,path,?_,?_,bal⟩
  · rw [Nat.mul_assoc 2 A]
    omega
  · rw [Nat.mul_assoc 4 A]
    omega

end BurntLimit.Rate
