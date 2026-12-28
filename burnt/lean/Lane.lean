import Splices
import Discard
import Tally
import Runs

/-!
Cost of one side of the signed schedule. Derive the number of visits
and original pieces from the cuts. After cutting chains and discarding
blocks, charge only the true openings and resulting directed bond losses.
-/
namespace BurntLimit.Payment
open Centers.Projection Batching Ledger Splices Tally

/-- A list of rows on each open or circular component. The two
permutations distinguish within-row contacts and between-row joins. -/
structure Lane (free goal links : Edges) (h W : Nat) where
  out : Int → Int
  splits : Edges
  paths : Group
  cycles : Group
  live : ∀ b ∈ paths ++ cycles, b.flatten ≠ []
  long : ∀ c ∈ cycles, h < c.length
  short : ∀ r ∈ (paths ++ cycles).flatten, r ≠ [] ∧ r.length ≤ W
  cuts : (openings out (paths ++ cycles).flatten.flatten ++ both splits).Perm (both free)
  contacts : ((paths ++ cycles).flatten.flatMap (internal out)).Perm (both goal)
  paired : (wires out paths cycles).Perm (both links)

variable {src : Word} {h W n R L : Nat} {free goal links kept base : Edges}

namespace Lane

variable (p : Lane free goal links h W)

def visits := (p.paths ++ p.cycles).flatten.flatten.length

theorem paid : p.visits + p.splits.length = free.length := by
  have t := p.cuts.length_eq
  rw [List.length_append,opened_size,both_length,both_length] at t
  unfold visits
  omega

theorem credits : (circuit p.out p.paths p.cycles).Perm (both goal ++ both links) :=
  (assembled p.out p.paths p.cycles).trans (p.contacts.append p.paired)

theorem path_count : p.paths.length + links.length + goal.length = p.visits := by
  have e := p.credits.length_eq
  rw [List.length_append,both_length,both_length] at e
  have := open_size p.out p.paths p.cycles p.live
  unfold visits
  omega

end Lane

private theorem dir_length (w : Word) : (directed w).length = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      rw [directed,List.length_cons,ih]
      simp

theorem bond_length (w : Word) : (bonds w).length = 2*(w.length - 1) := by
  rw [bonds,List.length_append,dir_length,dir_length]
  simp [flip,Nat.two_mul]

private theorem pieces_size (us : List Word) (ne : ∀ x ∈ us, x ≠ []) :
    (us.flatMap bonds).length + 2*us.length = 2*us.flatten.length := by
  induction us with
  | nil => rfl
  | cons x us ih =>
    specialize ih (fun _ m => ne _ (.tail _ m))
    have := List.length_pos_iff.mpr (ne x (.head _))
    rw [List.flatMap_cons,List.length_append,bond_length,List.length_cons,
      List.flatten_cons,List.length_append]
    omega

/-- The cuts initially separated are exactly the scheduled splits
and the cuts in discarded blocks. The other bonds remain inside pieces. -/
structure Layout (src : Word) (out : Int → Int) (splits : Edges) (drop : Group) where
  before : List Word
  after : List Word
  source : before.flatten = src
  live : ∀ x ∈ before, x ≠ []
  partition : (before.flatMap bonds ++ both splits ++ openings out drop.flatten.flatten).Perm
    (bonds src)
  order : (before.map blockKey).Perm (after.map blockKey)

variable {out : Int → Int} {splits : Edges} {drop keep : Group}

theorem Layout.start (l : Layout src out splits drop) :
    l.after.length ≤ 1 + splits.length + drop.flatten.flatten.length ∧
    Walk src l.after.flatten 0 l.after.length [] [] := by
  obtain ⟨i,path,cost⟩ := two_per_block l.order
  rw [l.source] at path
  obtain ⟨lost,new,len,le,bal⟩ := bond_loss path
  have eq := l.order.length_eq
  rw [List.length_map,List.length_map] at eq
  have b := l.partition.length_eq
  rw [List.length_append,List.length_append,both_length,opened_size,bond_length] at b
  have a := pieces_size l.before l.live
  rw [l.source] at a
  exact ⟨by omega, i,lost,new,by simpa using path,cost,by omega,by simpa using bal⟩

/-- A batch trace need only implement the surviving blocks and supply
the local packet bills for its full batches and tails. -/
def Staged (src : Word) (out : Int → Int) (keep : Group) (n h R L : Nat) : Prop :=
  ∃ dst packets, Runs.Charges n h R L keep.length packets ∧
    Walk src dst keep.flatten.flatten.length packets
      (openings out keep.flatten.flatten) (built out keep)

/-- All geometric data passed to the pruning and execution argument.
The test paths are specified before choosing which blocks to drop.
There is no bound here on the total flips, damage or discarded visits. -/
def CanRun (src : Word) (p : Lane free goal links h W) (n R L : Nat) : Prop :=
  ∀ gs : List Group, gs.map List.flatten = p.paths ++ p.cycles →
    (∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ h ∧ b.flatten.length ≤ h*W) →
    ∃ tests, Blocks.Outside h (h*W) gs.flatten.length tests ∧
      ∀ drop : Nat → Bool,
        (∀ i < gs.flatten.length, drop i = false → ∀ t ∈ tests i, ∃ j ∈ t, drop j = true) →
        ∃ l : Layout src p.out p.splits (Blocks.dropped gs.flatten drop),
          Staged l.after.flatten p.out (Blocks.kept gs.flatten drop) n h R L

theorem openings_perm {a b : Word} (h : a.Perm b) :
    (openings out a).Perm (openings out b) := h.flatMap_right _

theorem openings_cat (a b : Word) :
    openings out (a ++ b) = openings out a ++ openings out b := List.flatMap_append

def target (base fixed goal links : Edges) :=
  base ++ both fixed ++ both goal ++ both links

theorem Lane.cover (p : Lane free goal links h W)
    (inv : (bonds src).Perm (base ++ both kept ++ both free))
    (partition : (drop ++ keep).flatten.flatten.Perm (p.paths ++ p.cycles).flatten.flatten)
    {miss : Edges}
    (loss : (circuit p.out p.paths p.cycles).Perm (built p.out keep ++ miss)) :
    Supplies src (openings p.out keep.flatten.flatten) (built p.out keep)
      (target base kept goal links) miss := by
  have cuts := openings_perm (out := p.out) partition
  rw [List.flatten_append,List.flatten_append,openings_cat] at cuts
  refine ⟨both p.splits ++ openings p.out drop.flatten.flatten,?_⟩
  apply List.perm_iff_count.mpr
  intro x
  have a := List.perm_iff_count.mp inv x
  have b := List.perm_iff_count.mp p.cuts x
  have c := List.perm_iff_count.mp cuts x
  have d := List.perm_iff_count.mp (loss.symm.trans p.credits) x
  simp only [target,List.count_append] at a b c d ⊢
  omega

theorem nonempty_blocks {gs : List Group} (p : Lane free goal links h W)
    (split : gs.map List.flatten = p.paths ++ p.cycles)
    (short : ∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ h ∧ b.flatten.length ≤ h*W)
    (part : (drop ++ keep).Perm gs.flatten) : ∀ b ∈ keep, b.flatten ≠ [] := by
  intro b m
  have mem := part.mem_iff.mp (List.mem_append_right _ m)
  obtain ⟨r,mr⟩ := List.exists_mem_of_ne_nil _ (short _ mem).1
  have hr : r ∈ (p.paths ++ p.cycles).flatten := by
    rw [← split,← List.flatten_flatten]
    exact List.mem_flatten.mpr ⟨b,mem,mr⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (p.short _ hr).1
  exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨r,mr,hi⟩ : i ∈ b.flatten)

theorem num_blocks (keep : Group) (live : ∀ b ∈ keep, b.flatten ≠ []) :
    keep.length ≤ keep.flatten.flatten.length := by
  induction keep with
  | nil => simp
  | cons b keep ih =>
    have := List.length_pos_iff.mpr (live _ (.head _))
    specialize ih (fun x mx => live _ (.tail _ mx))
    rw [List.length_cons,List.flatten_cons,List.flatten_append,List.length_append]
    omega

/-- Execute one side. The three units of overhead per n/h in time
pay for extra starting pieces and packet rearrangements, after
subtracting the visits skipped by the discard. Directed misses also
charge opening the chains. -/
theorem Lane.execute (p : Lane free goal links h W)
    (inv : (bonds src).Perm (base ++ both kept ++ both free))
    (hp : 0 < h) (wp : 0 < W) (large : Runs.cutoff h R L ≤ n)
    (amount : free.length ≤ n) (run : CanRun src p n R L) :
    ∃ (dst : Word) (time : Nat) (damage extra : Edges), Path src dst time ∧
      time ≤ free.length + 2 + p.splits.length + 3*(n/h) ∧
      damage.length ≤ 4*(1+p.splits.length) + 14*(n/h) ∧
      (bonds dst ++ damage).Perm (target base kept goal links ++ extra) := by
  have paid := p.paid
  unfold visits at paid
  have total : (p.paths ++ p.cycles).flatten.flatten.length ≤ n := by omega
  obtain ⟨gs,split,short,count⟩ :=
    Blocks.divide_groups hp p.paths p.cycles p.long p.short total
  have eq : gs.flatten.flatten = (p.paths ++ p.cycles).flatten := by
    rw [List.flatten_flatten,split]
  obtain ⟨tests,ok,works⟩ := run gs split short
  obtain ⟨f,less,safe⟩ := Blocks.discard hp (Nat.mul_pos hp wp) gs.flatten tests ok
    (n := n) (by rw [eq]; exact total)
  let d := Blocks.dropped gs.flatten f
  let k := Blocks.kept gs.flatten f
  have part : (d ++ k).Perm gs.flatten := Blocks.partition _ _
  have partition := part.flatten.flatten
  rw [eq] at partition
  have sizes := partition.length_eq
  rw [List.flatten_append,List.flatten_append,List.length_append] at sizes
  have nd := nonempty_blocks p split short part
  have blocks := num_blocks _ nd
  have pc := part.length_eq
  rw [List.length_append] at pc
  obtain ⟨lost,loss,exactLoss⟩ := skipped p.out p.live split part nd
  obtain ⟨layout,dst,packets,bill,walk⟩ := works f safe
  change Runs.Charges n h R L k.length packets at bill
  change d.flatten.flatten.length ≤ n/h at less
  have cap := bill.bound hp large (by omega)
  obtain ⟨first,setup⟩ := layout.start
  change layout.after.length ≤ 1 + p.splits.length + d.flatten.flatten.length at first
  change Walk _ dst k.flatten.flatten.length packets (openings p.out k.flatten.flatten)
    (built p.out k) at walk
  have combined := setup.trans walk
  rw [Nat.zero_add,List.nil_append,List.nil_append] at combined
  obtain ⟨time,damage,extra,path,cost,tax,bal⟩ :=
    combined.pay (p.cover inv partition loss)
  exact ⟨dst,time,damage,extra,path,by omega,by omega,bal⟩

end BurntLimit.Payment
