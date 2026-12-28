import rate.Register

/-!
For a small group the input is one particular signed order. Do not
demand that an arbitrary order of the output pieces retains most
of its seams. Restrict every gate to states reached from the input
by a path with the indicated preparation allowance.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Boxes Runs Runs.Receipt
namespace Travel
open scoped Classical
variable {n h k r m a q d : Nat} {P Q : Layer} {s : Snapshot} {p : Point}

def Near (p : Point) (d : Nat) (x : Point) : Prop :=
  Transfer p x d

noncomputable def restrict (p : Point) (d : Nat) (P : Layer) : Layer where
  size := P.size
  states := P.states.filter (fun x => decide (Near p d (P.atState x)))
  distinct := P.distinct.filter _
  atState := P.atState

theorem mem : s ∈ (restrict p d P).states ↔ s ∈ P.states ∧ Near p d (P.atState s) := by
  simp [restrict]

noncomputable def gate (G : Gate n k r m a q P Q) (p : Point) (d : Nat) :
    Gate n k r m a q (restrict p d P) (restrict p (d+q) Q) where
  count := G.count
  size := G.size
  table := {
    out := G.table.out, row := G.table.row, width := G.table.width
    owner := G.table.owner, cutID := G.table.cutID, anchors := G.table.anchors
    determined := fun _ ms _ mt => G.table.determined _ (mem.mp ms).1 _ (mem.mp mt).1
  }
  stage := G.stage
  view := fun s ms =>
    let v := G.view s (mem.mp ms).1
    ⟨v.action,v.out,v.row,v.data,v.pieces,v.face,v.seen,v.ready⟩
  fixed := fun _ ms => G.fixed _ (mem.mp ms).1
  pool := fun _ ms => G.pool _ (mem.mp ms).1
  distinct := fun _ ms => G.distinct _ (mem.mp ms).1
  valid := fun _ ms => G.valid _ (mem.mp ms).1
  names := fun _ ms => G.names _ (mem.mp ms).1
  recover := fun _ ms => G.recover _ (mem.mp ms).1
  register := by
    intro s ms xs len once live bands us vs vis perm cap batch whole _ prep
    obtain ⟨is,src,ok,put⟩ :=
      G.register s (mem.mp ms).1 xs len once live us vs vis perm cap batch whole prep
    refine ⟨is,src,ok,?_⟩
    intro dest log
    obtain ⟨t,mt,word,anchors,earlier,steps,cut,make⟩ := put dest log
    refine ⟨t,mem.mpr ⟨mt,?_⟩,word,anchors,earlier,steps,cut,make⟩
    apply Transfer.trans (mem.mp ms).2
    have bill := ok.2.1
    have move := ok.1
    change Log _ src (G.table.Visits xs).reverse dest at log
    obtain ⟨y,hist,extra,last⟩ := log_batch batch ok.2.2
    obtain rfl := Register.determined (move.path.keeps_valid (G.valid _ (mem.mp ms).1)) log hist
    obtain ⟨lost,new,sz,tax,first⟩ := bond_loss move.path
    apply Transfer.of_walk _ steps cut make
    refine ⟨is.length,lost,new++extra,?_,by omega,by omega,List.perm_iff_count.mpr ?_⟩
    · rw [word,Nat.add_comm]
      have path := log.path
      rw [List.length_reverse] at path
      exact move.path.trans path
    · intro l
      rw [word]
      have aa := List.perm_iff_count.mp first l
      have bb := List.perm_iff_count.mp last l
      simp only [List.count_append] at aa bb ⊢
      omega

theorem shrink (e : Sweep n k r m P Q) (p : Point) (d : Nat) :
    Sweep n k r m (restrict p d P) (restrict p (d+r*m) Q) := by
  induction e generalizing d with
  | nil size => exact .nil size
  | @cons _ _ _ l G _ ih =>
    rw [show d+r*(l+1) = d+r+r*l by rw [Nat.mul_succ];omega]
    exact .cons (gate G p d) (ih _)

theorem start (e : Sweep n k r m P Q) (ms : s ∈ P.states) (eq : P.atState s = p) :
    ∃ U V : Layer, s ∈ U.states ∧ U.atState s = p ∧ Sweep n k r m U V ∧
      ∀ t ∈ V.states, t ∈ Q.states ∧ V.atState t = Q.atState t ∧ Near p (r*m) (V.atState t) := by
  have act := shrink e p 0
  rw [Nat.zero_add] at act
  refine ⟨_,_,mem.mpr ⟨ms,?_⟩,eq,act,fun _ mt => ⟨(mem.mp mt).1,rfl,(mem.mp mt).2⟩⟩
  rw [eq]
  exact Transfer.stay _

end Travel
end BurntLimit.Rate
