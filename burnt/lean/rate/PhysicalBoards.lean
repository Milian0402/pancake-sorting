import rate.SnapshotAt
import rate.Replies

/-! Assemble the entire family of provisional graphs using one local response table. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Batching.Band} {rows : List Row} {y z : Row} {b c : Batching.Band}
    {u w : Word} {x a : Int} {i j : Nat}

open Freezing
variable {L : Nat} {D : Freezing.Data h L rows.length r} {v : State}
    {H : Holders bands rows ps}

theorem board (real : Scan.Pieces ps) (H : Holders bands rows ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows)
    (inside : ps.flatten.map Int.natAbs ⊆ List.range' 1 n)
    (I : Indexing H D) (sub : D.good.Sublist (Scan.seams ps.reverse))
    (ports : (Scan.ports D.good).Nodup)
    (graph : ∀ x y, (x,y) ∈ fixed ++ Mounting.joins out rows ++ cuts out rows →
      D.ground.Route x.natAbs y.natAbs 1 []) :
    ∃ S : Signals, ∃ B : Boards n D S, ∀ v, ∀ m : v ∈ draw D.ws,
      Anchored (B v m) out fixed bands rows := by
  let A (v : State) (t : Nat) := Classical.choice (snapshot real H stock common inside I sub graph v t)
  let R (v : State) (_ : v ∈ draw D.ws) (t : Nat) := (A v t).R
  have localRule : ∀ v m w u t a b c, (R v m t).bond a b → (R w u t).bond a c →
      (H.owner a.1).map v = (H.owner a.1).map w → b = c := by
    intro v m w u t a b c old next eq
    obtain ⟨x,y,hit,rfl,rfl⟩ := ((A v t).describes a b).mp old
    have same := (local_bond real H stock common hit).2 w (by
      simpa only [Freezing.decode,Int.natAbs_neg] using eq)
    exact (R w u t).unique (((A w t).describes _ _).mpr ⟨_,_,same,rfl,rfl⟩) next
  obtain ⟨S,own,step,seam⟩ := replies D H.owner R ports
    (fun v _ t => (A v t).free) localRule (fun e m a b j i o _ => I.eligible e m a b j i o)

  have uniform (v : State) (t : Nat) (a b : Slot) (edge : (A v t).R.bond a b) :
      S.owner a.1 = S.owner b.1 := by
    obtain ⟨x,y,h,rfl,rfl⟩ := ((A v t).describes _ _).mp edge
    simpa only [own,Freezing.decode,Int.natAbs_neg] using (local_bond real H stock common h).1
  let B : Boards n D S := fun v m t =>
    ⟨(A v t).R,(A v t).piece,(A v t).rank,(A v t).old,(A v t).within,(A v t).rise,ports,
      fun a ma => inside (port_item real _ sub ma),(A v t).free,
      fun a ma => by rw [own];exact I.assigned real a ma,
      fun i j o => H.bounded (own ▸ o),(A v t).apart,uniform v t,step v m t,seam v t⟩
  refine ⟨S,B,fun v m => ⟨whenRow rows v,?_,?_,?_⟩⟩
  · intro y my
    exact below m (number (List.idxOf_lt_length_iff.mpr my))
  · intro t _ a b hit
    exact ((A v t).describes _ _).mpr ⟨a,b,hit,rfl,rfl⟩
  · exact fun t _ => I.active v t

end Mounting
end BurntLimit.Rate
