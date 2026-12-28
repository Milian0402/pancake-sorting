import rate.PhysicalSeries

/-!
A concrete sequence of displays can choose one reference decomposition at
each handoff. Its exposed bands depend only on the unoriented pieces, and
any other end stock has those same pieces in some signed order.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {n k r t : Nat} {H ids : List Nat} {ps qs rows : Chain} {fixed : Edges}
    {out : Int → Int} {row : Nat → Word}

inductive Script (n k r : Nat) (out : Int → Int) :
    List Nat → Chain → Chain → Nat → Prop
  | one {H ps fixed ids row : _} (first : Start n k r H ps fixed ids out row) :
      Script n k r out H ps (ids.map row) 1
  | more {H ps fixed ids row rows t : _} (first : Start n k r H ps fixed ids out row)
      (qs : Chain) (handoff : EndStock ps fixed ids out row qs)
      (rest : Script n k r out (H ++ ids) qs rows t) :
      Script n k r out H ps (ids.map row ++ rows) (t+1)

theorem Start.transport (first : Start n k r H ps fixed ids out row)
    (q : Scan.Pieces qs)
    (labels : (ps.flatten.map Int.natAbs).Perm (qs.flatten.map Int.natAbs))
    (stock : (ps.flatMap bonds).Perm (qs.flatMap bonds)) :
    Start n k r H qs fixed ids out row ∧ ps.length = qs.length := by
  obtain ⟨data,o⟩ := first.showBands
  have kin := same_pieces o.start q labels stock
  have size := labels.length_eq
  rw [List.length_map,List.length_map] at size
  refine ⟨⟨first.live,size ▸ first.size,first.order,data,q,stock.symm.trans o.stock,
    o.work,o.same,o.distinct,List.Subset.trans o.whole kin.subset⟩,?_⟩
  simpa only [List.length_map] using kin.length_eq

theorem Rounds.transport (act : Rounds n k r out H ps rows t)
    (q : Scan.Pieces qs)
    (labels : (ps.flatten.map Int.natAbs).Perm (qs.flatten.map Int.natAbs))
    (stock : (ps.flatMap bonds).Perm (qs.flatMap bonds)) :
    Rounds n k r out H qs rows t := by
  cases act with
  | one first => exact .one (first.transport q labels stock).1
  | more first rest =>
    obtain ⟨start,num⟩ := first.transport q labels stock
    refine .more start ?_
    intro zs last
    obtain ⟨z,count,items,inv⟩ := last
    exact rest zs ⟨z,by rw [num]; exact count,items.trans labels.symm,inv⟩

theorem Script.compile (act : Script n k r out H ps rows t) :
    Rounds n k r out H ps rows t := by
  induction act with
  | one first => exact .one first
  | more first qs handoff _ ih =>
    refine .more first ?_
    intro zs last
    exact ih.transport last.1 (handoff.2.2.1.trans last.2.2.1.symm)
      (handoff.2.2.2.trans last.2.2.2.symm)

end BurntLimit.Rate.Register
