import rate.RowByRow

/-!
The stock for one row at its class boundary keeps the permanent
bonds, earlier contacts, later cuts, and the row's own openings.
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

def bare (s : Sheet l g bounds d c) (y : Row) : Edges :=
  base ++ both kept ++
    Mounting.joins a.out (s.retained.filter (fun u => decide (s.color u.2 < s.color y.2))) ++
    Mounting.cuts a.out (s.retained.filter (fun u => decide (s.color y.2 < s.color u.2))) ++
    openings a.out (visit y)

end Sheet.Display
end Schedule
end BurntLimit.Rate
