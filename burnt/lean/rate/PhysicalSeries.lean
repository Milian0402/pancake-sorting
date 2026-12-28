import rate.SingleRound

/-!
Run each subround from its initial display. At handoff only the
new stock of bonds, the item labels and the piece count matter.
The layer construction and all of its processed subsets are internal.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Runs Boxes
namespace Register
variable {ids done : List Nat} {ps qs : Chain} {fixed : Edges}
    {out : Int → Int} {row : Nat → Word} {words : Nat → Chain} {i j : Nat}
    {u w : Word} {r : Nat} {data : Tiles.Data}

variable {n k t : Nat} {H : List Nat} {rows : Chain} {B : Book}

/-- A physical presentation before any subset of these rows is visited. -/
structure Start (n k r : Nat) (H : List Nat) (ps : Chain) (fixed : Edges)
    (ids : List Nat) (out : Int → Int) (row : Nat → Word) : Prop where
  live : ids ≠ []
  size : ps.flatten.length ≤ n
  order : (H ++ ids).Sublist (List.range k)
  showBands : ∃ data : Tiles.Data, Opening ps fixed ids out row r data

def EndStock (ps : Chain) (fixed : Edges) (ids : List Nat)
    (out : Int → Int) (row : Nat → Word) (qs : Chain) :=
  Scan.Pieces qs ∧ qs.length = ps.length+ids.length ∧
  (qs.flatten.map Int.natAbs).Perm (ps.flatten.map Int.natAbs) ∧
  (qs.flatMap bonds).Perm (fixed ++ (ids.map row).flatMap (internal out))

theorem Start.compile (start : Start n k r H ps fixed ids out row)
    (v : Nat) (cuts made : Edges) :
    ∃ B : Book, Presented n k r H B ∧ B.ids = ids ∧ B.origin = ps ∧
      B.row = row ∧ B.out = out ∧ B.later = v ∧ B.cuts = cuts ∧ B.made = made ∧
      EndStock ps fixed ids out row (B.pieces B.ids) := by
  obtain ⟨data,opening⟩ := start.showBands
  obtain ⟨B,part,es,origin,rs,dir,time,o,u⟩ :=
    opening.present start.size start.live start.order v cuts made
  refine ⟨B,part,es,origin,rs,dir,time,o,u,?_⟩
  obtain ⟨s,m⟩ := part.nonempty
  have ms := (Carry.member H m).1
  obtain ⟨_,⟨len,fit,size⟩,_⟩ := B.member.mp ms
  rw [B.completed ms] at len fit size
  have labels := fit.2.1.trans part.first.2.1.symm
  have inv := part.first.2.2
  have none : B.pending [] = B.ids := by simp [Book.pending]
  have no : B.pending B.ids = [] := List.eq_nil_of_length_eq_zero len
  rw [Book.stock,none,show B.created [] = [] from rfl,List.append_nil,origin,
    Book.opened,es,rs,dir] at inv
  have uniq := (List.perm_append_right_iff _).mp (inv.symm.trans opening.stock)
  have last := fit.2.2
  rw [Book.stock,no,show B.opened [] = [] from rfl,List.append_nil,Book.created] at last
  rw [origin] at labels
  rw [origin,es] at size
  refine ⟨fit.1,by rw [es];exact size,labels,?_⟩
  apply last.trans
  rw [es,rs,dir]
  exact uniq.append_right _

inductive Rounds (n k r : Nat) (out : Int → Int) :
    List Nat → Chain → Chain → Nat → Prop
  | one {H ps fixed ids row : _} (first : Start n k r H ps fixed ids out row) :
      Rounds n k r out H ps (ids.map row) 1
  | more {H ps fixed ids row rows t : _} (first : Start n k r H ps fixed ids out row)
      (rest : ∀ qs, EndStock ps fixed ids out row qs →
        Rounds n k r out (H ++ ids) qs rows t) :
      Rounds n k r out H ps (ids.map row ++ rows) (t+1)

theorem Rounds.compile (act : Rounds n k r out H ps rows t)
    (v : Nat) (cuts made : Edges) :
    ∃ B Q, Series n k r H B t rows.length Q ∧ B.origin = ps ∧
      Due B (rows.flatten.length+v) (rows.flatMap (openings out) ++ cuts)
        (rows.flatMap (internal out) ++ made) ∧
      ∀ s ∈ Q.states, (Q.atState s).visits = v ∧ (Q.atState s).cuts = cuts ∧
        (Q.atState s).made = made := by
  induction act with
  | @one H ps fixed ids row first =>
    obtain ⟨B,part,es,origin,rs,dir,time,o,u,_⟩ := first.compile v cuts made
    have bill : Due B ((ids.map row).flatten.length+v)
        ((ids.map row).flatMap (openings out) ++ cuts)
        ((ids.map row).flatMap (internal out) ++ made) := by
      constructor <;> simp only [Book.opened,Book.created,es,rs,dir,time,o,u] <;> exact .refl _
    refine ⟨B,finish H B,?_,origin,bill,?_⟩
    · rw [List.length_map,← es]
      exact .last part
    intro s m
    have e := (part.last (p := ⟨[],_,_,_⟩) bill m).2
    exact ⟨e.1.trans time,e.2.1.trans o,e.2.2.trans u⟩
  | @more H ps fixed ids row rows t first _ ih =>
    obtain ⟨B,part,es,origin,rs,dir,time,o,u,last⟩ :=
      first.compile (rows.flatten.length+v) (rows.flatMap (openings out) ++ cuts)
        (rows.flatMap (internal out) ++ made)
    obtain ⟨C,Q,plan,eq,bill,settled⟩ := ih _ last
    have hand : Follows B C := ⟨eq,by rw [time,o,u];exact bill⟩
    refine ⟨B,Q,?_,origin,?_,settled⟩
    · rw [List.length_append,List.length_map,← es]
      rw [← es] at plan
      exact .more part hand plan
    constructor <;> simp only [List.flatten_append,List.length_append,Book.opened,Book.created,
      List.flatMap_append,List.append_assoc,Nat.add_assoc,es,rs,dir,time,o,u] <;> exact .refl _

end Register
end BurntLimit.Rate
