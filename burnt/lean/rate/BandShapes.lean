import rate.GapAction
import rate.ComponentOrder

/-!
Serialize visit indices, relative directions and band breaks. Equality
of types forces equality of the projected scripts, including the
numbers of the gaps between consecutive bands.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace BandCode
open Batching.Token

variable {xs ys row : Word} {bs cs : List Band} {h i j : Nat} {t u : Tape} {out : Int → Int}

def index (row : Word) (x : Int) := (row.map Int.natAbs).idxOf x.natAbs
def digit (row : Word) (start : Bool) (x : Int) : BandEntry :=
  ⟨index row x,decide (x ∉ row),start⟩

def entries (row : Word) : Word → List BandEntry
  | [] => []
  | x::xs => digit row true x :: xs.map (digit row false)

def pack (row : Word) (bs : List Band) := bs.flatMap (fun b => entries row (marks b.tokens))
def shape (row : Word) (bs : List Band) := bs.map (fun b => (marks b.tokens).map (index row))
def marked (bs : List Band) := ∀ b ∈ bs, marks b.tokens ≠ []

def decode : List BandEntry → List (List Nat)
  | [] => [[]]
  | x::xs =>
    let ys := decode xs
    let front := x.visit :: ys.headD []
    if x.start then [] :: front :: ys.tail else front :: ys.tail

private theorem decode_aux {zs : List BandEntry} {rest : List (List Nat)}
    (eq : decode zs = [] :: rest) (xs : Word) :
    decode (xs.map (digit row false) ++ zs) = xs.map (index row) :: rest := by
  induction xs with
  | nil => exact eq
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,decode,ih]
    rfl

theorem unpack (live : marked bs) :
    decode (pack row bs) = [] :: shape row bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨x,xs,m⟩ := List.exists_cons_of_ne_nil (live b (.head _))
    have step := decode_aux (row := row) (ih (fun _ n => live _ (.tail _ n))) xs
    rw [pack,List.flatMap_cons,shape,List.map_cons,m,entries,List.cons_append,decode]
    unfold pack at step
    rw [step]
    rfl

theorem digits (row : Word) (bs : List Band) :
    (pack row bs).map BandEntry.visit = (marks (display bs)).map (index row) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [pack,List.flatMap_cons,List.map_append]
    change _ ++ (pack row bs).map _ = (marks (b.tokens ++ display bs)).map _
    rw [ih,marks_append,List.map_append]
    cases marks b.tokens with
    | nil => rfl
    | cons x xs =>
      simp [entries,digit,List.map_map,Function.comp_def]

def paint : List (List Nat) → Script
  | [] => [.inr 1]
  | b::bs => .inr (Int.ofNat (bs.length+2)) :: (b.map Sum.inl ++ paint bs)

private theorem plain (row : Word) (t : Tape) (clean : gaps t = []) :
    strip (row.map Int.natAbs).idxOf t = ((marks t).map (index row)).map Sum.inl := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | item => exact ih clean
    | gap => contradiction
    | mark => exact congrArg (List.cons _) (ih clean)

theorem projection (row : Word) (bs : List Band) :
    strip (row.map Int.natAbs).idxOf (display bs) = paint (shape row bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change Sum.inr (Int.ofNat (bs.length+2)) :: strip (row.map Int.natAbs).idxOf (b.tokens ++ display bs) = _
    rw [show strip (row.map Int.natAbs).idxOf (b.tokens ++ display bs) =
        strip (row.map Int.natAbs).idxOf b.tokens ++ strip (row.map Int.natAbs).idxOf (display bs)
        from List.flatMap_append,plain _ _ b.closed,ih,shape,shape,List.map_cons,paint,List.length_map]

theorem indices (clean : (row.map Int.natAbs).Nodup) :
    (row.map Int.natAbs).map (row.map Int.natAbs).idxOf = List.range row.length := by
  apply List.ext_getElem (by simp)
  intro j hj _
  have lt : j < (row.map Int.natAbs).length := by simpa only [List.length_map] using hj
  rw [List.getElem_map,List.getElem_range]
  exact ComponentOrder.rank clean (List.getElem?_eq_getElem lt)

end BandCode
end BurntLimit.Rate
