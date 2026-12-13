import Dual
import Lower13
import Lower14
import Lower15
import Lower16
import Lower17
import Lower18
import Lower19
import Lower26

/-!
These are minimum lengths on specific inputs. They give lower bounds
on the worst case at each size. The values through 19 agree with
Cibulka's Table 1 at https://arxiv.org/pdf/0901.3119#page=3.

Inputs 13..18 came from a search on permutations without consecutive
neighbors. Input 19 is the Heydari and Sudborough example recorded at
https://oeis.org/A058986/internal, and 26 adds a third seven-label block.
All labels start at zero.

tools/witnesses.py splits each negative search into kernel reductions.
Each generated proof must match the stack, budget and slack below.
-/

namespace ExactPancake.Witnesses
open List Limit

private theorem witness {n d s : Nat} {p w : Row}
    (no : Bad n (p, d, s))
    (ok : p.Perm (range n) ∧ Solves n p w ∧ gaps p n + s = d ∧ w.length = d+1) :
    p.Perm (range n) ∧ Shortest n p w ∧ w.length = d+1 := by
  obtain ⟨perm, sol, diff, len⟩ := ok
  exact ⟨perm, ⟨sol, fun alt works => len ▸ no diff alt works⟩, len⟩

def stack13 : Row := [0, 2, 12, 4, 6, 8, 1, 9, 7, 10, 5, 11, 3]
def word13 : Row := [2, 3, 13, 10, 7, 2, 5, 2, 11, 10, 3, 7, 2, 8, 12]

theorem bound13 : stack13.Perm (range 13) ∧ Shortest 13 stack13 word13 ∧
    word13.length = 15 :=
  witness Lower13.hard (by decide +kernel)

def stack14 : Row := [0, 2, 6, 4, 1, 5, 3, 7, 10, 8, 12, 9, 13, 11]
def word14 : Row := [2, 4, 6, 8, 3, 7, 2, 5, 9, 13, 14, 11, 12, 13, 10, 6]

theorem bound14 : stack14.Perm (range 14) ∧ Shortest 14 stack14 word14 ∧
    word14.length = 16 :=
  witness Lower14.hard (by decide +kernel)

def stack15 : Row := [0, 2, 4, 12, 6, 9, 5, 8, 11, 7, 10, 13, 1, 14, 3]
def word15 : Row := [2, 7, 2, 10, 7, 5, 9, 5, 11, 9, 6, 12, 13, 2, 14, 15, 4]

theorem bound15 : stack15.Perm (range 15) ∧ Shortest 15 stack15 word15 ∧
    word15.length = 17 :=
  witness Lower15.hard (by decide +kernel)

def stack16 : Row := [0, 2, 6, 1, 5, 3, 15, 8, 4, 7, 10, 12, 14, 11, 13, 9]
def word16 : Row := [2, 5, 2, 3, 9, 2, 15, 2, 4, 3, 2, 12, 13, 16, 10, 8, 5, 2]

theorem bound16 : stack16.Perm (range 16) ∧ Shortest 16 stack16 word16 ∧
    word16.length = 18 :=
  witness Lower16.hard (by decide +kernel)

def stack17 : Row := [0, 2, 10, 6, 1, 7, 15, 9, 3, 5, 12, 4, 11, 13, 16, 8, 14]
def word17 : Row := [2, 4, 5, 2, 8, 2, 14, 3, 5, 10, 6, 9, 2, 16, 4, 3, 17, 15, 10]

theorem bound17 : stack17.Perm (range 17) ∧ Shortest 17 stack17 word17 ∧
    word17.length = 19 :=
  witness Lower17.hard (by decide +kernel)

def stack18 : Row := [0, 2, 16, 9, 14, 12, 5, 13, 4, 7, 1, 17, 10, 6, 11, 3, 8, 15]
def word18 : Row := [2, 5, 17, 15, 9, 6, 12, 7, 2, 13, 7, 4, 5, 3, 14, 10, 16, 12, 18, 16]

theorem bound18 : stack18.Perm (range 18) ∧ Shortest 18 stack18 word18 ∧
    word18.length = 20 :=
  witness Lower18.hard (by decide +kernel)

def stack19 : Row := [0, 6, 4, 2, 5, 3, 1, 7, 13, 11, 9, 12, 10, 8, 14, 16, 18, 15, 17]
def word19 : Row := [2, 7, 3, 4, 2, 5, 2, 6, 10, 12, 10, 13, 4, 2, 14, 9, 15, 17, 19, 18, 17, 16]

theorem bound19 : stack19.Perm (range 19) ∧ Shortest 19 stack19 word19 ∧
    word19.length = 22 :=
  witness Lower19.hard (by decide +kernel)

def stack26 : Row := [0, 6, 4, 2, 5, 3, 1, 7, 13, 11, 9, 12, 10, 8, 14, 20, 18, 16, 19, 17, 15, 21, 23, 25, 22, 24]
def word26 : Row := [6, 17, 19, 17, 20, 4, 2, 14, 19, 17, 4, 6, 22, 10, 3, 2, 4, 3, 6, 17, 21, 19, 6, 24, 26, 25, 24, 23, 6]

theorem bound26 : stack26.Perm (range 26) ∧ Shortest 26 stack26 word26 ∧
    word26.length = 29 :=
  witness Lower26.hard (by decide +kernel)

end ExactPancake.Witnesses
