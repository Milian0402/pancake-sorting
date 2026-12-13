import Direct.Pack

/-!
While the local strategy repeats, count the existing non-singleton
blocks as well as the ordinary weight. Gaps retain both quantities even
when a symbolic reversal changes their direction.
-/
namespace Pancakes.Direct.Boost
open List Tok

structure Tally where
  w : Nat
  bars : Nat

instance : OfNat Tally 0 := ⟨⟨0,0⟩⟩
instance : Add Tally := ⟨fun a b => ⟨a.w+b.w,a.bars+b.bars⟩⟩
@[simp] theorem zero_w : (0 : Tally).w = 0 := rfl
@[simp] theorem zero_bars : (0 : Tally).bars = 0 := rfl
@[simp] theorem add_w (a b : Tally) : (a+b).w = a.w+b.w := rfl
@[simp] theorem add_bars (a b : Tally) : (a+b).bars = a.bars+b.bars := rfl
@[simp] theorem zero_add (a : Tally) : 0+a = a := by
  change Tally.mk _ _ = Tally.mk a.w a.bars
  simp
@[simp] theorem add_zero (a : Tally) : a+0 = a := by cases a;rfl
theorem assoc (a b c : Tally) : a+b+c = a+(b+c) := by
  change Tally.mk _ _ = Tally.mk _ _
  simp [Nat.add_assoc]
theorem comm (a b : Tally) : a+b = b+a := by
  change Tally.mk _ _ = Tally.mk _ _
  simp [Nat.add_comm]
theorem tally_eq (a b : Tally) : a=b ↔ a.w=b.w ∧ a.bars=b.bars := by
  cases a;cases b;simp
def single (n : Nat) : Tally := ⟨8*n,0⟩
def fee (p : Row) : Tally := ⟨cost p,if p.length = 1 then 0 else 1⟩
@[simp] theorem fee_one (x : Nat) : fee [x] = single 1 := rfl

def bigToken : Tok → Nat
  | .gap => 0
  | .run a b => if a=b then 0 else 1

def big (ts : View) := (ts.map bigToken).sum
@[simp] theorem big_nil : big [] = 0 := rfl
@[simp] theorem big_cons (t : Tok) (ts : View) : big (t::ts) = bigToken t + big ts := by
  simp [big]

variable {n a b k : Nat} {p q r : Row} {i j w : Tally}
inductive Blocks (n : Nat) : Row → Tally → Type where
| nil : Blocks n [] 0
| cons {x y : Nat} {p q : Row} {w : Tally} : Arc n x y p → Blocks n q w →
    Blocks n (p ++ q) (fee p + w)

/-- Left-to-right reversal with a suffix accumulator. Concatenating many
long tails during a reversal would otherwise dominate large instances. -/
def Blocks.prependRev {p q : Row} {i j : Tally} (h : Blocks n p i) (g : Blocks n q j) :
    Blocks n (p.reverse ++ q) (i+j) := by
  cases h with
  | nil => simpa
  | @cons x y a b w arc t =>
    rw [reverse_append, append_assoc]
    have z := Blocks.prependRev t (.cons (arcRev arc) g)
    have costEq : w + (fee a.reverse+j) = fee a + w + j := by
      have e : fee a.reverse = fee a := by simp [fee,cost]
      rw [e,← assoc,comm w (fee a)]
    rw [costEq] at z
    exact z

def Blocks.rev (h : Blocks n p i) : Blocks n p.reverse i := by
  simpa using h.prependRev .nil

def Blocks.cat (h : Blocks n p i) (g : Blocks n q j) : Blocks n (p++q) (i+j) := by
  simpa using h.rev.prependRev g


def Blocks.ordinary {p : Row} {i : Tally} (h : Blocks n p i) : Pancakes.Direct.Pile n p i.w := by
  cases h with
  | nil => exact .nil
  | cons a t => exact .cons a t.ordinary

theorem Blocks.forget (h : Blocks n p i) : Stack n p i.w := h.ordinary.forget

inductive Entry (n : Nat) (f : Env) : Tok → Row → Tally → Type where
| hole {p : Row} {i : Tally} : Blocks n p i → Entry n f gap p i
| named {a b : Nat} {p : Row} : Arc n (f a) (f b) p → Entry n f (run a b) p 0

inductive Packet (n : Nat) (f : Env) : View → Row → Tally → Type where
| nil : Packet n f [] [] 0
| cons {t : Tok} {ts : View} {p q : Row} {i j : Tally} :
    Entry n f t p i → Packet n f ts q j → Packet n f (t :: ts) (p ++ q) (i+j)

variable {f g : Env} {t : Tok} {ts us vs : View}

def Entry.pack (h : Entry n f t p i) : Packet n f [t] p i := by
  simpa using Packet.cons h Packet.nil

def Entry.rev (h : Entry n f t p i) : Entry n f t.rev p.reverse i := by
  cases h with
  | hole a => exact .hole a.rev
  | named a => exact .named (arcRev a)

def Packet.cat {ts us : View} {p q : Row} {i j : Tally} (h : Packet n f ts p i) (g : Packet n f us q j) :
    Packet n f (ts++us) (p++q) (i+j) := by
  cases h with
  | nil => simpa
  | cons a t => simpa [assoc] using Packet.cons a (Packet.cat t g)

def Packet.rev {ts : View} {p : Row} {i : Tally} (h : Packet n f ts p i) : Packet n f (turnV ts) p.reverse i := by
  cases h with
  | nil => exact .nil
  | cons a t =>
    simpa [turnV, comm] using (Packet.rev t).cat a.rev.pack

theorem Packet.forget (h : Packet n f ts p i) : Fits n f anyVal ts p i.w := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    cases a with
    | hole h => exact .cons (.hole h.forget (by simp [anyVal])) ih
    | named h => exact .cons (.named h) ih

structure Division (n : Nat) (f : Env) (ts us : View) (p : Row) (w : Tally) where
  left : Row
  right : Row
  wl : Tally
  wr : Tally
  eq : p = left ++ right
  charge : w = wl+wr
  fst : Packet n f ts left wl
  snd : Packet n f us right wr

def Packet.split {p : Row} {w : Tally} (ts : View) (h : Packet n f (ts++us) p w) : Division n f ts us p w := by
  cases ts with
  | nil => exact ⟨[],p,0,w,by simp,by simp,.nil,h⟩
  | cons a ts =>
    cases h with
    | cons h t =>
      obtain ⟨l,r,u,v,eq,wt,x,y⟩ := Packet.split ts t
      subst_vars
      exact ⟨_,_,_,_,by simp,by simp [assoc],.cons h x,y⟩

def Packet.cut (h : Packet n f ts p w) (i : Nat) :
    Division n f (ts.take i) (ts.drop i) p w :=
  Packet.split _ (by simpa using h)


def Packet.pile {ts : View} {p : Row} {w : Tally} (h : Packet n f ts p w) (nd : p.Nodup) :
    (v : Tally) × (Blocks n p v ×' PLift (v.w ≤ weight ts+w.w ∧ v.bars ≤ big ts+w.bars)) := by
  cases h with
  | nil => exact ⟨0,.nil,⟨by simp⟩⟩
  | @cons t ts u v i j a tail =>
    obtain ⟨h1,h2,_⟩ := nodup_append.mp nd
    obtain ⟨k,g,⟨b⟩⟩ := Packet.pile tail h2
    cases a with
    | hole h => exact ⟨_,h.cat g,⟨by simp [bigToken]; omega⟩⟩
    | @named x y _ h =>
      have c : (fee u).w ≤ (run x y).val ∧ (fee u).bars ≤ bigToken (run x y) := by
        by_cases eq : x = y
        · subst y; simp [fee,cost,Tok.val,h.same h1,bigToken]
        · simp [fee,cost,Tok.val,eq,bigToken]; split <;> omega
      exact ⟨_,.cons h g,⟨by simp;omega⟩⟩

/-- Expose a compulsory named token. -/
structure Divide (n : Nat) (f : Env) (a b : Nat) (ts : View) (p : Row) (w : Tally) where
  left : Row
  right : Row
  eq : p = left ++ right
  arc : Arc n (f a) (f b) left
  tail : Packet n f ts right w

def Packet.runCons (h : Packet n f (run a b :: ts) p w) : Divide n f a b ts p w := by
  cases h with
  | cons h t =>
    cases h with
    | named ar => exact ⟨_,_,rfl,ar,by simpa using t⟩

/-- Translate symbolic cuts and zero-cost joins into physical prefix lengths. -/
def executeLocal (he : Holds n f e) (cmd : Row) {ts us : View} {p : Row} {k : Nat} {w : Tally}
    (h : Packet n f ts p w) (ok : execute e ts cmd = some (us,k)) :
    (q : Row) × Script p q k × Packet n f us q w := by
  cases cmd with
  | nil =>
    simp [execute] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨_,.nil _,h⟩
  | cons c cmd =>
    obtain ⟨u,v,x,y,ep,ew,lft,rgt⟩ := h.cut (c/2)
    rw [execute] at ok
    if par : c % 2 = 0 then
      simp only [par,if_true] at ok
      cases hu : execute e (turnV (ts.take (c/2)) ++ ts.drop (c/2)) cmd with
      | none => simp [hu] at ok
      | some val =>
        obtain ⟨t,m⟩ := val
        simp only [hu,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨s,h1,h2⟩ := executeLocal he cmd (lft.rev.cat rgt) hu
        exact ⟨_,ep.symm ▸ (turn u v).seq h1,ew.symm ▸ h2⟩
    else
      simp only [par,if_false] at ok
      cases hu : ts.drop (c/2) with
      | nil => simp [hu] at ok
      | cons t ts' =>
        cases t with
        | gap => simp [hu] at ok
        | run a b =>
          cases ts' with
          | nil => simp [hu] at ok
          | cons t more =>
            cases t with
            | gap => simp [hu] at ok
            | run d g =>
              simp only [hu] at ok
              have lnk : linked e b d := by
                cases e1 : linked e b d with
                | false => simp [e1] at ok
                | true => rfl
              simp only [lnk,if_true] at ok
              rw [hu] at rgt
              obtain ⟨v1,v2,hv,one,l1⟩ := rgt.runCons
              obtain ⟨v3,v4,hv2,two,l2⟩ := l1.runCons
              have merged : Packet n f (run a g :: more) v y := by
                rw [hv,hv2,← append_assoc]
                simpa using Packet.cons (Entry.named (one.join (he.link lnk) two)) l2
              exact executeLocal he cmd (ts:=ts.take (c/2) ++ run a g :: more)
                (by rw [ep,ew];exact lft.cat merged) ok

end Pancakes.Direct.Boost
