import Process

/-!
Inverse records for a physical batch. A signed visit is determined
by the new top and the old cut mate. For preparation flips use the
number of marked positions in the turned part. A marker at the
start of the untouched suffix, unless empty, makes that count unique.
The markers can be placed at both ends of each selected piece.
-/
namespace BurntLimit.Runs.Receipt
open Centers.Projection Batching Ledger Boxes
open Token

variable {out : Int → Int} {fill : Int → Word} {x y z u v w a b : Word}
  {i j : Int} {t q : Tape} {d H B : Nat}

/-- The current cut points toward the exposed letter and its mate. -/
inductive Visit (out : Int → Int) : Word → Int → Word → Prop
  | step {l r : Word} {i : Int}
      (front : (flip l).head? = some (-out i)) (back : r.head? = some (-out (-i))) :
      Visit out (l++r) i (flip l++r)

theorem Visit.path (e : Visit out x i y) : Path x y 1 := by
  cases e with
  | step front _ =>
    exact .step _ _ (by intro eq; simp [eq,flip] at front) (.done _)

private theorem before_unique {p r s t : Word} (ok : Valid (p++r))
    (end₁ : r.head? = some i) (end₂ : t.head? = some i) (eq : p++r = s++t) : p = s := by
  have one {a b c : Word} (h : Valid (a++b)) (h₁ : b.head? = some i)
      (h₂ : (c++b).head? = some i) (h₄ : ∃ f, a = f++c) :
      c = [] := by
    obtain ⟨f,rfl⟩ := h₄
    cases c with
    | nil => rfl
    | cons l c =>
      simp at h₂
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h₁
      subst l
      have nd := h.1
      rw [List.map_append,List.map_append,List.nodup_append] at nd
      exact False.elim (nd.2.2 _ (List.mem_append.mpr (.inr (.head _))) _ (.head _) rfl)
  rcases List.append_eq_append_iff.mp eq with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · rw [← List.append_assoc] at ok
    have := one ok end₂ end₁ ⟨_,rfl⟩
    simp [this]
  · have := one ok end₁ end₂ ⟨_,rfl⟩
    simp [this]

/-- cutID reads a signed cut name from the exposed end. -/
theorem Visit.undo (p : Visit out x i z) (q : Visit out y j z)
    (valid : Valid z) (cutID : Int → Int)
    (pi : cutID (-out i) = i) (qj : cutID (-out j) = j) :
    x = y ∧ i = j := by
  have top {l : Int} {s : Word} (r : Visit out s l z) : z.head? = some (-out l) := by
    cases r with
    | step front _ => simp [List.head?_append,front]
  have eq := congrArg cutID (Option.some.inj ((top p).symm.trans (top q)))
  rw [pi,qj] at eq
  subst j
  cases p with
  | @step l r _ _ e =>
    have split : ∃ s t, y = s++t ∧ flip l ++ r = flip s ++ t ∧ t.head? = some (-out (-i)) := by
      generalize h : flip l ++ r = goal at q
      cases q with
      | step _ b => exact ⟨_,_,rfl,rfl,b⟩
    obtain ⟨s,t,rfl,eq,b⟩ := split
    have same := before_unique valid e b eq
    rw [same] at eq
    have lEq : l = s := by simpa only [flip_flip] using congrArg flip same
    exact ⟨by rw [lEq,List.append_cancel_left eq],rfl⟩

/-- The list of cut names is in reverse chronological order. -/
inductive Log (out : Int → Int) : Word → Word → Word → Prop
  | start (x : Word) : Log out x [] x
  | push {x y z xs : Word} {i : Int} :
      Log out x xs y → Visit out y i z → Log out x (i::xs) z

theorem Log.path (p : Log out x a z) : Path x z a.length := by
  induction p with
  | start => exact .done _
  | push _ e ih => exact ih.trans e.path

theorem Log.trans (p : Log out x a y) (q : Log out y b z) : Log out x (b++a) z := by
  induction q with
  | start => exact p
  | push _ e ih => exact .push ih e

theorem Log.undo (p : Log out x a z) (q : Log out y b z) (valid : Valid z)
    (len : a.length = b.length) (cutID : Int → Int)
    (left : ∀ i ∈ a, cutID (-out i) = i) (right : ∀ i ∈ b, cutID (-out i) = i) :
    x = y ∧ a = b := by
  induction p generalizing y b with
  | start =>
    cases q with
    | start => exact ⟨rfl,rfl⟩
    | push => simp at len
  | push _ e ih =>
    cases q with
    | start => simp at len
    | push log f =>
      obtain ⟨rfl,rfl⟩ := e.undo f valid cutID (left _ (.head _)) (right _ (.head _))
      obtain ⟨rfl,rfl⟩ := ih log (e.path.reverse.keeps_valid valid) (by simpa using len)
        (fun i mi => left i (.tail _ mi)) (fun i mi => right i (.tail _ mi))
      exact ⟨rfl,rfl⟩

private theorem read_end {t : Tape} (front : t.head? = some (item i)) :
    (read fill t).head? = some i := by
  obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp front
  rfl

theorem log_run (r : Run out w t q) (turns : ∀ i, fill (-i) = flip (fill i)) :
    Log out (read fill t) w.reverse (read fill q) := by
  induction r with
  | done => exact .start _
  | @next i w p s q front back _ ih =>
    have h := read_end (fill := fill) front
    rw [read_over turns] at h
    rw [read_append,read_over turns] at ih
    rw [read_append,read_mark,List.reverse_cons]
    exact (Log.push (.start _) (.step h (read_end back))).trans ih

/-- The symbolic batch produces the same physical ledger and inverse
record, even when active bands are separated by arbitrary words. -/
theorem log_batch {u rows : List Word} (r : Batch out u rows) (vis : Visible u x) :
    ∃ z, Log out x rows.flatten.reverse z ∧ ∃ extra : Edges,
      (bonds z ++ rows.flatMap (openings out)).Perm
        (bonds x ++ rows.flatMap (internal out) ++ extra) := by
  induction r generalizing x with
  | done => exact ⟨_,.start _,[],by simp⟩
  | @next bs f w q rows ne run _ ih =>
    obtain ⟨g,eq,showing⟩ := fill_display f bs vis
    have hist := log_run run (wordAt_turn g)
    obtain ⟨e,_,first⟩ := run.ledger ne (wordAt_turn g)
    rw [eq] at hist first
    obtain ⟨z,rest,d,last⟩ := ih (see_gaps f g showing q)
    refine ⟨z,?_,e ++ d,List.perm_iff_count.mpr ?_⟩
    · rw [List.flatten_cons,List.reverse_append]
      exact hist.trans rest
    · intro l
      have aa := List.perm_iff_count.mp first l
      have bb := List.perm_iff_count.mp last l
      simp only [List.flatMap_cons,List.count_append] at aa bb ⊢
      omega

variable {mark : Int → Bool} {is js : List Nat}

/-- A preparation flip ends immediately before a marked position or
at the bottom. Record the marks seen in the turned part. -/
def Boundary (mark : Int → Bool) (t : Word) : Prop :=
  t = [] ∨ ∃ l r, t = l::r ∧ mark l = true

private theorem boundary_unique {p r s t : Word} (h : Boundary mark r)
    (k : Boundary mark t) (same : p.countP mark = s.countP mark)
    (eq : p++r = s++t) : p = s := by
  have one {a b c : Word} (e : Boundary mark (c++b))
      (l : a.countP mark = (a++c).countP mark) : c = [] := by
    cases c with
    | nil => rfl
    | cons i c =>
      have hit : mark i = true := by simpa [Boundary] using e
      simp [List.countP_append,hit] at l
  rcases List.append_eq_append_iff.mp eq with ⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩
  · have := one h same
    simp [this]
  · have := one k same.symm
    simp [this]

inductive Setup (mark : Int → Bool) : Word → List Nat → Word → Prop
  | start (x : Word) : Setup mark x [] x
  | push {x l r : Word} {is : List Nat}
      (prev : Setup mark x is (l++r)) (ne : l ≠ []) (stop : Boundary mark r) :
      Setup mark x ((flip l).countP mark :: is) (flip l++r)

theorem Setup.path (p : Setup mark x is y) : Path x y is.length := by
  induction p with
  | start => exact .done _
  | push _ ne _ ih => exact ih.trans (show Path _ _ 1 from .step _ _ ne (.done _))

theorem Setup.undo (p : Setup mark x is z) (q : Setup mark y is z) : x = y := by
  induction p generalizing y with
  | start =>
    cases q
    rfl
  | @push l r is prev _ h ih =>
    generalize e : flip l ++ r = dest at q
    generalize c : (flip l).countP mark = head at q
    cases q with
    | @push l' r' _ next _ k =>
      have eq := boundary_unique h k c e
      rw [eq] at e
      have old : l = l' := by simpa only [flip_flip] using congrArg flip eq
      rw [old,List.append_cancel_left e] at ih
      exact ih next

/-- Zero terminates the record. Nonzero digits encode counts 0 to B. -/
def code (B : Nat) : List Nat → Nat
  | [] => 0
  | j::is => (j+1) + (B+2)*code B is

theorem code_lt (len : is.length ≤ H) (ok : ∀ i ∈ is, i ≤ B) :
    code B is < (B+2)^H := by
  induction is generalizing H with
  | nil => exact Nat.pow_pos (by omega)
  | cons i is ih =>
    cases H with
    | zero => simp at len
    | succ H =>
      have lt := ih (H := H) (by simpa using len) (fun j m => ok _ (.tail _ m))
      have l := Nat.mul_le_mul_left (B+2) lt
      have hit := ok _ (.head _)
      rw [Nat.mul_succ] at l
      rw [code,Nat.pow_succ']
      omega

theorem code_unique (ok : ∀ i ∈ is, i ≤ B) (ok' : ∀ j ∈ js, j ≤ B)
    (e : code B is = code B js) : is = js := by
  induction is generalizing js with
  | nil =>
    cases js with
    | nil => rfl
    | cons => rw [code,code] at e; omega
  | cons i is ih =>
    cases js with
    | nil => rw [code,code] at e; omega
    | cons j js =>
      rw [code,code] at e
      have mi := ok _ (.head _)
      have mj := ok' _ (.head _)
      have h := congrArg (fun x => x%(B+2)) e
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : i+1 < B+2),
        Nat.mod_eq_of_lt (by omega : j+1 < B+2)] at h
      have eq : i = j := by omega
      subst j
      have same := Nat.eq_of_mul_eq_mul_left (show 0 < B+2 by omega) (Nat.add_left_cancel e)
      rw [ih (fun _ m => ok _ (.tail _ m)) (fun _ m => ok' _ (.tail _ m)) same]

def tagged (anchors : List Nat) (i : Int) := decide (i.natAbs ∈ anchors)

private theorem few_tags {aa : List Nat} (valid : Valid z) :
    z.countP (tagged aa) ≤ aa.length := by
  let test := fun i : Nat => decide (i ∈ aa)
  have e : (z.map Int.natAbs).countP test = z.countP (tagged aa) := by
    rw [List.countP_map]
    rfl
  rw [← e,List.countP_eq_length_filter]
  exact Tiles.Branches.length_le (valid.1.filter _) (fun _ m =>
    of_decide_eq_true (List.mem_filter.mp m).2)

theorem Setup.cap {aa : List Nat} (p : Setup (tagged aa) x is z) (valid : Valid z) :
    ∀ i ∈ is, i ≤ aa.length := by
  induction p with
  | start => simp
  | @push l r is prev ne _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact Nat.le_trans (List.sublist_append_left (flip l) r).countP_le (few_tags valid)
    · have h : Path (l++r) (flip l++r) 1 := .step _ _ ne (.done _)
      exact ih (h.reverse.keeps_valid valid) _ m

/-- Content of the inverse record. Width refers to the number of cuts
per row in this type. Only cuts actually used are required to be named.
The anchor set may depend on the final state and on the chosen rows. -/
structure Table (P Q : Layer) where
  out : Int → Int
  cutID : Int → Int
  width : Nat
  row : Nat → Word
  owner : Int → Nat
  anchors : Snapshot → List Nat → List Nat
  determined : ∀ s ∈ P.states, ∀ t ∈ P.states, s.done = t.done →
    (P.atState s).stack = (P.atState t).stack → s = t

namespace Table

variable {P Q : Layer} (F : Table P Q)

def Visits (xs : List Nat) := (xs.map F.row).flatten

def Named (xs : List Nat) := ∀ i ∈ xs, (F.row i).length = F.width ∧
  ∃ h t, F.row i = h::t ∧ F.owner h = i

theorem length {xs : List Nat} (h : F.Named xs) :
    (F.Visits xs).length = xs.length * F.width := by
  induction xs with
  | nil => simp [Visits]
  | cons x xs ih =>
    change (F.row x ++ F.Visits xs).length = _
    rw [List.length_append,(h _ (.head _)).1,ih (fun _ m => h _ (.tail _ m)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem rows_eq {xs ys : List Nat} (hx : F.Named xs) (hy : F.Named ys)
    (len : xs.length = ys.length) (eq : F.Visits xs = F.Visits ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      change F.row x ++ F.Visits xs = F.row y ++ F.Visits ys at eq
      have e : x = y := by
        obtain ⟨_,i,l,left,o⟩ := hx x (.head _)
        obtain ⟨_,j,r,right,p⟩ := hy y (.head _)
        rw [left,right,List.cons_append,List.cons_append] at eq
        exact o.symm.trans ((congrArg F.owner (List.cons.inj eq).1).trans p)
      subst y
      exact congrArg (List.cons x) (ih (fun _ m => hx _ (.tail _ m))
        (fun _ m => hy _ (.tail _ m)) (by simpa using len) (List.append_cancel_left eq))

end Table

namespace Table

variable {P Q : Layer} (F : Table P Q) {s t s' : Snapshot} {xs ys : List Nat} {r : Nat}

/-- A record covers an actual run, including the precise location of
each preparation cut. The integer field encodes only the preparations. -/
structure Record (H B d : Nat) (s : Snapshot) (xs : List Nat)
    (t : Snapshot) (r : Nat) : Prop where
  mem : s ∈ P.states
  valid : Valid (Q.atState t).stack
  earlier : s.done = t.done.filter (fun i => decide (i ∉ xs))
  names : F.Named xs
  len : xs.length = d
  recover : ∀ i ∈ (F.Visits xs).reverse, F.cutID (-F.out i) = i
  limit : (F.anchors t xs).length ≤ B
  history : ∃ mid is, is.length ≤ H ∧ code B is = r ∧
    Setup (tagged (F.anchors t xs)) (P.atState s).stack is mid ∧
    Log F.out mid (F.Visits xs).reverse (Q.atState t).stack

theorem unique (p : F.Record H B d s xs t r) (q : F.Record H B d s' ys t r) :
    (s,xs) = (s',ys) := by
  obtain ⟨mid,is,_,u,a,l⟩ := p.history
  obtain ⟨next,js,_,v,b,g⟩ := q.history
  have len : xs.length = ys.length := p.len.trans q.len.symm
  have eq : (F.Visits xs).reverse.length = (F.Visits ys).reverse.length := by
    rw [List.length_reverse,List.length_reverse,F.length p.names,F.length q.names,len]
  obtain ⟨rfl,same⟩ := l.undo g p.valid eq F.cutID p.recover q.recover
  have rows := F.rows_eq p.names q.names len (by simpa using congrArg List.reverse same)
  subst ys
  have valid := l.path.reverse.keeps_valid p.valid
  have seq := code_unique (fun i m => Nat.le_trans (a.cap valid i m) p.limit)
    (fun j m => Nat.le_trans (b.cap valid j m) q.limit) (u.trans v.symm)
  subst js
  exact congrArg (fun z => (z,xs))
    (F.determined s p.mem s' q.mem (p.earlier.trans q.earlier.symm) (a.undo b))

def bits (H B : Nat) := (B+2)*H

theorem small (p : F.Record H B d s xs t r) : r < 2^(bits H B) := by
  obtain ⟨mid,is,len,rfl,a,l⟩ := p.history
  have valid := l.path.reverse.keeps_valid p.valid
  have bound := code_lt len (fun i m => Nat.le_trans (a.cap valid i m) p.limit)
  rw [bits,Nat.pow_mul]
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) H)

/-- The decoder exists independently of which records are supplied
later. H bounds flips and B bounds marked positions. -/
theorem decoder (H B d : Nat) :
    ∃ read : Snapshot → Nat → Snapshot × List Nat,
      ∀ s xs t r, F.Record H B d s xs t r →
        r < 2^(bits H B) ∧ read t r = (s,xs) := by
  letI : Nonempty Snapshot := ⟨⟨[],[],[]⟩⟩
  let select t r := Classical.epsilon (fun z : Snapshot × List Nat =>
    F.Record H B d z.1 z.2 t r)
  refine ⟨select,?_⟩
  intro s xs t r p
  have q : F.Record H B d (select t r).1 (select t r).2 t r :=
    Classical.epsilon_spec (show ∃ z : Snapshot × List Nat, F.Record H B d z.1 z.2 t r
      from ⟨(s,xs),p⟩)
  exact ⟨F.small p,F.unique q p⟩

end Table

namespace Table

variable {P Q : Layer} (F : Table P Q) {s t : Snapshot} {xs ys : List Nat}

/-- The request need not list the rows in their physical order.
Its permutation costs only a bounded number of additional bits. -/
private theorem address (xs ys : List Nat) (sub : ys ⊆ xs) :
    ∃ offsets : List Nat, offsets.length = ys.length ∧
      (∀ i ∈ offsets, i < xs.length) ∧ offsets.map (Boxes.get xs) = ys := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp,rfl⟩
  | cons y ys ih =>
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (sub (.head _))
    obtain ⟨js,l,h,m⟩ := ih (fun _ mm => sub (.tail _ mm))
    exact ⟨i::js,by simp [l],by simpa [hi] using h,
      by simp [m,Boxes.get,List.getElem?_eq_getElem hi,eq]⟩

def cost (H B d : Nat) := bits H B + bits d d

theorem flexible (H B d : Nat) :
    ∃ read : Snapshot → Nat → Snapshot × List Nat,
      ∀ s xs ys t r, F.Record H B d s xs t r → xs.Perm ys →
        ∃ i < 2^(cost H B d), read t i = (s,ys) := by
  obtain ⟨read,dec⟩ := F.decoder H B d
  let request m := Classical.epsilon (fun z : List Nat => code d z = m ∧ ∀ i ∈ z, i ≤ d)
  let N := 2^bits H B
  have pos : 0 < N := Nat.one_le_two_pow
  let back := fun t i =>
    let pair := read t (i%N)
    (pair.1,(request (i/N)).map (Boxes.get pair.2))
  refine ⟨back,?_⟩
  intro s xs ys t r p perm
  obtain ⟨lim,eq⟩ := dec _ _ _ _ p
  obtain ⟨js,len,ok,addr⟩ := address xs ys perm.symm.subset
  have a : ∀ i ∈ js, i ≤ d := fun i m => Nat.le_of_lt (by rw [← p.len]; exact ok i m)
  have size := len.trans (perm.length_eq.symm.trans p.len)
  have small : code d js < 2^(bits d d) := by
    rw [bits,Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (code_lt (Nat.le_of_eq size) a)
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) d)
  have hh : code d (request (code d js)) = code d js ∧
      ∀ i ∈ request (code d js), i ≤ d :=
    Classical.epsilon_spec (show ∃ z, code d z = code d js ∧ ∀ i ∈ z, i ≤ d from ⟨js,rfl,a⟩)
  have restore := code_unique hh.2 a hh.1
  refine ⟨r+N*code d js,?_,?_⟩
  · rw [cost,Nat.pow_add]
    change r+N*code d js < N*2^bits d d
    have grow := Nat.mul_le_mul_left N small
    rw [Nat.mul_succ] at grow
    change r < N at lim
    omega
  · have m : (r+N*code d js)%N = r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lim]
    have l : (r+N*code d js)/N = code d js := by
      rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lim,Nat.zero_add]
    simp only [back,m,l,restore,eq,addr]

end Table

namespace Table

variable {P Q : Layer} {n k c r a : Nat} {s : Snapshot} {xs : List Nat}
  {f : Stage n P.size k} (F : Table P Q)

/-- The target snapshot records the executed rows. No total cost
or lower bound on the number of successor states is assumed. -/
structure Update (s t : Snapshot) (xs aa : List Nat) (dest : Word) : Prop where
  mem : t ∈ Q.states
  word : (Q.atState t).stack = dest
  anchors : F.anchors t xs = aa
  earlier : s.done = t.done.filter (fun i => decide (i ∉ xs))
  steps : (P.atState s).visits = (Q.atState t).visits + (F.Visits xs).length
  opened : (P.atState s).cuts.Perm
    (((xs.map F.row).flatMap (openings F.out)) ++ (Q.atState t).cuts)
  installed : (P.atState s).made.Perm
    (((xs.map F.row).flatMap (internal F.out)) ++ (Q.atState t).made)

/-- A local step supplies a reversible preparation and a symbolic
batch on the prepared display. The register operation only concerns
the resulting stack and remaining row data. -/
structure Play (k B : Nat) (s : Snapshot) (xs : List Nat) where
  valid : Valid (P.atState s).stack
  names : F.Named xs
  recover : ∀ i ∈ (F.Visits xs).reverse, F.cutID (-F.out i) = i
  anchors : List Nat
  limit : anchors.length ≤ B
  prefixCounts : List Nat
  length : prefixCounts.length ≤ 2*rack k
  prepared : Word
  setup : Setup (tagged anchors) (P.atState s).stack prefixCounts prepared
  pieces : List Word
  visible : Visible pieces prepared
  batch : Batch F.out pieces (xs.map F.row)
  register : ∀ dest, Log F.out prepared (F.Visits xs).reverse dest →
    ∃ t, F.Update s t xs anchors dest

open Splices (Walk)

theorem record (ms : s ∈ P.states) (p : F.Play k B s xs) (len : xs.length = d) :
    ∃ t, F.Update s t xs p.anchors (Q.atState t).stack ∧
      (∃ i, F.Record (2*rack k) B d s xs t i) ∧
      Walk (P.atState s).stack (Q.atState t).stack (F.Visits xs).length (rack k)
        ((xs.map F.row).flatMap (openings F.out)) ((xs.map F.row).flatMap (internal F.out)) := by
  obtain ⟨dest,log,extra,last⟩ := log_batch p.batch p.visible
  obtain ⟨t,up⟩ := p.register dest log
  have eq := up.word
  subst dest
  have v := log.path.keeps_valid (p.setup.path.keeps_valid p.valid)
  obtain ⟨lost,new,sz,cost,first⟩ := bond_loss p.setup.path
  have bound := p.length
  refine ⟨t,up,⟨code B p.prefixCounts,ms,v,up.earlier,p.names,len,p.recover,?_,?_⟩,
    p.prefixCounts.length,lost,new++extra,?_,bound,by omega,List.perm_iff_count.mpr ?_⟩
  · rw [up.anchors]; exact p.limit
  · exact ⟨p.prepared,p.prefixCounts,p.length,rfl,by rw [up.anchors]; exact p.setup,log⟩
  · rw [Nat.add_comm]
    have path := log.path
    rw [List.length_reverse] at path
    exact p.setup.path.trans path
  · intro l
    have aa := List.perm_iff_count.mp first l
    have bb := List.perm_iff_count.mp last l
    simp only [List.count_append] at aa bb ⊢
    omega

end Table

namespace Table
variable {P Q : Layer} {n k c r a b : Nat} {s : Snapshot} {xs : List Nat}
  {f : Stage n P.size k} (F : Table P Q)

private theorem invoice (ms : s ∈ P.states) (V : View (P := P) f s)
    (out : V.out = F.out) (rows : V.row = F.row) {ys : List Nat}
    (p : F.Play k B s xs) (perm : xs.Perm ys) (len : ys.length = d)
    (decode : Snapshot → Nat → Snapshot × List Nat)
    (dec : ∀ s xs ys t r, F.Record (2*rack k) B d s xs t r → xs.Perm ys →
      ∃ i < 2^b, decode t i = (s,ys)) :
    ∃ t ∈ Q.states, ∃ i < 2^b, decode t i = (s,ys) ∧
      V.plays ys (Q.atState t).stack ∧
      (P.atState s).visits = (Q.atState t).visits + (ys.map V.row).flatten.length ∧
      (P.atState s).cuts.Perm (((ys.map V.row).flatMap (openings V.out)) ++ (Q.atState t).cuts) ∧
      (P.atState s).made.Perm (((ys.map V.row).flatMap (internal V.out)) ++ (Q.atState t).made) := by
  obtain ⟨t,up,⟨r,recov⟩,walk⟩ := F.record ms p (perm.length_eq.trans len)
  obtain ⟨i,hi,read⟩ := dec _ _ _ _ _ recov perm
  have plans := perm.map F.row
  have sz : (F.Visits xs).length = (ys.map F.row).flatten.length :=
    plans.flatten.length_eq
  have cuts := plans.flatMap_right (openings F.out)
  have made := plans.flatMap_right (internal F.out)
  refine ⟨t,up.mem,i,hi,read,?_⟩
  unfold View.plays
  rw [out,rows,← sz]
  refine ⟨?_,up.steps,up.opened.trans (cuts.append_right _),up.installed.trans (made.append_right _)⟩
  obtain ⟨j,l,e,path,cost,lost,bal⟩ := walk
  exact ⟨j,l,e,path,cost,lost,((cuts.symm.append_left _).append_right l).trans
    (bal.trans ((made.append_left _).append_right e))⟩

/-- Supply local displays and paths of packet preparations, without
a multiplicity premise. Physical order within the chosen row set can
differ from the requested order. -/
theorem full (count : Q.size = P.size + a) (size : Q.size ≤ n)
    (f : Stage n P.size k) (valid : ∀ s ∈ P.states, f.ValidAt c s)
    (view : ∀ s ∈ P.states, View (P := P) f s)
    (fixed : ∀ s, ∀ ms : s ∈ P.states, (view s ms).out = F.out ∧ (view s ms).row = F.row)
    (play : ∀ s, ∀ ms : s ∈ P.states, ∀ ys : List Nat,
      ys.length = a → ys.Nodup → ys ⊆ f.pool s.done →
      (∃ q, q ≤ rack k ∧
        Boxes.Packet k (view s ms).out (view s ms).row (P.atState s).stack ys q) →
      ∃ xs, xs.Perm ys ∧ Nonempty (F.Play k B s xs))
    (bits : cost (2*rack k) B a ≤ b) :
    Nonempty (Full n c k a b P Q) := by
  obtain ⟨decode,dec⟩ := F.flexible (2*rack k) B a
  refine ⟨count,size,f,valid,view,decode,?_⟩
  intro s ms ys len nd sub V ok
  obtain ⟨xs,p,⟨go⟩⟩ := play s ms ys len nd sub ok
  exact F.invoice ms V (fixed s ms).1 (fixed s ms).2 go p len decode (by
    intro s xs ys t r e q
    obtain ⟨i,hi,read⟩ := dec _ _ _ _ _ e q
    exact ⟨i,Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) bits),read⟩)

theorem single (count : Q.size = P.size + 1)
    (f : Stage n P.size k)
    (rows : ∀ s ∈ P.states, (f.pool s.done).Nodup ∧ (f.pool s.done).length = d)
    (distinct : ∀ s ∈ P.states, ∀ i ∈ f.pool s.done,
      ((List.range k).map (readRank (f.slot s.done) s.order i)).Nodup)
    (view : ∀ s ∈ P.states, View (P := P) f s)
    (fixed : ∀ s, ∀ ms : s ∈ P.states, (view s ms).out = F.out ∧ (view s ms).row = F.row)
    (play : ∀ s, ∀ ms : s ∈ P.states, ∀ x ∈ f.pool s.done,
      (∃ q, q ≤ rack k ∧
        Boxes.Packet k (view s ms).out (view s ms).row (P.atState s).stack [x] q) →
      Nonempty (F.Play k B s [x]))
    (bits : cost (2*rack k) B 1 ≤ b) :
    Nonempty (Single n k b d P Q) := by
  obtain ⟨decode,dec⟩ := F.flexible (2*rack k) B 1
  let first := fun t i => ((decode t i).1,(decode t i).2.headD 0)
  refine ⟨count,f,rows,distinct,view,first,?_⟩
  intro s ms x mx V ok
  obtain ⟨go⟩ := play s ms x mx ok
  have ins := F.invoice (b := b) ms V (fixed s ms).1 (fixed s ms).2 go (.refl [x])
    (show [x].length = 1 from rfl) decode (by
      intro s xs ys t r e q
      obtain ⟨i,hi,read⟩ := dec _ _ _ _ _ e q
      exact ⟨i,Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) bits),read⟩)
  obtain ⟨t,mt,i,hi,e,w,v,op,md⟩ := ins
  exact ⟨t,mt,i,hi,by simp [first,e],w,by simpa using v,by simpa using op,by simpa using md⟩

end Table

/-! ### Lift preparations on signed packet names -/

private theorem sep {us vs : List Word} (vis : Visible (us ++ vs) x)
    (edge : ∀ a ∈ vs, Boundary mark a) :
    ∃ l r, x = l ++ r ∧ Visible us l ∧ Visible vs r ∧ Boundary mark r := by
  induction vs generalizing us x with
  | nil => exact ⟨x,[],by simp,by simpa using vis,.nil _,.inl rfl⟩
  | cons a vs ih =>
    cases a with
    | nil =>
      obtain ⟨p,z,rfl,h,t⟩ := vis.split
      have show' : Visible (us++vs) (p++z) := h.append t
      obtain ⟨l,r,eq,u,v,b⟩ := ih show' (fun _ m => edge _ (.tail _ m))
      exact ⟨l,r,by simpa using eq,u,by simpa using Visible.cons [] [] v,b⟩
    | cons i a =>
      obtain ⟨p,z,rfl,h,t⟩ := vis.split
      have tag : mark i = true := by simpa [Boundary] using edge _ (.head _)
      exact ⟨p,(i::a)++z,List.append_assoc ..,h,Visible.cons [] _ t,.inr ⟨_,_,rfl,tag⟩⟩

private theorem flip_layout (f : Int → List Word)
    (turn : ∀ i, f (-i) = reflect (f i)) (w : Word) :
    (flip w).flatMap f = reflect (w.flatMap f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [show flip (i::w) = flip w ++ [-i] by simp [flip],List.flatMap_append,ih,
      List.flatMap_singleton,turn,List.flatMap_cons]
    simp [reflect]

theorem lift {x y : Word} {d : Nat} (path : Path x y d)
    (f : Int → List Word) (turn : ∀ i, f (-i) = reflect (f i))
    (tag : ∀ i, ∀ a ∈ f i, Boundary mark a)
    (vis : Visible (x.flatMap f) z) :
    ∃ is t, Setup mark z is t ∧ is.length ≤ d ∧ Visible (y.flatMap f) t := by
  have act {l r u : Word} {is} (setup : Setup mark z is u)
      (seen : Visible ((l++r).flatMap f) u) :
      ∃ vs v, Setup mark z vs v ∧ vs.length ≤ is.length+1 ∧
        Visible ((flip l ++ r).flatMap f) v := by
    rw [List.flatMap_append] at seen
    rw [List.flatMap_append,flip_layout f turn]
    obtain ⟨p,q,rfl,h,t,b⟩ := sep seen (fun a m => by
      obtain ⟨i,_,mi⟩ := List.mem_flatMap.mp m
      exact tag i a mi)
    have out := h.reflect.append t
    by_cases ne : p = []
    · subst p
      exact ⟨_,_,setup,by omega,out⟩
    · exact ⟨_,_,.push setup ne b,by simp,out⟩
  have go {x y u : Word} {d : Nat} (pth : Path x y d) {is}
      (setup : Setup mark z is u) (seen : Visible (x.flatMap f) u) :
      ∃ vs v, Setup mark z vs v ∧ vs.length ≤ is.length+d ∧ Visible (y.flatMap f) v := by
    induction pth generalizing is u with
    | done => exact ⟨_,_,setup,by omega,seen⟩
    | step l r _ _ ih =>
      obtain ⟨vs,v,s,h,shown⟩ := act setup seen
      obtain ⟨js,j,q,l',sh⟩ := ih s shown
      exact ⟨js,j,q,by omega,sh⟩
  simpa using go path (.start _) vis

private abbrev Pack := List Word

private def table (ps : List Pack) : Int → Pack
  | .ofNat 0 => []
  | .ofNat (i+1) => ps[i]?.getD []
  | .negSucc i => reflect (ps[i]?.getD [])

private theorem table_flip (ps : List Pack) (i : Int) :
    table ps (-i) = reflect (table ps i) := by
  cases i with
  | ofNat i => cases i <;> rfl
  | negSucc i =>
    change ps[i]?.getD [] = reflect (reflect (ps[i]?.getD []))
    rw [reflect_reflect]

open scoped Classical

private noncomputable def index (ps : List Pack) (p : Pack) :=
  Classical.epsilon (fun (i : Nat) => ps[i]? = some p)

private noncomputable def name (ps : List Pack) (p : Pack) : Int :=
  let n := Int.ofNat (index ps (key p)+1)
  if p = key p then n else -n

private theorem named (ps : List Pack) (p : Pack) (m : key p ∈ ps) :
    table ps (name ps p) = p := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp m
  have found : ps[index ps (key p)]? = some (key p) :=
    Classical.epsilon_spec (show ∃ j : Nat, ps[j]? = some (key p)
      from ⟨i, by rw [List.getElem?_eq_getElem hi,eq]⟩)
  have f : table ps (Int.ofNat (index ps (key p)+1)) = key p := by
    rw [table,found]
    rfl
  unfold name
  dsimp only
  split
  · exact f.trans (by symm; assumption)
  · rw [table_flip,f]
    have p' : key p = reflect p := by unfold key at *; split <;> simp_all
    rw [p',reflect_reflect]

private theorem decode_list (ps xs : List Pack) (h : xs.map key ⊆ ps) :
    (xs.map (name ps)).flatMap (table ps) = xs.flatten := by
  rw [List.flatMap_map]
  have e : xs.map (fun x => table ps (name ps x)) = xs.map id :=
    List.map_inj_left.mpr (fun x m => named ps x (h (List.mem_map_of_mem m)))
  rw [List.flatMap_def,e,List.map_id]

private theorem signs (ps : List Pack) (p : Pack) :
    blockKey [name ps p] = blockKey [Int.ofNat (index ps (key p)+1)] := by
  unfold name
  dsimp only
  split
  · rfl
  · exact blockKey_flip [_]

private theorem name_path {xs ys : List Pack} (perm : (xs.map key).Perm (ys.map key))
    (ps : List Pack) :
    ∃ d, Path (xs.map (name ps)) (ys.map (name ps)) d ∧ d ≤ 2*ys.length := by
  let k := fun p => blockKey [Int.ofNat (index ps p + 1)]
  have e (xs : List Pack) :
      ((xs.map (name ps)).map (fun i => [i])).map blockKey = (xs.map key).map k := by
    simp only [List.map_map,Function.comp_def,signs,k]
  have p := perm.map k
  rw [← e,← e] at p
  have one (xs : Word) : (xs.map (fun x => [x])).flatten = xs := by
    induction xs <;> simp_all
  obtain ⟨d,path,cost⟩ := two_per_block p
  rw [one,one] at path
  exact ⟨d,path,by simpa using cost⟩

private def caps (a : Word) : List Nat :=
  [((a.head?).getD 0).natAbs,((flip a).head?.getD 0).natAbs]

def anchors (xs : List Word) := xs.flatMap caps

theorem anchors_length (xs : List Word) : (anchors xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [anchors,List.flatMap_cons,List.length_append,← anchors,ih]
    simp [caps]
    omega

private theorem stops {xs : List Word} {a : Word} (h : a ∈ xs ∨ flip a ∈ xs) :
    Boundary (tagged (anchors xs)) a := by
  cases a with
  | nil => exact .inl rfl
  | cons i a =>
    refine .inr ⟨i,a,rfl,decide_eq_true ?_⟩
    rcases h with m|m
    · exact List.mem_flatMap.mpr ⟨_,m,by simp [caps]⟩
    · exact List.mem_flatMap.mpr ⟨_,m,by simp [caps,flip_flip]⟩

private theorem marks {xs : List (List Word)} (i : Int) (a : Word)
    (m : a ∈ table (xs.map key) i) :
    Boundary (tagged (anchors xs.flatten)) a := by
  have item (j : Nat) (w : Word) (h : w ∈ ((xs.map key)[j]?).getD []) :
      w ∈ xs.flatten ∨ flip w ∈ xs.flatten := by
    cases e : (xs.map key)[j]? with
    | none => rw [e] at h; contradiction
    | some p =>
      rw [e] at h
      have hp := List.mem_of_getElem? e
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp hp
      change w ∈ key q at h
      unfold key at h
      split at h
      · exact .inl (List.mem_flatten.mpr ⟨_,mq,h⟩)
      · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp h
        rw [flip_flip]
        exact .inr (List.mem_flatten.mpr ⟨_,mq,List.mem_reverse.mp mz⟩)
  apply stops
  cases i with
  | ofNat i =>
    cases i with
    | zero => simp [table] at m
    | succ i => exact item i a m
  | negSucc i =>
    rw [table,reflect] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rw [flip_flip]
    exact (item i z (List.mem_reverse.mp mz)).symm

/-- Two flips per packet suffice with fully reversible preparations.
The marker inventory is fixed by the requested band words even when
the other material in the stack is arbitrary. -/
theorem prepare {xs ys : List (List Word)} (vis : Visible xs.flatten x)
    (perm : (xs.map key).Perm (ys.map key)) :
    ∃ is t, Setup (tagged (anchors ys.flatten)) x is t ∧
      is.length ≤ 2*ys.length ∧ Visible ys.flatten t := by
  obtain ⟨d,p,cost⟩ := name_path perm (ys.map key)
  have old := decode_list (ys.map key) xs (fun _ m => perm.mem_iff.mp m)
  have new := decode_list (ys.map key) ys (fun _ m => m)
  obtain ⟨is,t,q,l,g⟩ := lift p _ (table_flip _) marks (by rw [old]; exact vis)
  rw [new] at g
  exact ⟨is,t,q,Nat.le_trans l cost,g⟩

/-- Local interface for a packet certificate. The movement, marker
count, inverse record and setup cost all follow from the packet order. -/
theorem Table.from_packets {P Q : Layer} {s : Snapshot} {k : Nat}
    (F : Table P Q) {xs : List Nat} {us vs : List (List Word)}
    (valid : Valid (P.atState s).stack) (names : F.Named xs)
    (recover : ∀ i ∈ (F.Visits xs).reverse, F.cutID (-F.out i) = i)
    (vis : Visible us.flatten (P.atState s).stack)
    (perm : (us.map key).Perm (vs.map key))
    (packets : vs.length ≤ rack k) (bands : vs.flatten.length ≤ xs.length*k)
    (batch : Batch F.out vs.flatten (xs.map F.row))
    (register : ∀ prep is, List.length is ≤ 2*vs.length →
      Setup (tagged (Receipt.anchors vs.flatten)) (P.atState s).stack is prep →
      Visible vs.flatten prep → ∀ dest, Log F.out prep (F.Visits xs).reverse dest →
        ∃ t, F.Update s t xs (Receipt.anchors vs.flatten) dest) :
    Nonempty (F.Play k (2*(xs.length*k)) s xs) := by
  obtain ⟨is,prep,move,len,visible⟩ := prepare vis perm
  exact ⟨valid,names,recover,Receipt.anchors vs.flatten,by rw [anchors_length]; exact Nat.mul_le_mul_left _ bands,
    is,by omega,prep,move,vs.flatten,visible,batch,register _ _ len move visible⟩

namespace Table

variable {P Q : Layer} {n k c a b d : Nat} {s : Snapshot} {xs : List Nat}
  {f : Stage n P.size k} {F : Table P Q}

/-- Local state bookkeeping for one batch size. Row heads name rows,
and the outgoing endpoints name their cuts. For a list admitting a
packet arrangement, one such arrangement must let us record the state
after the preparation and visits. The same row list can have several
presentations, with different cut positions and markers. -/
structure Registration (F : Table P Q) (f : Stage n P.size k) (a : Nat) : Prop where
  valid : ∀ s ∈ P.states, Valid (P.atState s).stack
  names : ∀ s ∈ P.states, F.Named (f.pool s.done)
  recover : ∀ s ∈ P.states, ∀ x ∈ f.pool s.done, ∀ i ∈ F.row x, F.cutID (-F.out i) = i
  register : ∀ s ∈ P.states, ∀ xs : List Nat, xs.length = a → xs.Nodup → xs ⊆ f.pool s.done →
    (∃ q, q ≤ rack k ∧ Boxes.Packet k F.out F.row (P.atState s).stack xs q) →
    ∃ us vs : List (List Word), Visible us.flatten (P.atState s).stack ∧
    (us.map key).Perm (vs.map key) ∧ vs.length ≤ rack k ∧ vs.flatten.length ≤ xs.length*k ∧
    Batch F.out vs.flatten (xs.map F.row) ∧
    ∀ prep is, List.length is ≤ 2*vs.length →
      Setup (tagged (Receipt.anchors vs.flatten)) (P.atState s).stack is prep →
      Visible vs.flatten prep → ∀ dest, Log F.out prep (F.Visits xs).reverse dest →
        ∃ t, F.Update s t xs (Receipt.anchors vs.flatten) dest

theorem Registration.play (g : F.Registration f a) (ms : s ∈ P.states)
    (len : xs.length = a) (nd : xs.Nodup) (sub : xs ⊆ f.pool s.done)
    (packet : ∃ q, q ≤ rack k ∧ Boxes.Packet k F.out F.row (P.atState s).stack xs q) :
    Nonempty (F.Play k (2*(a*k)) s xs) := by
  obtain ⟨us,vs,vis,perm,hq,bands,batch,update⟩ := g.register s ms xs len nd sub packet
  rw [← len]
  apply F.from_packets (g.valid s ms) (fun i m => g.names s ms i (sub m)) _
    vis perm hq bands batch update
  intro i mi
  obtain ⟨w,m,h⟩ := List.mem_flatten.mp (List.mem_reverse.mp mi)
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  exact g.recover s ms x (sub mx) i h

theorem Registration.full (g : F.Registration f a)
    (count : Q.size = P.size + a) (size : Q.size ≤ n) (valid : ∀ s ∈ P.states, f.ValidAt c s)
    (view : ∀ s ∈ P.states, View (P := P) f s)
    (fixed : ∀ s, ∀ ms : s ∈ P.states, (view s ms).out = F.out ∧ (view s ms).row = F.row)
    (bits : cost (2*rack k) (2*(a*k)) a ≤ b) :
    Nonempty (Full n c k a b P Q) := by
  apply F.full count size f valid view fixed _ bits
  intro s ms ys len nd sub packet
  rw [(fixed s ms).1, (fixed s ms).2] at packet
  exact ⟨ys, .refl _, g.play ms len nd sub packet⟩

theorem Registration.single (g : F.Registration f 1)
    (count : Q.size = P.size + 1)
    (rows : ∀ s ∈ P.states, (f.pool s.done).Nodup ∧ (f.pool s.done).length = d)
    (distinct : ∀ s ∈ P.states, ∀ i ∈ f.pool s.done,
      ((List.range k).map (readRank (f.slot s.done) s.order i)).Nodup)
    (view : ∀ s ∈ P.states, View (P := P) f s)
    (fixed : ∀ s, ∀ ms : s ∈ P.states, (view s ms).out = F.out ∧ (view s ms).row = F.row)
    (bits : cost (2*rack k) (2*k) 1 ≤ b) :
    Nonempty (Single n k b d P Q) := by
  apply F.single count f rows distinct view fixed _ bits
  intro s ms x mx packet
  rw [(fixed s ms).1, (fixed s ms).2] at packet
  have sub : [x] ⊆ f.pool s.done := by simpa using mx
  simpa using g.play ms rfl (by simp) sub packet

end Table

end BurntLimit.Runs.Receipt
