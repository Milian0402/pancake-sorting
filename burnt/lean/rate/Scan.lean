import rate.Ball

/-!
Extra boundaries of the current order. A boundary is named by two
physical signed ends. The fixed graph contributes at most four darts
per item, and temporary partners contribute at most two more.
-/
namespace BurntLimit.Rate.Scan
open Pairing Blocks

abbrev Links := List (Int × Int)

def ports : Links → List Int
  | [] => []
  | (x,y)::es => x::y::ports es

def mate (x : Int) : Links → Option Int
  | [] => none
  | (a,b)::es => if x = a then some b else if x = b then some a else mate x es

structure Ground where
  fixed : Nat → List Nat
  cap : ∀ i, (fixed i).length ≤ 4

namespace Ground

variable {F : Ground} {es hs : Links} {x y : Int} {i j g k : Nat}

def adj (F : Ground) (es : Links) (i : Nat) :=
  F.fixed i ++ [(i : Int),-(i : Int)].filterMap (fun x => (mate x es).map Int.natAbs)

theorem degree (F : Ground) (es : Links) (i : Nat) : (F.adj es i).length ≤ 6 := by
  rw [adj,List.length_append]
  exact Nat.add_le_add (F.cap i) (List.length_filterMap_le ..)

private theorem paired (p : (x,y) ∈ es) (nd : (ports es).Nodup) :
    mate x es = some y ∧ mate y es = some x ∧ x ∈ ports es ∧ y ∈ ports es := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [ports,List.nodup_cons] at nd
    rcases List.mem_cons.mp p with eq | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have ne : y ≠ x := fun e => nd.1 (by simp [e])
      simp [ports,mate,ne]
    · obtain ⟨px,py,mx,my⟩ := ih later nd.2.2
      have xa : x ≠ a := fun e => nd.1 (by rw [← e];exact .tail _ mx)
      have ya : y ≠ a := fun e => nd.1 (by rw [← e];exact .tail _ my)
      have xb : x ≠ b := fun e => nd.2.1 (by rw [← e];exact mx)
      have yb : y ≠ b := fun e => nd.2.1 (by rw [← e];exact my)
      simp [ports,mate,xa,ya,xb,yb,px,py,mx,my]

theorem edges (F : Ground) (p : (x,y) ∈ es) (nd : (ports es).Nodup) :
    y.natAbs ∈ F.adj es x.natAbs ∧ x.natAbs ∈ F.adj es y.natAbs := by
  obtain ⟨a,b,_⟩ := paired p nd
  have side (u : Int) : u ∈ [(u.natAbs : Int),-(u.natAbs : Int)] := by simp; omega
  exact ⟨List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨x, side x, by simp [a]⟩)),
    List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨y, side y, by simp [b]⟩))⟩

/-- Only new edges carry labels, preserving the initial graph's own
cycles. A lone vertex is a route of length zero. -/
inductive Route (F : Ground) : Nat → Nat → Nat → Links → Prop
  | here (i : Nat) : Route F i i 0 []
  | old {i j : Nat} : j ∈ F.fixed i → i ∈ F.fixed j → Route F i j 1 []
  | added (x y : Int) : Route F x.natAbs y.natAbs 1 [(x,y)]
  | backward (x y : Int) : Route F y.natAbs x.natAbs 1 [(x,y)]
  | seq {i j k p q hs ts} : Route F i j p hs → Route F j k q ts →
      Route F i k (p+q) (hs ++ ts)

theorem Route.rev (r : F.Route i j k es) : F.Route j i k es.reverse := by
  induction r with
  | here => exact .here _
  | old a b => exact .old b a
  | added => exact .backward _ _
  | backward => exact .added _ _
  | seq _ _ a b => rw [Nat.add_comm,List.reverse_append];exact .seq b a

theorem Route.path (r : F.Route i j k es) (nd : (ports hs).Nodup) (sub : es ⊆ hs) :
    Within (F.adj hs) k i j := by
  induction r with
  | here => exact .here _ _
  | old a _ => exact .step (List.mem_append_left _ a) (.here _ _)
  | added => exact .step (F.edges (sub (.head _)) nd).1 (.here _ _)
  | backward => exact .step (F.edges (sub (.head _)) nd).2 (.here _ _)
  | seq _ _ a b =>
    obtain ⟨l,r⟩ := List.append_subset.mp sub
    exact join_paths (a l) (b r)

private theorem Route.cut (r : F.Route i j k es) (hit : (x,y) ∈ es) :
    ∃ a b p q l t, ((a = x.natAbs ∧ b = y.natAbs) ∨ (a = y.natAbs ∧ b = x.natAbs)) ∧
      F.Route i a p l ∧ F.Route b j q t ∧ k = p+q+1 ∧ es = l ++ (x,y) :: t := by
  induction r with
  | here => contradiction
  | old => contradiction
  | added =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    exact ⟨_,_,_,_,_,_,.inl ⟨rfl,rfl⟩,.here _,.here _,rfl,rfl⟩
  | backward =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    exact ⟨_,_,_,_,_,_,.inr ⟨rfl,rfl⟩,.here _,.here _,rfl,rfl⟩
  | seq a b left right =>
    rcases List.mem_append.mp hit with hl | hr
    · obtain ⟨_,_,_,_,_,_,d,r,s,len,eq⟩ := left hl
      refine ⟨_,_,_,_,_,_,d,r,.seq s b,by omega,?_⟩
      rw [eq,List.append_assoc,List.cons_append]
    · obtain ⟨_,_,_,_,_,_,d,r,s,len,eq⟩ := right hr
      exact ⟨_,_,_,_,_,_,d,.seq a r,s,by omega,by rw [eq,List.append_assoc]⟩

/-- A closed walk through any temporary bond must be long unless
it repeats a temporary bond. Directions of traversal are arbitrary. -/
def Safe (F : Ground) (g : Nat) (hs : Links) : Prop :=
  ∀ {i k es}, F.Route i i k es → k ≤ g+1 → es.Nodup → es ⊆ hs → es = []

theorem empty (F : Ground) (g : Nat) : F.Safe g [] :=
  fun _ _ _ sub => List.eq_nil_of_subset_nil sub

theorem Safe.insert (ok : F.Safe g hs) (fresh : (ports hs).Nodup)
    (test : ¬ Within (F.adj hs) g y.natAbs x.natAbs) : F.Safe g ((x,y)::hs) := by
  intro i k es route small nd sub
  by_cases hit : (x,y) ∈ es
  · obtain ⟨a,b,p,q,l,t,d,r,s,size,eq⟩ := route.cut hit
    rw [eq] at nd sub
    obtain ⟨_,rights,apart⟩ := List.nodup_append.mp nd
    have left : l ⊆ hs := by
      intro z mz
      have m := sub (List.mem_append.mpr (.inl mz))
      exact (List.mem_cons.mp m).resolve_left (apart _ mz _ (.head _))
    have right : t ⊆ hs := by
      intro z mz
      have m := sub (List.mem_append.mpr (.inr (.tail _ mz)))
      exact (List.mem_cons.mp m).resolve_left (fun e => (List.nodup_cons.mp rights).1 (e ▸ mz))
    have path := join_paths (s.path fresh right) (r.path fresh left)
    have rev := join_paths (r.rev.path fresh (fun _ m => left (List.mem_reverse.mp m)))
      (s.rev.path fresh (fun _ m => right (List.mem_reverse.mp m)))
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (test (farther path (by omega))).elim
    · exact (test (farther rev (by omega))).elim
  · exact ok route small nd (fun _ m => (List.mem_cons.mp (sub m)).resolve_left (fun e => hit (e ▸ m)))

theorem Safe.drop (ok : F.Safe g hs) (sub : es ⊆ hs) : F.Safe g es :=
  fun r sz d p => ok r sz d (p.trans sub)

end Ground

/-- The two displayed ends of a piece, selected by its sign. -/
structure Tips where
  head : Choice → Int
  distinct : ∀ i j b, (head (i,b)).natAbs = (head (j,b)).natAbs → i = j

namespace Tips

variable (A : Tips) (F : Ground) (g : Nat) (seed : Links)

def last (x : Choice) := A.head (x.1,!x.2)

/-- The newest piece of a prefix comes first. -/
def slots (p : Order) := p.flatMap fun x => [A.last x,A.head x]

def boundaries : Order → Links
  | [] | [_] => []
  | x::y::xs => (A.head x,A.last y)::boundaries (y::xs)

def scan : Order → Links
  | [] | [_] => seed
  | x::y::xs =>
    let old := scan (y::xs)
    if (A.head x).natAbs ∈ near (F.adj old) g (A.last y).natAbs then old
    else (A.head x,A.last y)::old

def rule : Rule where
  graph p := F.adj (A.scan F g seed p)
  degree _ := F.degree _
  first x := (A.head x).natAbs
  last x := (A.last x).natAbs
  unique := A.distinct

theorem selected (p : Order) :
    ∃ good : Links, good.Sublist (A.boundaries p) ∧ A.scan F g seed p = good ++ seed := by
  induction p with
  | nil => exact ⟨[],.slnil,rfl⟩
  | cons x p ih =>
    cases p with
    | nil => exact ⟨[],.slnil,rfl⟩
    | cons y ys =>
      obtain ⟨good,s,h⟩ := ih
      rw [scan,boundaries]
      split
      · exact ⟨good,s.cons _,h⟩
      · exact ⟨_::good,s.cons_cons _,by rw [h];rfl⟩

theorem used (x : Choice) (p : Order) :
    (A.last x :: ports (A.boundaries (x::p))).Sublist (A.slots (x::p)) := by
  induction p generalizing x with
  | nil => simp [slots,boundaries,ports]
  | cons y p ih =>
    rw [boundaries,ports]
    exact ((ih y).cons_cons _).cons_cons _

private theorem port_append (xs ys : Links) : ports (xs ++ ys) = ports xs ++ ports ys := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    rw [List.cons_append,ports,ih,ports,List.cons_append,List.cons_append]

private theorem port_sub {xs ys : Links} (s : xs.Sublist ys) : (ports xs).Sublist (ports ys) := by
  induction s with
  | slnil => exact .slnil
  | cons e _ ih =>
    obtain ⟨u,v⟩ := e
    exact (ih.cons _).cons _
  | cons_cons e _ ih =>
    obtain ⟨u,v⟩ := e
    exact (ih.cons_cons _).cons_cons _

theorem unique (p : Order) (nd : (A.slots p ++ ports seed).Nodup) :
    (ports (A.scan F g seed p)).Nodup := by
  obtain ⟨good,s,e⟩ := A.selected F g seed p
  have fit : (ports (A.boundaries p)).Sublist (A.slots p) := by
    cases p with
    | nil => exact .slnil
    | cons x xs => exact (List.sublist_cons_self _ _).trans (A.used x xs)
  rw [e,port_append]
  exact (((port_sub s).trans fit).append_right _).nodup nd

theorem sound (p : Order) (nd : (A.slots p ++ ports seed).Nodup)
    (ok : F.Safe g seed) : F.Safe g (A.scan F g seed p) := by
  induction p with
  | nil => exact ok
  | cons x p ih =>
    cases p with
    | nil => exact ok
    | cons y ys =>
      have old : (A.slots (y::ys) ++ ports seed).Nodup := by
        change (A.last x :: A.head x :: (A.slots (y::ys) ++ ports seed)).Nodup at nd
        exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      rw [scan]
      split
      · exact fun {_ _ _} r a b c => ih old r a b c
      · rename_i h
        exact fun {_ _ _} r a b c => Ground.Safe.insert (ih old) (A.unique F g seed _ old)
          (fun u => h (close.mpr u)) r a b c

theorem accounting (p order : Order) :
    (A.scan F g seed (order.reverse ++ p)).length + hits (A.rule F g seed) g p order +
      (A.boundaries p).length =
    (A.scan F g seed p).length + (A.boundaries (order.reverse ++ p)).length := by
  induction order generalizing p with
  | nil => simp [hits]
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,hits]
    specialize ih (x::p)
    cases p with
    | nil =>
      have skip : rejected (A.rule F g seed) g [] x = false := by simp [rejected,danger]
      rw [skip,if_neg (by decide),Nat.zero_add]
      exact ih
    | cons y ys =>
      rw [scan,boundaries] at ih
      have test : rejected (A.rule F g seed) g (y::ys) x = true ↔
          (A.head x).natAbs ∈ near (F.adj (A.scan F g seed (y::ys))) g (A.last y).natAbs :=
        decide_eq_true_iff
      split at ih <;> rename_i h
      · rw [if_pos (test.mpr h)]; simp only [List.length_cons] at ih; omega
      · rw [if_neg (fun u => h (test.mp u))]; simp only [List.length_cons] at ih; omega

/-- All but fewer than k actual boundaries are in the protected
graph, which still contains every frozen edge. -/
theorem protect {k : Nat} {order : Order}
    (nd : (A.slots order.reverse ++ ports seed).Nodup) (ok : F.Safe g seed)
    (few : hits (A.rule F g seed) g [] order < k) :
    ∃ good : Links, good.Sublist (A.boundaries order.reverse) ∧
      (A.boundaries order.reverse).length < good.length + k ∧
      (ports (good ++ seed)).Nodup ∧ F.Safe g (good ++ seed) := by
  obtain ⟨good,s,e⟩ := A.selected F g seed order.reverse
  have count := A.accounting F g seed [] order
  rw [List.append_nil,e,List.length_append,scan,boundaries,List.length_nil] at count
  exact ⟨_,s,by omega,e ▸ A.unique F g seed _ nd,e ▸ A.sound F g seed _ nd ok⟩

end Tips

end BurntLimit.Rate.Scan
