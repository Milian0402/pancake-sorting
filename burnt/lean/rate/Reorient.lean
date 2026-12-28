import rate.Protected

/-!
Preserve the short cycle test when the surviving seams are
permuted and either orientation of each pair may be present.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Runs
namespace Scan
variable {ps qs : Chain} {es gs hs : Links} {F : Ground} {i j k g b : Nat}

def shared (gs : Links) (e : Int × Int) := decide (e ∈ gs ∨ e.swap ∈ gs)

def facing (gs : Links) (e : Int × Int) := if e ∈ gs then e else e.swap

private theorem turn (r : F.Route i j k es) :
    F.Route i j k (es.map (facing gs)) := by
  induction r with
  | here => exact .here _
  | old p q => exact .old p q
  | added x y =>
    simp only [List.map_cons,List.map_nil,facing]
    split
    · exact .added _ _
    · exact .backward _ _
  | backward x y =>
    simp only [List.map_cons,List.map_nil,facing]
    split
    · exact .backward _ _
    · exact .added _ _
  | seq _ _ a b => rw [List.map_append]; exact .seq a b

private theorem ports_of_mem {e : Int × Int} (m : e ∈ es) :
    e.1 ∈ ports es ∧ e.2 ∈ ports es := by
  induction es with
  | nil => contradiction
  | cons p es ih =>
    obtain ⟨a,b⟩ := p
    rw [ports]
    rcases List.mem_cons.mp m with rfl|u
    · simp
    · obtain ⟨l,r⟩ := ih u
      exact ⟨.tail _ (.tail _ l),.tail _ (.tail _ r)⟩

private theorem only_one (nd : (ports es).Nodup) {x y : Int}
    (m : (x,y) ∈ es) (n : (y,x) ∈ es) : False := by
  induction es with
  | nil => contradiction
  | cons p es ih =>
    obtain ⟨a,b⟩ := p
    rw [ports,List.nodup_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with u|u
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      rcases List.mem_cons.mp n with e|v
      · obtain ⟨rfl,_⟩ := Prod.mk.inj e
        exact nd.1 (.head _)
      exact nd.1 (.tail _ (ports_of_mem v).2)
    rcases List.mem_cons.mp n with e|v
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact nd.1 (.tail _ (ports_of_mem u).2)
    exact ih nd.2.2 u v

private theorem inject (nd : (ports es).Nodup) {x y : Int × Int}
    (m : x ∈ es) (n : y ∈ es) (eq : facing gs x = facing gs y) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [facing,Prod.swap] at eq
  split at eq <;> split at eq <;> obtain ⟨e,f⟩ := Prod.mk.inj eq <;> subst_vars
  · rfl
  · exact (only_one nd m n).elim
  · exact (only_one nd m n).elim
  · rfl

theorem reorient (safe : F.Safe g gs) (nd : (ports es).Nodup)
    (inside : ∀ e ∈ es, shared gs e = true) : F.Safe g es := by
  intro i k ls route small once sub
  have uniq : (ls.map (facing gs)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ once
    intro a b l r ne eq
    exact ne (inject nd (sub l) (sub r) eq)
  have v : ls.map (facing gs) ⊆ gs := by
    intro e m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    have := of_decide_eq_true (inside _ (sub mx))
    unfold facing
    split <;> grind
  exact List.map_eq_nil_iff.mp (safe (turn route) small uniq v)

theorem matched (sub : gs.Sublist es) : gs.length ≤ es.countP (shared gs) := by
  have p := List.Sublist.countP_le (p := shared gs) sub
  rw [List.countP_eq_length_filter,List.filter_eq_self.mpr (by
    intro x m; simp [shared,m])] at p
  exact p

theorem select_ports (d : (ports es).Nodup) (gs : Links) :
    (ports (es.filter (shared gs))).Nodup := by
  have aux (es : Links) : (ports (es.filter (shared gs))).Sublist (ports es) := by
    induction es with
    | nil => exact .slnil
    | cons x es ih =>
      obtain ⟨u,v⟩ := x
      rw [List.filter_cons,ports]
      split
      · exact .cons_cons _ (.cons_cons _ ih)
      exact .cons _ (.cons _ ih)
  exact (aux es).nodup d

theorem survive (safe : F.Safe g gs) (nd : (ports es).Nodup) :
    F.Safe g (es.filter (shared gs)) :=
  reorient safe (select_ports nd _) (fun _ m => (List.mem_filter.mp m).2)

def credit (gs : Links) (e : Int × Int) := shared gs (e.2,-e.1)

theorem credit_weight (gs es : Links) :
    (es.flatMap (fun e => bond (-e.2) e.1)).countP (credit gs) = 2*es.countP (shared gs) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [List.flatMap_cons,List.countP_append,ih,List.countP_cons]
    have eq : credit gs (-y,x) = shared gs (x,y) := by simp [credit]
    have eq' : credit gs (-x,y) = shared gs (x,y) := by simp [credit,shared,or_comm]
    simp only [bond,List.countP_cons,Int.neg_neg,eq,eq',List.countP_nil]
    split <;> omega

end Scan
end BurntLimit.Rate
