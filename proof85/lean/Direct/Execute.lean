import Direct.Last

namespace Pancakes.Direct
open List Tok
variable {n a b i j k l w z B : Nat} {p q r : Row} {f g : Env}
    {ts us vs : View} {e : Edges}

/-- Expose a compulsory named token. -/
structure RunSplit (n : Nat) (f : Env) (a b : Nat) (ts : View) (p : Row) (w : Nat) where
  left : Row
  right : Row
  eq : p = left ++ right
  arc : Arc n (f a) (f b) left
  tail : Pack n f ts right w

def Pack.runCons (h : Pack n f (run a b :: ts) p w) : RunSplit n f a b ts p w := by
  cases h with
  | cons h t =>
    cases h with
    | named ar => exact ⟨_,_,rfl,ar,by simpa using t⟩

/-- Translate symbolic cuts and zero-cost joins into physical prefix lengths. -/
def executePlan (he : Holds n f e) (cmd : Row) {ts us : View} {p : Row} {k w : Nat}
    (h : Pack n f ts p w) (ok : execute e ts cmd = some (us,k)) :
    (q : Row) × Script p q k × Pack n f us q w := by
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
        obtain ⟨s,h1,h2⟩ := executePlan he cmd (lft.rev.cat rgt) hu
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
              have merged : Pack n f (run a g :: more) v y := by
                rw [hv,hv2,← append_assoc]
                simpa using Pack.cons (Tile.named (one.join (he.link lnk) two)) l2
              exact executePlan he cmd (ts:=ts.take (c/2) ++ run a g :: more)
                (by rw [ep,ew];exact lft.cat merged) ok

/-- Close the current stack, or deliver a strictly cheaper decomposition of
the result together with all moves needed to reach it. -/
inductive Progress (n : Nat) (p : Row) (w : Nat) : Type
| done (cs : Script p (range n) (allowance w / 5))
| step {q : Row} {k v : Nat} (cs : Script p q k) (rest : Pile n q v)
    (lt : v < w) (bill : allowance v + 5*k ≤ allowance w)

def Progress.relax (h : Progress n p i) (le : i ≤ j) : Progress n p j := by
  cases h with
  | done cs => exact .done (cs.loosen (by have := allowance_mono le;omega))
  | step cs rest lt bill =>
    exact .step cs rest (by omega) (by have := allowance_mono le;omega)

theorem gapWeight (h : Pack n f ts p w) : w=0 ∨ 8 ≤ w := by
  induction h with
  | nil => exact .inl rfl
  | @cons t ts u v i j z tail ih =>
    cases z with
    | named _ => simpa
    | hole h =>
      cases h with
      | nil => simpa
      | cons => unfold cost; split <;> omega

def Pack.stripEmpty {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w) (hw : w = 0) :
    Pack n f (strip ts) p 0 := by
  cases h with
  | nil => exact .nil
  | cons a t =>
    rw [Nat.add_eq_zero_iff] at hw
    have tail := Pack.stripEmpty t hw.2
    cases a with
    | hole h => simpa [strip,h.forget.empty hw.1] using tail
    | named h => simpa [strip] using Pack.cons (Tile.named h) tail

def Pack.leading {p q : Row} {i j : Nat} {ts : View} (head : Pile n p i)
    (tail : Pack n f ts q j) : Pack n f (Trio.frontGap ts) (p++q) (i+j) := by
  cases tail with
  | nil => exact .cons (.hole head) .nil
  | cons h t =>
    cases h with
    | named h => exact .cons (.hole head) (.cons (.named h) t)
    | hole h => simpa [Trio.frontGap,append_assoc,Nat.add_assoc] using
        Pack.cons (Tile.hole (head.cat h)) t

def Pack.joinGaps {p : Row} {w : Nat} {ts : View} (h : Pack n f ts p w) :
    Pack n f (Trio.tight ts) p w := by
  cases h with
  | nil => exact .nil
  | cons a t =>
    cases a with
    | hole h => exact Pack.leading h t.joinGaps
    | named h => exact .cons (.named h) t.joinGaps

def Pack.slim (h : Pack n f ts p w) : Pack n f (Trio.squeeze ts w) p w := by
  unfold Trio.squeeze
  split
  · rename_i eq;exact eq.symm ▸ h.stripEmpty eq
  · exact h.joinGaps

def useRule (cmd : Row) (he : Holds n f e) (h : Pack n f ts p w)
    (pm : p.Perm (range n)) (ok : Trio.reserved ts e cmd k z w) :
    Script p (range n) (k+(z+2)/5) := by
  unfold Trio.reserved at ok
  cases menu : Trio.choose ts cmd z w with
  | mk j i =>
    simp only [menu] at ok
    cases start : execute e ts (cmd.take j) with
    | none => simp [start] at ok
    | some val =>
      obtain ⟨mid,a⟩ := val
      simp only [start] at ok
      cases stop : execute e (Trio.squeeze mid w) (Trio.rule i).suffix with
      | none => simp [stop] at ok
      | some val =>
        obtain ⟨last,b⟩ := val
        simp only [stop,decide_eq_true_eq] at ok
        obtain ⟨lt,price,hidden,form,act,le⟩ := ok
        have safe := Trio.licensed i lt
        rw [Trio.Rule.safe,price,hidden,form,act] at safe
        obtain ⟨x,g,st⟩ := executePlan he _ h start
        let post := Trio.recover _ he st.slim (g.perm.symm.trans pm) stop safe
        exact (g.seq post).loosen (by omega)

def pay (cmd : Row) (ok : funded ts e cmd) (he : Holds n f e)
    (h : Pack n f ts p w) (pm : p.Perm (range n)) : Progress n p (weight ts+w) := by
  unfold funded at ok
  cases hu : execute e ts cmd with
  | none => simp [hu] at ok
  | some val =>
    obtain ⟨us,k⟩ := val
    simp only [hu,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
    have low := allowance_low (weight ts+w)
    if enough : 20 + 5*k ≤ allowance (weight ts+w) then
      if budget : allowance (weight us+w) + 5*k ≤ allowance (weight ts+w) then
        obtain ⟨q,g,hs⟩ := executePlan he cmd h hu
        obtain ⟨u,st,⟨le⟩⟩ := hs.pile (g.perm.nodup_iff.mp (pm.nodup_iff.mpr nodup_range))
        have := allowance_mono le
        exact .step g st (by omega) (by omega)
      else
        have test := shielded (bound:=allowance (weight ts+w)) h ok.2.2 (Nat.le_refl _) enough (by omega) budget
        exact .done ((useRule cmd he h pm test).loosen (by omega))
    else
      have hw : w=0 := by have := gapWeight h;omega
      subst w
      rw [Nat.add_zero] at enough ⊢
      exact .done (Endgame.useEnd (ok.2.1.resolve_left enough) h he pm)



def finishPlan (cmd : Row) (ok : finish (endAllowance ts) ts e cmd) (he : Holds n f e)
    (h : Pack n f ts p w) (hw : w = 0) (pm : p.Perm (range n)) :
    Progress n p (weight ts+w) := by
  unfold finish at ok
  split at ok
  · rename_i a b k hu
    simp at ok
    obtain ⟨q,g,hs⟩ := executePlan he cmd (h.stripEmpty hw) hu
    obtain ⟨u,v,hq,chain,rest⟩ := hs.runCons
    cases rest
    simp at hq
    subst q
    if enough : 5*(k+4) ≤ weight ts + endAllowance ts then
      exact .done ((g.seq (align chain (g.perm.symm.trans pm))).loosen (by simp only [hw,Nat.add_zero];unfold endAllowance at enough;have := allowance_low (weight ts);omega))
    else
      have ab : a=b := (ok.resolve_left enough).1
      have hk : k=0 := (ok.resolve_left enough).2
      have eq : u = range n := by
        subst b
        have pu := g.perm.symm.trans pm
        have e := chain.same (pu.nodup_iff.mpr nodup_range)
        have mem : f a ∈ range n := pu.subset chain.left
        have ln := pu.length_eq
        rw [e,length_singleton,length_range] at ln
        rw [← ln] at mem ⊢
        have zero : f a = 0 := by simpa using mem
        rw [e,zero];rfl
      exact .done ((eq ▸ g : Script p (range n) k).loosen (by unfold allowance;omega))
  · contradiction

def close (cmd : Row) (ok : settled ts e cmd) (he : Holds n f e)
    (h : Pack n f ts p w) (hw : w = 0) (pm : p.Perm (range n)) :
    Progress n p (weight ts+w) := by
  if fin : finish (endAllowance ts) ts e cmd then exact finishPlan cmd fin he h hw pm
  else
    have pos := (Bool.or_eq_true _ _ |>.mp ok).resolve_left fin
    exact (pay cmd pos he (h.stripEmpty hw) pm).relax
      (by simp)

end Pancakes.Direct
