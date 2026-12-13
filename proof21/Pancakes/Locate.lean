import Pancakes.Refine
namespace Pancakes
open List Tok
variable {n a b c d i j k l w z B x y : Nat} {p q r u : Row} {P : Guard}
    {f g : Env} {t : Tok} {ts us vs : View} {e : Edges}

/-- Either the unnamed part avoids a predicate, or one particular gap supplies it. -/
theorem locate (h : Fits n f anyVal ts p w) (R : Nat → Prop) :
    Fits n f (fun v => ¬ R v) ts p w ∨
    ∃ l r u v t i j k, ts=l++gap::r ∧ p=u++(v++t) ∧ w=i+(j+k) ∧
      Fits n f anyVal l u i ∧ Stack n v j ∧ (∃ y ∈ v, R y) ∧ Fits n f anyVal r t k := by
  induction h with
  | nil => exact .inl .nil
  | @cons tok rest p q i j part fit ih =>
    rcases ih with ok|⟨l,r,u,v,t,a,b,c,h1,h2,h3,hl,hv,hy,hr⟩
    · cases part with
      | named h => exact .inl (.cons (.named h) ok)
      | hole h _ =>
        by_cases hy : ∃ y ∈ p, R y
        · exact .inr ⟨[],_,[],p,_,0,_,_,rfl,rfl,by omega,.nil,h,hy,fit⟩
        · exact .inl (.cons (.hole h (by intro x hx ex; exact hy ⟨x,hx,ex⟩)) ok)
    · exact .inr ⟨tok::l,r,p++u,v,t,i+a,b,c,by rw [h1];rfl,
        by simp [h2],by omega,.cons part hl,hv,hy,hr⟩

theorem Stack.locate (h : Stack n q w) (hy : y ∈ q) :
    ∃ a b p r u i j, q=p++(r++u) ∧ w=i+(cost r+j) ∧
      Stack n p i ∧ Arc n a b r ∧ y ∈ r ∧ Stack n u j := by
  induction h with
  | nil => simp at hy
  | @cons x z p q w h g ih =>
    rcases mem_append.mp hy with hp|hq
    · exact ⟨_,_,[],p,q,0,_,rfl,by omega,.nil,h,hp,g⟩
    · obtain ⟨a,b,t,r,u,i,j,he,hw,s1,s2,hy,s3⟩ := ih hq
      exact ⟨a,b,p++t,r,u,_,j,by simp [he],by omega,.cons h s1,s2,hy,s3⟩

def ports : View → List Nat
| [] => []
| gap::ts => ports ts
| run a b::ts => a :: (if a=b then ports ts else b::ports ts)

theorem portCons : x ∈ ports (run a b :: ts) ↔ x=a ∨ x=b ∨ x ∈ ports ts := by
  by_cases h : a=b <;> simp [ports,h]
theorem portApp : ports (ts++us) = ports ts ++ ports us := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [ports,ih] <;> split <;> simp

theorem Fits.member (h : Fits n f P ts p w) (hx : x ∈ ports ts) : f x ∈ p := by
  induction h with
  | nil => simp [ports] at hx
  | cons part _ ih =>
    cases part with
    | hole => exact mem_append_right _ (ih hx)
    | named h =>
      rcases portCons.mp hx with rfl|rfl|hs
      · exact mem_append_left _ h.left
      · exact mem_append_left _ h.right
      · exact mem_append_right _ (ih hs)

theorem Fits.neighbor (h : Fits n f (fun v => ¬ Near n x v) ts p w) (hy : y ∈ p)
    (ad : Near n x y) (nd : p.Nodup) (lt : InRange n p) (lx : x < n) (no : x ∉ p) :
    ∃ a ∈ ports ts, f a = y := by
  induction h with
  | nil => simp at hy
  | @cons tok ts u v i j part _ ih =>
    obtain ⟨nu,nv,_⟩ := nodup_append.mp nd
    simp only [mem_append,not_or] at no
    rcases mem_append.mp hy with hu|hv
    · cases part with
      | hole _ g => exact False.elim (g _ hu ad)
      | @named a b _ h =>
        rcases interior h hu ad (fun _ hi => lt _ (mem_append_left _ hi)) lx nu no.1 with h1|h2
        · exact ⟨a,portCons.mpr (.inl rfl),h1.symm⟩
        · exact ⟨b,portCons.mpr (.inr (.inl rfl)),h2.symm⟩
    · obtain ⟨a,ha,eq⟩ := ih hv nv (fun _ hi => lt _ (mem_append_right _ hi)) no.2
      refine ⟨a,?_,eq⟩
      cases tok with
      | gap => exact ha
      | run => exact portCons.mpr (.inr (.inr ha))

/-- The three ways for a neighbor to occur in an uninspected gap. -/
def fresh (l r : View) (e : Edges) (z x : Nat) : List State :=
  let make := fun t y => State.mk (l++[gap,t,gap]++r) ((x,y)::e) (z+2)
  [make (run z z) z,make (run z (z+1)) z,make (run z (z+1)) (z+1)]

def positions : View → List (View × View)
| [] => []
| t::ts =>
  let rest := (positions ts).map (fun (l,r) => (t::l,r))
  match t with
  | gap => ([],ts)::rest
  | run _ _ => rest

theorem position (l r : View) : (l,r) ∈ positions (l++gap::r) := by
  induction l with
  | nil => simp [positions]
  | cons t l ih =>
    have h : (t::l,r) ∈ (positions (l++gap::r)).map (fun (a,b) => (t::a,b)) :=
      mem_map.mpr ⟨(l,r),ih,rfl⟩
    cases t with
    | gap => exact mem_cons_of_mem _ h
    | run => exact h

theorem freshSound (he : Holds n f e) (h1 : Fits n f anyVal ts p i)
    (h2 : Fits n f anyVal us r j) (sq : Stack n q w)
    (s : small (ts++gap::us) z) (o : old e z)
    (pm : (p++(q++r)).Perm (range n))
    (ih : Below n B (weight (ts++gap::us)+(i+(w+j))))
    (hx : x ∈ ports (ts++gap::us)) (xz : x < z)
    (hy : y ∈ q) (ad : Near n (f x) y)
    (ok : ∀ t ∈ fresh ts us e z x, Covered B t) :
    Won n B (p++(q++r)) (weight (ts++gap::us)+(i+(w+j))) := by
  have other : f x ∈ p ∨ f x ∈ r := by
    rw [portApp,mem_append] at hx
    exact hx.imp (fun a => h1.member a) (fun a => h2.member a)
  have no : f x ∉ q := by
    intro m
    obtain ⟨_,nr,ds⟩ := nodup_append.mp (pm.nodup_iff.mpr nodup_range)
    rcases other with h|h
    · exact ds _ h _ (mem_append_left _ m) rfl
    · exact (nodup_append.mp nr).2.2 _ m _ h rfl
  have lq : InRange n q := rangeOf pm (by intro v hv;simp [hv])
  have lx : f x < n := mem_range.mp (pm.subset (by rcases other with hi|hi <;> simp [hi]))
  have nq := (nodup_append.mp (nodup_append.mp (pm.nodup_iff.mpr nodup_range)).2.1).1
  obtain ⟨a,b,u,t,v,i1,i2,eq,ew,hg,ar,yt,hv⟩ := sq.locate hy
  have inside : t ⊆ q := by intro i hi; simp [eq,hi]
  have subnd : t.Nodup := by
    rw [eq] at nq
    exact (nodup_append.mp (nodup_append.mp nq).2.1).1
  have edge := interior ar yt ad (fun _ hi => lq _ (inside hi)) lx subnd (fun h => no (inside h))
  obtain ⟨tok,form,one,bal⟩ := showRun f z ar
  let g := ext f z a b
  have hmid : Fits n g anyVal [gap,tok,gap] q (i1+(0+i2)) := by
    rw [eq]
    exact .cons (.hole hg (by simp [anyVal])) (.cons one
      (Piece.hole hv (P:=anyVal) (by simp [anyVal])).fit)
  have target : ∃ d, g d = y ∧
      State.mk (ts++[gap,tok,gap]++us) ((x,d)::e) (z+2) ∈ fresh ts us e z x := by
    rcases form with ⟨rfl,rfl⟩|rfl
    · exact ⟨z,by simp [g,ext];omega,by simp [fresh]⟩
    · rcases edge with rfl|rfl
      · exact ⟨z,by simp [g,ext],by simp [fresh]⟩
      · exact ⟨z+1,by simp [g,ext],by simp [fresh]⟩
  obtain ⟨d,hd,mem⟩ := target
  have valid : Holds n g [(x,d)] := by
    intro u v m
    simp at m
    obtain ⟨hu,hv⟩ := m; subst u; subst v
    rw [hd,show g x=f x from kept f z a b x xz]
    exact ad
  apply swapGap he h1 h2 s o pm ih (kept f z a b) valid hmid _ (ok _ mem)
  simp [bal,ew]; omega
end Pancakes
