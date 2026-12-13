import Direct.Execute
namespace Pancakes.Direct
open List Tok

variable {n a b i j k l w z B : Nat} {p q r : Row} {f g : Env}
    {ts us vs : View} {e : Edges} {xs : Row} {s : State}

/-- Everything needed to make a local decision. The budget counts the
visible and hidden pieces exactly once. -/
structure Input (n : Nat) (p : Row) (W : Nat) (s : State) where
  env : Env
  hidden : Nat
  valid : Holds n env s.e
  pack : Pack n env s.ts p hidden
  price : weight s.ts + hidden ≤ W

def Pack.agree {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w)
    (s : small ts z) (le : keep f g z) : Pack n g ts p w := by
  cases h with
  | nil => exact .nil
  | cons a t =>
    rw [small,all_cons,Bool.and_eq_true] at s
    apply Pack.cons _ (Pack.agree t s.2 le)
    cases a with
    | hole h => exact .hole h
    | @named a b _ h =>
      have u : a < z ∧ b < z := of_decide_eq_true s.1
      exact .named (by rw [le a u.1, le b u.2];exact h)

def Pack.renamed {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w)
    (sub : ports ts ⊆ xs) : Pack n (pull xs f) (ts.map (renameT xs)) p w := by
  cases h with
  | nil => exact .nil
  | cons part t =>
    cases part with
    | hole h => exact .cons (.hole h) (Pack.renamed t sub)
    | @named a b _ h =>
      have ha := sub (portCons.mpr (.inl rfl))
      have hb := sub (portCons.mpr (.inr (.inl rfl)))
      exact .cons (.named (by rw [unpull f ha,unpull f hb];exact h))
        (Pack.renamed t (fun _ x => sub (portCons.mpr (.inr (.inr x)))))

theorem holdsNormal (he : Holds n f s.e) :
    Holds n (pull (ports s.ts) f) (normal s).e := by
  let xs := ports s.ts
  intro a b ab
  rw [normal] at ab
  simp only [mem_sortEdges,pairs,mem_filterMap] at ab
  obtain ⟨⟨u,v⟩,uv,g⟩ := ab
  change (if xs.contains u && xs.contains v then some
      (min (keyOf xs u) (keyOf xs v),max (keyOf xs u) (keyOf xs v)) else none) = some (a,b) at g
  split at g
  · rename_i h
    simp only [Bool.and_eq_true,contains_iff_mem] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at g
    obtain ⟨rfl,rfl⟩ := g
    rcases Nat.le_total (keyOf xs u) (keyOf xs v) with le|le
    · rw [Nat.min_eq_left le,Nat.max_eq_right le,unpull f h.1,unpull f h.2]
      exact he u v uv
    · rw [Nat.min_eq_right le,Nat.max_eq_left le,unpull f h.1,unpull f h.2]
      exact Or.symm (he u v uv)
  · contradiction

def Input.normalize (r : Input n p w s) : Input n p w (normal s) :=
  ⟨_,_,holdsNormal (s:=s) r.valid,r.pack.renamed (fun _ h => h),by
    have eq := (renameFit (xs:=ports s.ts) r.pack.forget (fun _ h => h)).2
    exact Nat.le_trans (Nat.le_of_eq (congrArg (· + r.hidden) eq)) r.price⟩

def project (cmd : Row) {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w)
    (nd : p.Nodup) :
    (v : Nat) × Pack n f (hide cmd ts) p v ×' PLift (weight (hide cmd ts)+v ≤ weight ts+w) := by
  cases cmd with
  | nil => exact ⟨_,h,⟨Nat.le_refl _⟩⟩
  | cons c cs =>
    cases c with
    | zero =>
      cases ts with
      | nil => exact project cs h nd
      | cons t ts =>
        cases h with
        | cons a b =>
          obtain ⟨v,hv,⟨le⟩⟩ := project cs b (nodup_append.mp nd).2.1
          exact ⟨_,.cons a hv,⟨by simp [hide]; omega⟩⟩
    | succ k =>
      obtain ⟨a,b,i,j,ep,ew,lft,rgt⟩ := h.cut k
      rw [ep] at nd ⊢
      obtain ⟨n1,n2,_⟩ := nodup_append.mp nd
      obtain ⟨u,h,⟨le⟩⟩ := lft.pile n1
      obtain ⟨v,hv,⟨lt⟩⟩ := project cs rgt n2
      have eq := weight_app (ts.take k) (ts.drop k)
      rw [take_append_drop] at eq
      exact ⟨_,.cons (.hole h) hv,⟨by simp [hide]; omega⟩⟩

def replaceGap {more : Edges} (he : Holds n f e)
    (h1 : Pack n f ts p i) (h2 : Pack n f us r j)
    (s : small (ts++gap::us) z) (o : old e z)
    (agree : keep f g z) (extra : Holds n g more)
    (refined : Pack n g vs q k) (balance : weight vs+k = w) :
    Input n (p++(q++r)) (weight (ts++gap::us)+(i+(w+j))) ⟨ts++vs++us,more++e,z+2⟩ := by
  simp only [small,all_append,all_cons,Bool.and_eq_true,true_and] at s
  have hh : Holds n g (more++e) := by
    intro a b ab
    rcases mem_append.mp ab with h|h
    · exact extra a b h
    · exact he.kept o agree a b h
  have combined := ((h1.agree s.1 agree).cat refined).cat (h2.agree s.2 agree)
  rw [append_assoc p] at combined
  exact ⟨g,_,hh,combined,by simp only [weight_app,weight_cons,gapCost];omega⟩

end Pancakes.Direct
