import Direct.Sheet

/-!
A complete collection of disjoint cyclic intervals can always be joined,
in some order and orientation, around the label cycle. We locate the
break inside one of these intervals. This reduces a physical endgame of
arbitrary size to a problem about at most five signed pieces.
-/
namespace Pancakes.Direct.Trio
open List Endgame Endgame.Mark
variable {n a b c d i j : Nat} {s t u v l z : Pattern} {x y : Mark} {p q : Row} {r : Rows}

def plain : Mark → Mark
  | dot i => dot i
  | bar i _ => bar i false

@[simp] theorem plain_rev (x : Mark) : plain (rev x) = plain x := by cases x <;> rfl

def signs (x : Mark) : Pattern :=
  match x with
  | dot _ => [x]
  | bar .. => [x, rev x]

theorem signed {x y : Mark} (h : plain x = plain y) : x ∈ signs y := by
  cases y with
  | dot _ => cases x <;> simp_all [plain,signs]
  | bar _ b =>
    cases x with
    | dot _ => contradiction
    | bar _ c => cases b <;> cases c <;> simp_all [plain,signs, rev]

def orders : Nat → Pattern → List Pattern
  | 0, _ => [[]]
  | k+1, s => s.flatMap fun x =>
    let rest := orders k (s.erase x)
    (signs x).flatMap fun y => rest.map (y :: ·)

theorem listed (e : (t.map plain).Perm (s.map plain)) :
    t ∈ orders t.length s := by
  induction t generalizing s with
  | nil => simp [orders]
  | cons y t ih =>
    rw [map_cons] at e
    obtain ⟨x,hx,eq⟩ := mem_map.mp (e.subset (mem_cons_self ..))
    have r := e.trans ((perm_cons_erase hx).map plain)
    rw [map_cons,eq,perm_cons] at r
    rw [length_cons,orders]
    exact mem_flatMap.mpr ⟨x,hx,mem_flatMap.mpr ⟨y,signed eq.symm,
      mem_map.mpr ⟨t,ih r,rfl⟩⟩⟩

def arcs (n : Nat) (r : Rows) (u : Pattern) :=
  ∀ x ∈ u, ∃ a b, Arc n a b (Endgame.read r x)

theorem shifted (r : Rows) (l z : Pattern) (x : Mark) :
    (render r (l ++ x::z)).Perm (Endgame.read r x ++ render r (l++z)) := by
  rw [render_append,render_append]
  change (render r l ++ (Endgame.read r x ++ render r z)).Perm _
  rw [← append_assoc,← append_assoc]
  exact perm_append_comm.append_right _

theorem attach (cur : Arc n a b p) (h : Arc n c d (Endgame.read r x))
    (pm : (p ++ (Endgame.read r x ++ q)).Perm (range n))
    (next : ∃ t ∈ Endgame.read r x, Near n a t) :
    ∃ (y : Mark) (f : Nat), plain y = plain x ∧
       Arc n f b (Endgame.read r y ++ p) ∧ (Endgame.read r y).Perm (Endgame.read r x) := by
  obtain ⟨w,hw,lnk⟩ := next
  have nd := nodup_append.mp (pm.nodup_iff.mpr nodup_range)
  have no : a ∉ Endgame.read r x :=
    fun m => nd.2.2 _ cur.left _ (mem_append_left _ m) rfl
  rcases interior h hw lnk (rangeOf pm (by intro j hj;simp [hj]))
      (mem_range.mp (pm.subset (mem_append_left _ cur.left)))
      (nodup_append.mp nd.2.1).1 no with rfl|rfl
  · exact ⟨rev x,d,plain_rev _,by rw [rev_read];exact (arcRev h).join lnk.symm cur,
      by rw [rev_read];exact reverse_perm _⟩
  · exact ⟨x,c,rfl,h.join lnk.symm cur,Perm.refl _⟩

theorem buildCycle (cur : Arc n a b (render r u)) (rest : arcs n r s)
    (pm : (render r u ++ render r s).Perm (range n)) :
    ∃ t : Pattern, (t.map plain).Perm ((s++u).map plain) ∧
      (render r t).Perm (range n) ∧ Sound n r t := by
  suffices ∀ m : Nat, ∀ {s u : Pattern} {a : Nat}, s.length = m → Arc n a b (render r u) →
      arcs n r s → (render r u ++ render r s).Perm (range n) →
      ∃ t : Pattern, (t.map plain).Perm ((s++u).map plain) ∧
          (render r t).Perm (range n) ∧ Sound n r t by exact this _ rfl cur rest pm
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s u a len cur rest pm
    rcases complete cur pm with h|⟨w,hw,hn⟩
    · have e : s=[] := by
        cases s with
        | nil => rfl
        | cons x xs =>
          obtain ⟨f,g,arc⟩ := rest x (by simp)
          have m : f ∈ render r (x::xs) := mem_append_left _ arc.left
          rw [h.1] at m
          contradiction
      subst s
      exact ⟨u,by simp,by simpa [render] using pm,a,b,cur⟩
    · obtain ⟨x,hx,m⟩ := mem_flatMap.mp hw
      obtain ⟨l,z,rfl⟩ := mem_iff_append.mp hx
      obtain ⟨f,g,arc⟩ := rest x (by simp)
      have good := ((shifted r l z x).symm.append_left _).trans pm
      obtain ⟨y,c,e,near,p⟩ := attach cur arc good ⟨w,m,hn⟩
      have valid : arcs n r (l++z) := by
        intro j hj; apply rest; simp at hj ⊢; exact hj.imp_right Or.inr
      have new : (render r (y::u) ++ render r (l++z)).Perm (range n) := by
        change ((Endgame.read r y ++ render r u) ++ _).Perm _
        apply ((p.append_right _).append_right _).trans
        apply (perm_append_comm.append_right _).trans
        rwa [append_assoc]
      obtain ⟨t,eq,pt,st⟩ := ih (l++z).length (by simp at len ⊢;omega) rfl near valid new
      refine ⟨t,eq.trans ?_,pt,st⟩
      simp only [map_append,map_cons,e,append_assoc,cons_append]
      exact perm_middle.append_left _


theorem reaches (h : arcs n r s) (ne : s ≠ [])
    (pm : (render r s).Perm (range n)) :
    ∃ t : Pattern, (t.map plain).Perm (s.map plain) ∧ fits n (render r t) := by
  cases s with
  | nil => contradiction
  | cons x s =>
    obtain ⟨a,b,ar⟩ := h x (by simp)
    obtain ⟨t,eq,pt,st⟩ := buildCycle (r:=r) (u:=[x]) (s:=s)
      (by simpa [render] using ar : Arc n a b (render r [x]))
      (by intro j hj; exact h j (by simp [hj])) (by simpa [render] using pm)
    have same := eq.trans (show ((s++[x]).map plain).Perm ((x::s).map plain) from
      (perm_append_comm (l₁:=s) (l₂:=[x])).map plain)
    rcases fitsEither pt st with up|down
    · exact ⟨_,same,up⟩
    · refine ⟨invert t,?_,by rw [render_invert];exact down⟩
      simp only [invert,map_map,show plain ∘ rev = plain from funext plain_rev,map_reverse]
      exact (reverse_perm _).trans same

theorem breakInside (s : Pattern) (eq : render r s = p ++ q) (ne : q ≠ []) :
    ∃ (l : Pattern) (x : Mark) (z : Pattern) (a b : Row),
    s = l ++ x::z ∧ Endgame.read r x = a ++ b ∧ b ≠ [] ∧
      p = render r l ++ a ∧ q = b ++ render r z := by
  induction s generalizing p with
  | nil => simp [render] at eq; exact False.elim (ne eq.2)
  | cons x s ih =>
    change Endgame.read r x ++ render r s = p ++ q at eq
    if lt : p.length < (Endgame.read r x).length then
      have hp := congrArg (take p.length) eq
      rw [take_append_of_le_length (Nat.le_of_lt lt),take_left] at hp
      have split := take_append_drop p.length (Endgame.read r x)
      rw [hp] at split
      have h := eq
      conv at h => lhs;lhs;rw [← split]
      rw [append_assoc,append_cancel_left_eq] at h
      exact ⟨[],x,s,p,_,rfl,split.symm,length_pos_iff.mp (by simp;omega),rfl,h.symm⟩
    else
      have hp := congrArg (take (Endgame.read r x).length) eq
      rw [take_left,take_append_of_le_length (Nat.le_of_not_gt lt)] at hp
      have cut := take_append_drop (Endgame.read r x).length p
      rw [← hp] at cut
      conv at eq => rhs;lhs;rw [← cut]
      rw [append_assoc,append_cancel_left_eq] at eq
      obtain ⟨l,y,z,a,b,rfl,ey,nb,ea,eb⟩ := ih eq
      refine ⟨x::l,y,z,a,b,rfl,ey,nb,?_,eb⟩
      rw [ea] at cut
      simpa only [render,flatMap_cons,append_assoc] using cut.symm

def validBreak (n : Nat) (r : Rows) : Pattern × Nat → Bool
  | ([],_) => false
  | (x::t,i) =>
    let w := Endgame.read r x
    decide (w.drop i ≠ [] ∧ w.drop i ++ render r t ++ w.take i = range n)

def breaks (r : Rows) (s : Pattern) : List (Pattern × Nat) :=
  (orders s.length s).flatMap fun t =>
    match t with
    | [] => []
    | x::_ => (range (Endgame.read r x).length).map fun i => (t,i)

theorem covered (h : arcs n r s) (ne : s ≠ [])
    (pm : (render r s).Perm (range n)) :
    ∃ c ∈ breaks r s, validBreak n r c := by
  obtain ⟨t,perm,up⟩ := reaches h ne pm
  obtain ⟨l,x,z,a,b,et,eq,nb,ea,eb⟩ := breakInside t
    (take_append_drop (cutAt n (render r t)) (render r t)).symm up.1
  have move : (x::(z++l)).Perm t := by
    rw [et]
    exact perm_append_comm (l₁:=x::z) (l₂:=l)
  have e := (move.map plain).trans perm
  have listed' := listed e
  have len := e.length_eq
  rw [length_map,length_map] at len
  rw [len] at listed'
  exact ⟨(x::(z++l),a.length),mem_flatMap.mpr ⟨_,listed',mem_map.mpr
    ⟨_,mem_range.mpr (by rw [eq,length_append];have := length_pos_iff.mpr nb;omega),rfl⟩⟩,
    by
      have g := up.2
      rw [ea,eb] at g
      simp only [validBreak,decide_eq_true_eq,eq,drop_left,take_left,render_append]
      exact ⟨nb,by simpa only [append_assoc] using g⟩⟩

theorem preserved {w : Pattern} (ok : w ∈ orders i s) (m : x ∈ w) :
    plain x ∈ s.map plain := by
  induction i generalizing s w with
  | zero => simp [orders] at ok; simp [ok] at m
  | succ i ih =>
    rw [orders] at ok
    obtain ⟨u,hu,rest⟩ := mem_flatMap.mp ok
    obtain ⟨v,hv,g⟩ := mem_flatMap.mp rest
    obtain ⟨t,ht,rfl⟩ := mem_map.mp g
    rcases mem_cons.mp m with rfl|a
    · have eq : plain x = plain u := by
        cases u <;> simp only [signs,mem_cons,not_mem_nil,or_false] at hv
        · rw [hv]
        · rcases hv with rfl|rfl <;> simp
      exact mem_map.mpr ⟨_,hu,eq.symm⟩
    · exact map_subset _ erase_subset (ih ht a)


structure CutPoint (n : Nat) (r : Rows) (s : Pattern) where
  x : Mark
  tail : Pattern
  left : Row
  right : Row
  listed : x :: tail ∈ orders s.length s
  atSplit : AtSplit r x left right
  sorted : right ++ render r tail ++ left = range n

def pinpoint (h : arcs n r s) (ne : s ≠ [])
    (pm : (render r s).Perm (range n)) : CutPoint n r s := by
  match found : (breaks r s).find? (validBreak n r) with
  | none =>
    exfalso
    obtain ⟨c,m,g⟩ := covered h ne pm
    exact find?_eq_none.mp found c m g
  | some ([],i) => have bad := find?_some found;contradiction
  | some (x::t,i) =>
    have ok := find?_some found
    simp only [validBreak,decide_eq_true_eq] at ok
    refine ⟨x,t,_,_,?_,⟨(take_append_drop i _).symm,ok.1⟩,ok.2⟩
    obtain ⟨u,hu,rest⟩ := mem_flatMap.mp (mem_of_find?_eq_some found)
    cases u with
    | nil => contradiction
    | cons y u =>
      obtain ⟨_,_,eq⟩ := mem_map.mp rest
      rw [← Prod.mk.inj eq |>.1]
      exact hu
#print axioms pinpoint
end Pancakes.Direct.Trio
