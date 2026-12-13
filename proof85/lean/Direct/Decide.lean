import Direct.Locate
namespace Pancakes.Direct
open List Tok

variable {n a b i j k l w z W x : Nat} {p q r : Row} {f g : Env}
    {ts us vs : View} {e : Edges} {xs : Row} {s : State}

/-- Each instruction either settles an episode or selects one child. -/
abbrev Action (n : Nat) (p : Row) (W : Nat) (kids : List State) :=
  Progress n p W ⊕ Pick n p W kids

def ask {cmd last : Row}
    (s : small ts z) (o : old e z)
    (ex : execute e ts cmd = some (run x b :: us,k))
    (hx : x ∈ ports ts) (xz : x < z)
    (ends : onlyGaps us → settled ts ((x,b)::e) last)
    (he : Holds n f e) (h : Pack n f ts p w) (pm : p.Perm (range n)) :
    Action n p (weight ts+w) (choices ts e z x us) := by
  let test := fun i => decide (Near n (f x) (f i))
  match found : (ports us).find? test with
  | some i =>
    have mem : i ∈ ports us := mem_of_find?_eq_some found
    have link : Near n (f x) (f i) := of_decide_eq_true (show test i from find?_some found)
    exact .inr ⟨⟨ts,(x,i)::e,z⟩,mem_append_left _ (mem_map.mpr ⟨i,mem,rfl⟩),
      ⟨f,w,Holds.add he link,h,Nat.le_refl _⟩⟩
  | none =>
    cases locate (f x) h with
    | absent avoid =>
      have closeFacts : onlyGaps us ∧ w=0 ∧ Near n (f x) (f b) := by
        obtain ⟨q',g',hq'⟩ := execSound cmd he avoid ex
        obtain ⟨u',v',hv',chain',other'⟩ := hq'.runcons
        have pq' := g'.perm.symm.trans pm
        rw [hv'] at pq'
        rcases complete chain' pq' with ⟨empty,edge,_⟩|⟨y,ymem,ad⟩
        · have hh := other'.only empty
          exact ⟨hh.1,hh.2,edge⟩
        · obtain ⟨_,h2,dis⟩ := nodup_append.mp (pq'.nodup_iff.mpr nodup_range)
          have nv : f x ∉ v' := fun hm => dis _ chain'.left _ hm rfl
          obtain ⟨a,ma,ea⟩ := other'.neighbor ymem ad h2
            (rangeOf pq' (by intro i hi; simp [hi])) (mem_range.mp (pq'.subset (mem_append_left _ chain'.left))) nv
          have neg := find?_eq_none.mp found a ma
          simp [test,ea,ad] at neg
      exact .inl (close last (ends closeFacts.1) (Holds.add he closeFacts.2.2)
        h closeFacts.2.1 pm)
    | @found l r u v t i j k' eq ep ew hl st matchFound hr =>
      subst ts p w
      exact .inr ((newTarget he hl hr st s o pm hx xz matchFound).map
        (by intro a ha; exact mem_append_right _ (mem_flatMap.mpr ⟨(l,r),position l r,ha⟩)))

def act (op : Op) {kids : List State} (ok : nextStates s op = some kids)
    (input : Input n p W s) (pm : p.Perm (range n)) : Action n p W kids := by
  obtain ⟨ts,e,z⟩ := s
  obtain ⟨f,w,he,pack,price⟩ := input
  cases op with
  | pay cmd =>
    simp [nextStates] at ok
    exact .inl ((pay cmd ok.1 he pack pm).relax price)
  | empty =>
    simp [nextStates] at ok
    obtain ⟨rfl,_⟩ := ok
    cases pack
    have hn := pm.symm.eq_nil
    exact .inl (.done (by rw [hn];exact (Script.nil _).loosen (by unfold allowance;omega)))
  | project cmd =>
    simp [nextStates] at ok
    subst kids
    obtain ⟨v,h,⟨le⟩⟩ := project cmd pack (pm.nodup_iff.mpr nodup_range)
    exact .inr ⟨⟨hide cmd ts,e,z⟩,by simp,⟨f,v,he,h,Nat.le_trans le price⟩⟩
  | peek i bot =>
    simp only [nextStates] at ok
    split at ok
    · rename_i us hu
      split at ok
      · rename_i h
        have eq := take_append_drop i ts
        rw [hu] at eq
        cases ok
        rw [Bool.and_eq_true] at h; obtain ⟨m,o⟩ := h
        have r := inspect (ts:=take i ts) (us:=us) bot (by rw [eq];exact m) o he
          (w:=w) (p:=p) (by rw [eq];exact pack)
        exact .inr (r.relax (by rw [eq]; exact price))
      · contradiction
    · contradiction
  | ask cmd last =>
    simp only [nextStates] at ok
    split at ok
    · rename_i a b us k h
      split at ok
      · rename_i test
        cases ok
        simp only [Bool.and_eq_true,contains_iff_mem,decide_eq_true_eq,
          Bool.or_eq_true,Bool.not_eq_true'] at test
        obtain ⟨⟨⟨⟨m,o⟩,hx⟩,xz⟩,en⟩ := test
        have r := ask (last:=last) m o h hx xz
          (fun t => en.resolve_left (by simp [t])) he pack pm
        exact r.map (fun v => v.relax price) (fun v => v.relax price)
      · contradiction
    · contradiction
end Pancakes.Direct
