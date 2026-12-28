import rate.LocalTests

/-!
Each surviving contact of the input roster is a selected arrow. A
nontrivial row therefore follows a single directed path, possibly read
in reverse with all visit signs exchanged.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks

variable {xs ys : Word} {h i : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool} {dir : Nat → Bool}

namespace Input
def senderName (dir : Nat → Bool) (x : Nat) := PhaseRows.name (x,dir x)

@[simp] theorem sender_index (dir : Nat → Bool) (x : Nat) :
    visitIndex (senderName dir x) = x := by
  simp [senderName,PhaseRows.name,visitIndex]
  split <;> simp_all <;> omega

theorem sender_ne_neg (dir : Nat → Bool) (x y : Nat) :
    senderName dir x ≠ -senderName dir y := by
  intro eq
  have same : x = y := by
    rw [← sender_index dir x,eq]
    simpa [visitIndex] using sender_index dir y
  subst y
  simp [senderName,PhaseRows.name] at eq
  split at eq <;> omega

private theorem decode_side {z : Int} {x : Nat} {r : Bool} {s : Slot}
    (nd : ((active xs ys past).flatMap ports).Nodup)
    (valid : z ≠ 0) (hit : visitIndex z ∈ ids (active xs ys past))
    (sel : Dependencies.side xs ys past x r = some s)
    (val : PhaseRows.out (active xs ys past) z = -endpoint (residual ys xs) s) :
    z = PhaseRows.name (x,r) := by
  unfold Dependencies.side at sel
  obtain ⟨e,he,eq⟩ := Option.bind_eq_some_iff.mp sel
  have pos : x ∈ ids (active xs ys past) :=
    List.mem_range.mpr (List.getElem?_eq_some_iff.mp he).choose
  have ends : endpoint (active xs ys past) (x,r) = endpoint (residual ys xs) s := by
    rw [(lookup_sound eq).2]
    simp [endpoint,atCut,List.getD_eq_getElem?_getD,he]
  obtain ⟨b,showName⟩ : ∃ b, z = PhaseRows.name (visitIndex z,b) := by
    cases z with
    | ofNat i =>
      cases i with
      | zero => contradiction
      | succ i => exact ⟨false,rfl⟩
    | negSucc i => exact ⟨true,rfl⟩
  have arm : PhaseRows.out (active xs ys past) z = -endpoint (active xs ys past) (visitIndex z,b) :=
    (congrArg (PhaseRows.out _) showName).trans (PhaseRows.output _ _)
  rw [← ends] at val
  have same := endpoint_inj nd (mem_names.mpr hit) (mem_names.mpr pos)
    (Int.neg_inj.mp (arm.symm.trans val))
  exact showName.trans (congrArg PhaseRows.name same)

private theorem adjacent_internal {out : Int → Int} {a b : Int} {u : Word}
    (ab : (a,b) ∈ directed u) :
    (out a,-out (-b)) ∈ internal out u ∧ a ∈ u ∧ b ∈ u := by
  induction u with
  | nil => simp [directed] at ab
  | cons x u ih =>
    cases u with
    | nil => simp [directed] at ab
    | cons y u =>
      rcases List.mem_cons.mp ab with h|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simp [internal,Batching.joins,bond]
      · obtain ⟨z,l,r⟩ := ih m
        rw [internal,Batching.joins]
        exact ⟨List.mem_append_right _ z,.tail _ l,.tail _ r⟩

private theorem selected {j : Nat} (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (m : j ∈ keep) :
    ∃ x y, Dependencies.Edge (Dependencies.input xs ys past (disp past)) keep x j y := by
  have t := sub m
  have both (s : Slot) (eq : s.1 = j) :
      ∃ x, Dependencies.At (Dependencies.input xs ys past (disp past)) x s := by
    have ms : s ∈ names (retained xs ys past) := mem_names.mpr (eq.symm ▸ t)
    have all := live_slots vx vy labels ok.trace
    rw [← sites_order] at all
    obtain ⟨site,loc,atSite⟩ := List.mem_flatten.mp (all.mem_iff.mpr ms)
    obtain ⟨x,lt,hx⟩ := List.getElem_of_mem loc
    exact ⟨x,site,(List.getElem?_eq_getElem lt).trans (congrArg some hx),atSite⟩
  obtain ⟨x,a⟩ := both (tailSlot (disp past) j) rfl
  obtain ⟨y,c⟩ := both (headSlot (disp past) j) rfl
  exact ⟨x,y,m,a,c⟩

private theorem split_sides {j : Nat} {a b : Int} {blue : Edges}
    (d : Display) (hit : (a,-b) ∈ PhaseRows.both (atCut blue j)) :
    (a = -endpoint blue (tailSlot d j) ∧ b = -endpoint blue (headSlot d j)) ∨
    (b = -endpoint blue (tailSlot d j) ∧ a = -endpoint blue (headSlot d j)) := by
  cases hd : d.reversed j <;>
    simp [PhaseRows.both,bond,endpoint,tailSlot,headSlot,hd] at hit ⊢ <;> grind

/-- The order on any trimmed input roster can be read from its installed
contacts. Only the initial cut list and visit encoding are prescribed. -/
theorem roster_step
    {roster : Roster (active xs ys past) (picked xs ys keep) h}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (start : roster.initial =
      (IdealRows.changes xs ys past (disp past) h).map (atCut (active xs ys past)))
    (out : roster.out = PhaseRows.out (active xs ys past))
    (trim : Trim roster) {u : Word} (live : u ∈ trim.live) {a b : Int} (ab : (a,b) ∈ directed u) :
    ∃ x j y, Dependencies.Edge (Dependencies.input xs ys past (disp past)) keep x j y ∧
      ((a = senderName dir x ∧ b = senderName dir y) ∨
       (a = -senderName dir y ∧ b = -senderName dir x)) := by
  obtain ⟨step,ma,mb⟩ := adjacent_internal (out := roster.out) ab
  have saved : (roster.out a,-roster.out (-b)) ∈ Tally.both trim.saved := by
    rw [Trim.saved,(made_all _ _).1]
    exact List.mem_flatMap.mpr ⟨u,live,step⟩
  obtain ⟨e,me,hit⟩ := List.mem_flatMap.mp (trim.stock.subset (List.mem_append_left _ saved))
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp me
  rw [out] at hit
  obtain ⟨x,y,edge⟩ := selected vx vy labels ok sub mj
  have left := face.out x j y edge
  have right := face.incoming x j y edge
  have nd := active_ports vx vy ok
  have valid := trim.single_use nd
  have once := input_indices vx vy ok roster start out
  have name (z : Int) (mz : z ∈ u) : z ≠ 0 ∧ visitIndex z ∈ ids (active xs ys past) := by
    have mem : z ∈ trim.live.flatten := List.mem_flatten.mpr ⟨_,live,mz⟩
    exact ⟨fun h => valid.2 (List.mem_append_left _ (h ▸ mem)),
      once.subset (List.mem_append_right _ (trim.indices.subset
        (List.mem_append_left _ (List.mem_map_of_mem mem))))⟩
  have va := name a ma
  have vb := name b mb
  have nv : -b ≠ 0 := by omega
  have iv : visitIndex (-b) ∈ ids (active xs ys past) := by simpa [visitIndex] using vb.2
  have rev : PhaseRows.name (y,!(dir y)) = -senderName dir y :=
    PhaseRows.name_opp (y,dir y)
  refine ⟨x,j,y,edge,?_⟩
  rcases split_sides (disp past) hit with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨decode_side nd va.1 va.2 left l,Int.neg_inj.mp ((decode_side nd nv iv right r).trans rev)⟩
  · exact .inr ⟨(decode_side nd va.1 va.2 right r).trans rev,by rw [senderName,← decode_side nd nv iv left l,Int.neg_neg]⟩

variable {board : Dependencies.Board} {x : Nat} {u : Word}

private def Aligned (board : Dependencies.Board) (keep : List Nat)
    (dir : Nat → Bool) (u : Word) : Prop :=
  ∀ a b, (a,b) ∈ directed u →
    ∃ x j y, Dependencies.Edge board keep x j y ∧
      ((a = senderName dir x ∧ b = senderName dir y) ∨
       (a = -senderName dir y ∧ b = -senderName dir x))

private theorem Aligned.tail {a b : Int} (ok : Aligned board keep dir (a::b::u)) :
    Aligned board keep dir (b::u) :=
  fun i j m => ok i j (.tail _ m)

private theorem Aligned.reverse (ok : Aligned board keep dir u) :
    Aligned board keep dir (flip u) := by
  intro a b m
  have adj := Fragments.rev_mem m
  rw [flip_flip] at adj
  obtain ⟨x,j,y,e,h⟩ := ok _ _ adj
  refine ⟨x,j,y,e,?_⟩
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact .inr ⟨by rw [← r,Int.neg_neg],by rw [← l,Int.neg_neg]⟩
  · exact .inl ⟨Int.neg_inj.mp r,Int.neg_inj.mp l⟩

private theorem follows (ok : Aligned board keep dir (senderName dir x :: u)) :
    ∃ z qs, StringOf board keep x z qs ∧
      senderName dir x :: u = (Wiring.red qs z).map (senderName dir) := by
  induction u generalizing x with
  | nil => exact ⟨x,[],.point x,rfl⟩
  | cons a u ih =>
    obtain ⟨w,j,y,e,h⟩ := ok _ _ (.head _)
    rcases h with ⟨l,r⟩|⟨l,_⟩
    · have eq : x = w := by simpa using congrArg visitIndex l
      subst w
      subst a
      obtain ⟨z,qs,path,read⟩ := ih ok.tail
      exact ⟨z,_,.next e path,congrArg (List.cons _) read⟩
    · exact (sender_ne_neg dir x y l).elim

private theorem negative_head (ok : Aligned board keep dir (-senderName dir x :: u)) :
    ∃ z t, flip (-senderName dir x :: u) = senderName dir z :: t := by
  induction u generalizing x with
  | nil => exact ⟨x,[],by simp [flip]⟩
  | cons a u ih =>
    obtain ⟨w,j,y,e,h⟩ := ok _ _ (.head _)
    rcases h with ⟨l,_⟩|⟨_,r⟩
    · exact (sender_ne_neg dir w x l.symm).elim
    subst a
    obtain ⟨z,t,eq⟩ := ih ok.tail
    refine ⟨z,t ++ flip [-senderName dir x],?_⟩
    rw [show -senderName dir x :: -senderName dir w :: u =
      [-senderName dir x] ++ (-senderName dir w :: u) from rfl,flip_append,eq]
    rfl

private theorem aligned_path (ok : Aligned board keep dir u) (len : 2 ≤ u.length) :
    ∃ x z qs, StringOf board keep x z qs ∧
      (u = (Wiring.red qs z).map (senderName dir) ∨
       u = flip ((Wiring.red qs z).map (senderName dir))) := by
  match u with
  | [] | [_] => simp at len
  | a::b::u =>
    obtain ⟨x,j,y,e,h⟩ := ok _ _ (.head _)
    rcases h with ⟨l,_⟩|⟨l,_⟩
    · subst a
      obtain ⟨z,qs,path,eq⟩ := follows ok
      exact ⟨x,z,qs,path,.inl eq⟩
    · subst a
      obtain ⟨v,t,ht⟩ := negative_head ok
      have rev := ok.reverse
      rw [ht] at rev
      obtain ⟨z,qs,path,eq⟩ := follows rev
      exact ⟨v,z,qs,path,.inr (by rw [← eq,← ht,flip_flip])⟩

theorem roster_path
    {roster : Roster (active xs ys past) (picked xs ys keep) h}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (start : roster.initial =
      (IdealRows.changes xs ys past (disp past) h).map (atCut (active xs ys past)))
    (out : roster.out = PhaseRows.out (active xs ys past))
    (trim : Trim roster) (live : u ∈ trim.live) (len : 2 ≤ u.length) :
    ∃ x z qs, StringOf (Dependencies.input xs ys past (disp past)) keep x z qs ∧
      (u = (Wiring.red qs z).map (senderName dir) ∨
       u = flip ((Wiring.red qs z).map (senderName dir))) :=
  aligned_path (fun _ _ ab => roster_step vx vy labels ok sub face start out trim live ab) len

end Input
namespace Schedule.Sequence
open Input

theorem sender_step (s : Sequence xs ys past keep (disp past) h ws es i marks)
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (fired : List Nat) {u : Word} (live : u ∈ (s.x fired).live)
    {a b : Int} (ab : (a,b) ∈ directed u) :
    ∃ x j y, Dependencies.Edge (Dependencies.input xs ys past (disp past)) keep x j y ∧
      ((a = senderName dir x ∧ b = senderName dir y) ∨
       (a = -senderName dir y ∧ b = -senderName dir x)) :=
  roster_step vx vy labels ok sub face s.ea s.oa (s.x fired) live ab

theorem sender_path (s : Sequence xs ys past keep (disp past) h ws es i marks)
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (fired : List Nat) {u : Word} (live : u ∈ (s.x fired).live) (len : 2 ≤ u.length) :
    ∃ x z qs, StringOf (Dependencies.input xs ys past (disp past)) keep x z qs ∧
      (u = (Wiring.red qs z).map (senderName dir) ∨
       u = flip ((Wiring.red qs z).map (senderName dir))) :=
  roster_path vx vy labels ok sub face s.ea s.oa (s.x fired) live len

end Schedule.Sequence
end BurntLimit.Rate
