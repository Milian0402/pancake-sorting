import Timing
import Physical

/-!
Physical clock neighborhoods. A step is either to an adjacent red
position or across a blue arrow. Reading all the parity coins within
h steps suffices to decide the outgoing dependency at one row: first
locate the facing sender, then follow its row to the terminal.
-/

namespace BurntLimit.Wiring

open Assembly Phases Dependencies Incidences Clocks
open Timing (Guide parity)
open scoped Classical

variable {α β : Type} {n h i j k x y : Nat} {b : Board} {p : Pool n h}

private theorem length_flat (xs : List α) (f : α → List β) (d : Nat)
    (bound : ∀ i ∈ xs, (f i).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ m => bound _ (.tail _ m))) (bound _ (.head _))

/-- Slot names present at a physical red position. -/
def siteAt (b : Board) (x : Nat) : Site := b.vs[x]?.getD []

theorem at_iff {s : Slot} : At b x s ↔ s ∈ siteAt b x := by
  unfold At siteAt
  cases b.vs[x]? <;> simp

private theorem slot_inj {vs : List Site} {s : Slot} (unique : vs.flatten.Nodup)
    (a : s ∈ vs[x]?.getD []) (c : s ∈ vs[y]?.getD []) : x = y := by
  induction vs generalizing x y with
  | nil => simp at a
  | cons r rs ih =>
    rw [List.flatten_cons,List.nodup_append] at unique
    have away (j : Nat) (m : s ∈ rs[j]?.getD []) (h : s ∈ r) : False := by
      cases eq : rs[j]? with
      | none => simp [eq] at m
      | some p =>
        rw [eq] at m
        exact unique.2.2 s h s (List.mem_flatten.mpr ⟨p,List.mem_of_getElem? eq,m⟩) rfl
    cases x <;> cases y
    · rfl
    · exact False.elim (away _ c a)
    · exact False.elim (away _ a c)
    · exact congrArg Nat.succ (ih unique.2.1 a c)

/-- An unrepresented slot has no position. This avoids creating
spurious edges incident to a common default vertex. -/
noncomputable def place (b : Board) (s : Slot) : Option Nat :=
  if hit : ∃ x, At b x s then some hit.choose else none

private theorem placed {s : Slot} (nd : b.vs.flatten.Nodup) :
    place b s = some x ↔ At b x s := by
  unfold place
  split
  · rename_i hit
    constructor
    · intro e
      exact Option.some.inj e ▸ hit.choose_spec
    · intro a
      exact congrArg some (slot_inj nd (at_iff.mp hit.choose_spec) (at_iff.mp a))
  · rename_i no
    exact iff_of_false (by simp) (fun a => no ⟨x,a⟩)

def across (s : Slot) : Slot := (s.1,!s.2)

noncomputable def around (b : Board) (x : Nat) :=
  (x-1) :: (x+1) :: (siteAt b x).filterMap (fun s => place b (across s))

theorem site_small (pair : ∀ a ∈ b.vs, a.length ≤ 2) (x : Nat) :
    (siteAt b x).length ≤ 2 := by
  unfold siteAt
  cases eq : b.vs[x]? with
  | none => decide
  | some p => exact pair p (List.mem_of_getElem? eq)

theorem degree (pair : ∀ a ∈ b.vs, a.length ≤ 2) (x : Nat) : (around b x).length ≤ 4 :=
  Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.le_trans (List.length_filterMap_le _ _) (site_small pair x)))

theorem symmetric (nd : b.vs.flatten.Nodup) (adj : y ∈ around b x) : x ∈ around b y := by
  simp only [around,List.mem_cons] at adj ⊢
  rcases adj with rfl | rfl | m
  · omega
  · omega
  · obtain ⟨s,a,e⟩ := List.mem_filterMap.mp m
    exact .inr (.inr (List.mem_filterMap.mpr ⟨across s,at_iff.mp ((placed nd).mp e),
      (placed nd).mpr (by simpa [across] using at_iff.mpr a)⟩))

noncomputable def ball (b : Board) : Nat → Nat → List Nat
  | 0, x => [x]
  | r+1, x => (x :: around b x).flatMap (ball b r)

theorem radius (pair : ∀ a ∈ b.vs, a.length ≤ 2) (k x : Nat) :
    (ball b k x).length ≤ 5^k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [ball,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (length_flat _ _ _ (fun j _ => ih j))
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (degree pair x)))

theorem center (b : Board) (k x : Nat) : x ∈ ball b k x := by
  induction k with
  | zero => exact .head _
  | succ k ih => rw [ball]; exact List.mem_flatMap.mpr ⟨x,.head _,ih⟩

private theorem step {z : Nat} (adj : y ∈ around b x) (m : z ∈ ball b k y) :
    z ∈ ball b (k+1) x := by
  rw [ball]
  exact List.mem_flatMap.mpr ⟨_,.tail _ adj,m⟩

theorem travel {z : Nat} (a : y ∈ ball b i x) (c : z ∈ ball b j y) :
    z ∈ ball b (i+j) x := by
  induction i generalizing x with
  | zero =>
    rw [ball,List.mem_singleton] at a
    subst x
    simpa using c
  | succ i ih =>
    rw [ball] at a
    obtain ⟨w,m,u⟩ := List.mem_flatMap.mp a
    rw [Nat.succ_add,ball]
    exact List.mem_flatMap.mpr ⟨_,m,ih u⟩

theorem reverse_ball (nd : b.vs.flatten.Nodup) (a : y ∈ ball b k x) :
    x ∈ ball b k y := by
  induction k generalizing x with
  | zero => simpa [ball,eq_comm] using a
  | succ k ih =>
    rw [ball] at a
    obtain ⟨w,m,u⟩ := List.mem_flatMap.mp a
    have back : x ∈ ball b 1 w := by
      rcases List.mem_cons.mp m with rfl | e
      · exact center _ _ _
      · exact step (symmetric nd e) (center _ _ _)
    exact travel (ih u) back

private theorem adjacent {ks : List Nat} (nd : b.vs.flatten.Nodup)
    (e : Edge b ks x i y) : y ∈ around b x :=
  .tail _ (.tail _ (List.mem_filterMap.mpr
    ⟨_,at_iff.mp e.2.1,(placed nd).mpr (by simpa [across,tailSlot,headSlot] using e.2.2)⟩))

private theorem directed {ks : List Nat} (nd : b.vs.flatten.Nodup)
    (r : Route b ks x y k) (le : k ≤ h) : y ∈ ball b h x := by
  induction r generalizing h with
  | done => exact center _ _ _
  | step edge _ ih =>
    cases h with
    | zero => contradiction
    | succ h => exact step (adjacent nd edge) (ih (by omega))

/-! ### Transporting a preliminary dependency -/

variable {a c : List Nat} {ps : List Piece} {right : Nat → Bool}

/-- Agreement of the selected arrow tails on a set of positions. -/
def Agree (b : Board) (a c xs : List Nat) :=
  ∀ x ∈ xs, ∀ i, At b x (tailSlot b.d i) → (i ∈ a ↔ i ∈ c)

theorem Agree.symm {xs : List Nat} (ok : Agree b a c xs) : Agree b c a xs :=
  fun _ m _ f => (ok _ m _ f).symm

theorem Agree.near (ok : Agree b a c (ball b (k+1) x)) (adj : y ∈ around b x) :
    Agree b a c (ball b k y) := fun _ m => ok _ (step adj m)

/-- Transferring a path only inspects the tails on the path and one
last test at the terminal. -/
private theorem carry (nd : b.vs.flatten.Nodup) {r : Nat}
    (path : Route b a x y k) (t : Terminal b a y)
    (room : k ≤ r) (same : Agree b a c (ball b r x)) :
    Route b c x y k ∧ Terminal b c y := by
  induction path generalizing r with
  | @done x =>
    refine ⟨.done,?_⟩
    rintro ⟨z,i,m,p,q⟩
    exact t ⟨z,i,(same x (center _ _ _) i p).mpr m,p,q⟩
  | @step x i y z k e _ ih =>
    cases r with
    | zero => contradiction
    | succ r =>
      obtain ⟨path',t'⟩ := ih t (Nat.le_of_succ_le_succ room) (same.near (adjacent nd e))
      exact ⟨.step (i := i) ⟨(same _ (center _ _ _) i e.2.1).mp e.1,e.2⟩ path',t'⟩

private theorem stops_of_same (hp : 0 < h) (s : Sound b a h)
    (same : Agree b a c (ball b (h-1) x)) (m : Stops b a x y) :
    Stops b c x y := by
  obtain ⟨t,k,path⟩ := m
  have bound := path.short hp s
  have ⟨path',t'⟩ := carry s.nd path t (by omega) same
  exact ⟨t',k,path'⟩

theorem last_same (hp : 0 < h) (s : Sound b a h) (u : Sound b c h)
    (same : Agree b a c (ball b (h-1) x)) : last b a x = last b c x := by
  have eq : Stops b a x = Stops b c x := by
    funext y
    exact propext ⟨stops_of_same hp s same,stops_of_same hp u same.symm⟩
  unfold last
  rw [eq]

private theorem face_near (b : Board) (f : Faces ps right x y) :
    x ∈ around b y ∧ y ∈ around b x := by
  rcases f with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> simp [around]

private theorem gives_of_same (hp : 0 < h) (s : Sound b a h) (u : Sound b c h)
    (same : Agree b a c (ball b h y)) (arc : Trimming.Arc)
    (m : Gives b ps right a y arc) : Gives b ps right c y arc := by
  obtain ⟨x,block,eq⟩ := m
  have adj := (face_near b block.face).1
  have same' : Agree b a c (ball b (h-1) x) := by
    have e : h = (h-1)+1 := by omega
    rw [e] at same
    exact same.near adj
  exact ⟨x,⟨block.inside,block.face,block.late,
    (same' _ (center _ _ _) _ block.loc).mp block.picked,block.loc⟩,
    eq.trans (last_same hp s u same')⟩

/-- The same arc predicate gives the same deterministic choice, even
before imposing the coherence condition used to prove functionality. -/
theorem graph_same (hp : 0 < h) (s : Sound b a h) (u : Sound b c h)
    (same : Agree b a c (ball b h y)) :
    graph b ps right a y = graph b ps right c y := by
  have eq : Gives b ps right a y = Gives b ps right c y := by
    funext arc
    exact propext ⟨gives_of_same hp s u same arc,gives_of_same hp u s same.symm arc⟩
  unfold graph
  rw [eq]

noncomputable def sources (b : Board) (q : Nat) :=
  (place b (tailSlot b.d q)).toList.flatMap (fun x => [x-1,x+1])

theorem graph_cover (hp : 0 < h) (s : Sound b a h) (arc : Trimming.Arc)
    (m : graph b ps right a y = some arc) :
    y ∈ sources b arc.sender ∧ arc.dst ∈ ball b h y := by
  obtain ⟨x,block,eq⟩ := Dependencies.edge m
  constructor
  · rw [sources,(placed s.nd).mpr block.loc]
    rcases block.face with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> simp
  · rw [eq]
    obtain ⟨_,k,r⟩ := stops hp s x
    have bound := r.short hp s
    cases h with
    | zero => contradiction
    | succ h => exact step (face_near b block.face).1 (directed s.nd r (by omega))

/-! ### Parity support -/

private theorem initial (p : Pool n h) (q : Nat) (v w : State)
    (same : ∀ i ∈ parity q p.pieces p.N, v i = w i) :
    q ∈ (sample p v).1 ↔ q ∈ (sample p w).1 := by
  suffices ∀ ps k, (∀ i ∈ parity q ps k, v i = w i) →
      (q ∈ decodePicks p.blocked ps k v ↔ q ∈ decodePicks p.blocked ps k w)
    from this _ _ same
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons a ps ih =>
    intro k s
    rw [decodePicks,decodePicks,List.mem_append,List.mem_append]
    by_cases hit : q ∈ a
    · rw [parity,if_pos hit] at s
      rw [s _ (.head _),ih (k+1) (fun i m => s _ (.tail _ m))]
    · rw [parity,if_neg hit] at s
      have off (b : Bool) : q ∉ alternate p.blocked b a :=
        fun m => hit (((alternate_sublist _ _ _).trans List.filter_sublist).mem m)
      simp [off,ih (k+1) s]

noncomputable def reads (b : Board) (p : Pool n h) (y : Nat) :=
  (ball b h y).flatMap (fun x => (siteAt b x).flatMap
    (fun s => parity s.1 p.pieces p.N))

theorem read_agree (p : Pool n h) (v w : State)
    (same : ∀ i ∈ reads b p y, v i = w i) :
    Agree b (sample p v).1 (sample p w).1 (ball b h y) := by
  intro x mx q hit
  apply initial
  intro i mi
  exact same i (List.mem_flatMap.mpr ⟨x,mx,
    List.mem_flatMap.mpr ⟨_,at_iff.mp hit,mi⟩⟩)

private theorem choices (p : Pool n h) (v : State) :
    (sample p v).1 ∈ picks p.blocked p.pieces := by
  suffices ∀ ps k, decodePicks p.blocked ps k v ∈ picks p.blocked ps from this _ _
  intro ps
  induction ps with
  | nil => intro; exact .head _
  | cons a ps ih =>
    intro k
    rw [decodePicks,picks]
    cases v k == 0 with
    | true => exact List.mem_append_left _ (List.mem_map_of_mem (ih _))
    | false => exact List.mem_append_right _ (List.mem_map_of_mem (ih _))

/-- The preliminary graph and the physical row bounds, uniformly
over the parity outcomes, are all that the guide uses. -/
structure Realized (p : Pool n h) (b : Board) (ps : List Piece)
    (right : Nat → Bool) : Prop where
  pos : 0 < h
  dep : p.graph = graph b ps right
  sound : ∀ v, Sound b (sample p v).1 h
  distinct : p.pieces.flatten.Nodup
  lengths : ∀ q ∈ p.pieces, q.length ≤ 2*h

private theorem pieces_length (d : Display) (bad : Nat → Bool) (hp : 0 < h)
    (ok : ∀ a ∈ ps, legal d bad h a)
    (small : ∀ site ∈ ps.flatten, site.length ≤ 2) :
    ∀ q ∈ pieces d ps, q.length ≤ 2*h := by
  intro q mq
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mq
  have len : a.length ≤ h := by
    rcases ok a ma with ⟨lt,_⟩ | ⟨_,rfl,_⟩
    · exact Nat.le_of_lt lt
    · exact hp
  have sub (site) (m : site ∈ a) := small site (List.mem_flatten.mpr ⟨_,ma,m⟩)
  have size := length_flat a id 2 sub
  simp only [List.flatMap_id] at size
  refine Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_trans size ?_)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ len

variable {xs ys : List Int} {disp : List Phase → Display} {past : List Phase}
    {bad : Nat → Bool} {pool : Pool xs.length h}

theorem realized (vx : Valid xs) (vy : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ord : Positioned (disp past)) (hp : 0 < h)
    (q : Physical.Prepared xs ys disp h past bad ps pool) :
    Realized pool (Dependencies.input xs ys past (disp past)) ps
      (direction xs ys past (disp past)) := by
  have sound (v : State) :
      Sound (Dependencies.input xs ys past (disp past)) (sample pool v).1 h := by
    have pick := choices pool v
    have mem : (sample pool v).1 ∈ picks bad (pieces (disp past) ps) := by
      rwa [← q.order,← q.blocked]
    exact sound_input vx vy labels
      (admissible vx vy ne labels q.trace q.phases q.stable q.partition
        q.pieces_ok q.few mem (.refl _)) ord
  refine ⟨hp,q.graph,sound,q.distinct,?_⟩
  rw [q.order]
  apply pieces_length _ _ hp q.pieces_ok
  rw [q.partition]
  exact (sound (fun _ => 0)).pair

namespace Realized

variable (r : Realized p b ps right)

noncomputable def guide (r : Realized p b ps right) : Guide p where
  source := sources b
  next := ball b h
  read := reads b p
  covers := by
    intro v i a e
    rw [Timing.prelim,r.dep] at e
    exact graph_cover r.pos (r.sound v) a e
  depends := by
    intro v w i same
    rw [Timing.prelim,Timing.prelim,r.dep]
    exact graph_same r.pos (r.sound v) (r.sound w) (read_agree p v w same)

end Realized

/-! ### Forward and reverse bounds for the parity and marking coins -/

private theorem parity_size (q : Nat) (vs : List (List Nat)) (j : Nat)
    (nd : vs.flatten.Nodup) : (parity q vs j).length ≤ 1 := by
  have off (xs : List (List Nat)) (i : Nat) (no : q ∉ xs.flatten) :
      parity q xs i = [] := by
    induction xs generalizing i with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatten_cons,List.mem_append,not_or] at no
      rw [parity,if_neg no.1,ih _ no.2]
  induction vs generalizing j with
  | nil => exact Nat.zero_le _
  | cons a vs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rw [parity]
    split
    · rename_i m
      rw [off vs _ (fun h => nd.2.2 _ m _ h rfl)]
      exact Nat.le_refl _
    · exact ih _ nd.2.1

def readBound (h : Nat) := 5^h * 2

def watchBound (h : Nat) : Nat → Nat
  | 0 => readBound h + 1
  | k+1 => readBound h + 5^h * watchBound h k + 1

def scopeBound (h : Nat) := 1 + 2 * watchBound h (h*h)

namespace Realized

variable (r : Realized p b ps right)

include r

theorem pair : ∀ a ∈ b.vs, a.length ≤ 2 := (r.sound (fun _ => 0)).pair

theorem unique : b.vs.flatten.Nodup := (r.sound (fun _ => 0)).nd

theorem read_size (i : Nat) : (r.guide.read i).length ≤ readBound h := by
  refine Nat.le_trans (length_flat _ _ 2 ?_) (Nat.mul_le_mul_right _ (radius r.pair h i))
  intro x _
  refine Nat.le_trans (length_flat _ _ 1 ?_) ?_
  · intro _ _
    exact parity_size _ _ _ r.distinct
  · rw [Nat.mul_one]
    exact site_small r.pair _

theorem watch_size (k i : Nat) : (r.guide.watch k i).length ≤ watchBound h k := by
  induction k generalizing i with
  | zero =>
    rw [Guide.watch,List.length_cons,watchBound]
    exact Nat.succ_le_succ (r.read_size _)
  | succ k ih =>
    rw [Guide.watch,List.length_cons,List.length_append,watchBound]
    refine Nat.succ_le_succ (Nat.add_le_add (r.read_size _) ?_)
    exact Nat.le_trans (length_flat _ _ _ (fun _ _ => ih _))
      (Nat.mul_le_mul_right _ (radius r.pair h i))

theorem scope_size (q : Nat) : (r.guide.scope q).length ≤ scopeBound h := by
  have small : (r.guide.source q).length ≤ 2 := by
    change (sources b q).length ≤ 2
    unfold sources
    cases place b (tailSlot b.d q) <;> simp
  rw [Guide.scope,List.length_append]
  exact Nat.add_le_add (parity_size _ _ _ r.distinct)
    (Nat.le_trans (length_flat _ _ _ (fun _ _ => r.watch_size _ _))
      (Nat.mul_le_mul_right _ small))

end Realized

/-- A single parity coin affects only the arrows on its piece. -/
def pieceOf (p : Pool n h) (i : Nat) := p.pieces[i-p.N]?.getD []

private theorem on_piece (m : i ∈ parity j p.pieces p.N) : j ∈ pieceOf p i := by
  have aux (vs : List (List Nat)) (k : Nat) (m : i ∈ parity j vs k) :
      k ≤ i ∧ j ∈ vs[i-k]?.getD [] := by
    induction vs generalizing k with
    | nil => contradiction
    | cons a vs ih =>
      by_cases eq : i = k
      · subst i
        have hit : j ∈ a := by
          by_cases y : j ∈ a
          · exact y
          rw [parity,if_neg y] at m
          have := (ih _ m).1
          omega
        simpa
      · rw [parity] at m
        have rest : i ∈ parity j vs (k+1) := by
          split at m
          · exact (List.mem_cons.mp m).resolve_left eq
          · exact m
        obtain ⟨le,kth⟩ := ih _ rest
        rw [show i-k = i-(k+1)+1 by omega,List.getElem?_cons_succ]
        exact ⟨by omega,kth⟩
  exact (aux _ _ m).2

noncomputable def positions (b : Board) (q : Nat) :=
  (place b (q,false)).toList ++ (place b (q,true)).toList

private theorem positions_size (b : Board) (q : Nat) : (positions b q).length ≤ 2 := by
  rw [positions,List.length_append]
  cases place b (q,false) <;> cases place b (q,true) <;> simp

private theorem at_position {s : Slot} (nd : b.vs.flatten.Nodup) (m : At b x s) :
    x ∈ positions b s.1 := by
  obtain ⟨q,d⟩ := s
  cases d
  · exact List.mem_append_left _ (Option.mem_toList.mpr ((placed nd).mpr m))
  · exact List.mem_append_right _ (Option.mem_toList.mpr ((placed nd).mpr m))

noncomputable def readBack (b : Board) (p : Pool n h) (i : Nat) :=
  ((pieceOf p i).flatMap (positions b)).flatMap (ball b h)

noncomputable def watchBack (b : Board) (p : Pool n h) (i : Nat) : Nat → List Nat
  | 0 => i :: readBack b p i
  | k+1 => i :: (readBack b p i ++ (watchBack b p i k).flatMap (ball b h))

noncomputable def nearbyNames (b : Board) (xs : List Nat) :=
  xs.flatMap (fun x => (siteAt b x).map Prod.fst)

noncomputable def scopeBack (b : Board) (p : Pool n h) (i : Nat) :=
  pieceOf p i ++ (watchBack b p i (h*h)).flatMap
    (fun y => nearbyNames b [y-1,y+1])

def readBackBound (h : Nat) := 2*h*2*5^h

def watchBackBound (h : Nat) : Nat → Nat
  | 0 => readBackBound h + 1
  | k+1 => readBackBound h + watchBackBound h k * 5^h + 1

def scopeBackBound (h : Nat) := 2*h + watchBackBound h (h*h)*4

namespace Realized

variable (r : Realized p b ps right)

include r

private theorem piece_size (i : Nat) : (pieceOf p i).length ≤ 2*h := by
  unfold pieceOf
  cases e : p.pieces[i-p.N]? with
  | none => exact Nat.zero_le _
  | some a => exact r.lengths _ (List.mem_of_getElem? e)

theorem read_back (m : i ∈ r.guide.read j) : j ∈ readBack b p i := by
  obtain ⟨x,mx,u⟩ := List.mem_flatMap.mp m
  obtain ⟨s,a,e⟩ := List.mem_flatMap.mp u
  exact List.mem_flatMap.mpr ⟨x,List.mem_flatMap.mpr
    ⟨s.1,on_piece e,at_position r.unique (at_iff.mpr a)⟩,reverse_ball r.unique mx⟩

theorem watch_back (m : i ∈ r.guide.watch k j) : j ∈ watchBack b p i k := by
  induction k generalizing j with
  | zero =>
    rw [Guide.watch] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact .head _
    · exact .tail _ (r.read_back m)
  | succ k ih =>
    rw [Guide.watch,List.mem_cons,List.mem_append] at m
    rcases m with rfl | m | m
    · exact .head _
    · exact .tail _ (List.mem_append_left _ (r.read_back m))
    · obtain ⟨x,mx,e⟩ := List.mem_flatMap.mp m
      exact .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨x,ih e,reverse_ball r.unique mx⟩))

theorem scope_back (m : i ∈ r.guide.scope j) : j ∈ scopeBack b p i := by
  rcases List.mem_append.mp m with a | b'
  · exact List.mem_append_left _ (on_piece a)
  obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp b'
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,r.watch_back m,?_⟩)
  obtain ⟨x,atX,near⟩ := List.mem_flatMap.mp hy
  have loc : At b x (tailSlot b.d j) := (placed r.unique).mp (Option.mem_toList.mp atX)
  have f : x ∈ [y-1,y+1] := by simp at near ⊢; omega
  exact List.mem_flatMap.mpr ⟨x,f,List.mem_map.mpr ⟨_,at_iff.mp loc,rfl⟩⟩

theorem readBack_size (i : Nat) : (readBack b p i).length ≤ readBackBound h := by
  have le := length_flat (pieceOf p i) (positions b) 2 (fun _ _ => positions_size _ _)
  exact Nat.le_trans (length_flat _ _ _ (fun _ _ => radius r.pair h _))
    (Nat.mul_le_mul_right _ (Nat.le_trans le (Nat.mul_le_mul_right _ (r.piece_size _))))

theorem watchBack_size (i k : Nat) : (watchBack b p i k).length ≤ watchBackBound h k := by
  induction k with
  | zero => exact Nat.succ_le_succ (r.readBack_size _)
  | succ k ih =>
    rw [watchBack,List.length_cons,List.length_append,watchBackBound]
    exact Nat.succ_le_succ (Nat.add_le_add (r.readBack_size _)
      (Nat.le_trans (length_flat _ _ _ (fun _ _ => radius r.pair h _))
        (Nat.mul_le_mul_right _ ih)))

theorem names_size (xs : List Nat) : (nearbyNames b xs).length ≤ xs.length*2 := by
  apply length_flat
  intro x _
  rw [List.length_map]
  exact site_small r.pair _

theorem scopeBack_size (i : Nat) : (scopeBack b p i).length ≤ scopeBackBound h := by
  rw [scopeBack,List.length_append]
  exact Nat.add_le_add (r.piece_size _)
    (Nat.le_trans (length_flat _ _ 4 (fun y _ => r.names_size [y-1,y+1]))
      (Nat.mul_le_mul_right _ (r.watchBack_size _ _)))

end Realized

/-! ### Local coordinates for physical intervals -/

open Timing (Segment Link)

def front (qs : List Link) (x : Nat) := (qs.head?.map Link.src).getD x

/-- All blue arrows of an interval, including those not selected, in
their physical order. The red source and destination of each one refer
to the same signed board. -/
inductive Trail (b : Board) (finish : Nat) : List Link → Prop
  | endPoint : Trail b finish []
  | cons {q : Link} {qs : List Link}
      (src : At b q.src (tailSlot b.d q.blue))
      (dst : At b (front qs finish) (headSlot b.d q.blue))
      (rest : Trail b finish qs) : Trail b finish (q::qs)

private theorem grow {u v : Nat} (m : x ∈ ball b u y) (le : u ≤ v) :
    x ∈ ball b v y := by
  induction le with
  | refl => exact m
  | step _ ih => rw [ball]; exact List.mem_flatMap.mpr ⟨_,.head _,ih⟩

private theorem from_edge (nd : b.vs.flatten.Nodup)
    (u : At b x (tailSlot b.d i)) (v : At b y (headSlot b.d i)) :
    x ∈ ball b 1 y :=
  step (symmetric nd (adjacent (ks := [i]) nd ⟨.head _,u,v⟩)) (center _ _ _)

theorem Trail.located {qs : List Link} (t : Trail b x qs)
    (nd : b.vs.flatten.Nodup) :
    front qs x ∈ ball b qs.length x ∧
    ∀ q ∈ qs, q.src ∈ ball b qs.length x ∧ At b q.src (tailSlot b.d q.blue) := by
  induction t with
  | endPoint => exact ⟨.head _,by simp⟩
  | @cons q qs u v _ ih =>
    have head : q.src ∈ ball b (q :: qs).length x :=
      travel ih.1 (from_edge nd u v)
    refine ⟨head,?_⟩
    intro z mz
    rcases List.mem_cons.mp mz with rfl | m
    · exact ⟨head,u⟩
    · have ⟨a,c⟩ := ih.2 z m
      exact ⟨grow a (by simp),c⟩

/-- The order table is evaluated on actual selected arrows in this
neighborhood. All coordinate lists and the segment tag are regenerated. -/
noncomputable def localize (b : Board) (R : Nat) (s : Segment) : Segment :=
  { s with tag := s.last, region := ball b R s.last,
           nearby := nearbyNames b (ball b R s.last) }

def width (h R : Nat) :=
  1 + ((h + 5^R*2) * scopeBound h + 1) + ((h + 5^R) + (h+2))

def load (h R : Nat) :=
  2 + 5^R + (scopeBackBound h + 1)*(2*5^R) + 2

def decode (p : Pool n h) (i : Nat) := (i - Timing.tickBase p)/3

noncomputable def affected (b : Board) (p : Pool n h) (R i : Nat) :=
  [i-(Timing.offset p+n),i-Timing.offset p] ++ ball b R (decode p i) ++
  (decode p i :: scopeBack b p i).flatMap (fun q => (positions b q).flatMap (ball b R))

def usesBoundary (s : Segment) (i : Nat) := i = s.left ∨ i = s.right

structure PhysicalInterval (b : Board) (h K : Nat) (s : Segment) : Prop where
  walk : Trail b s.last s.links
  len : s.vertices.length ≤ h
  order : s.Bounded K
  names : ∀ q ∈ s.links, q.target = q.blue

variable {s : Segment} {R K : Nat}

namespace Realized

variable (r : Realized p b ps right)

include r

theorem reach_size (s : Segment) (R : Nat) (len : s.vertices.length ≤ h) :
    ((localize b R s).reach p r.guide).length ≤ width h R := by
  let t := localize b R s
  rw [Segment.vertices,List.length_append,List.length_map,List.length_singleton] at len
  have ls : t.links.length + 1 ≤ h := len
  have rg : t.region.length ≤ 5^R := radius r.pair R _
  have near : t.nearby.length ≤ 5^R*2 :=
    Nat.le_trans (r.names_size _) (Nat.mul_le_mul_right _ rg)
  have size : t.queries.length ≤ h + 5^R*2 := by
    rw [Segment.queries,List.length_append,List.length_map]
    omega
  have short : (t.scope p r.guide).length ≤ (h+5^R*2)*scopeBound h+1 := by
    rw [Segment.scope,List.length_cons]
    refine Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ?_)
    exact Nat.le_trans (length_flat _ _ _ (fun _ _ => r.scope_size _))
      (Nat.mul_le_mul_right _ size)
  have starts : (t.starts p).length ≤ (h+5^R)+(h+2) := by
    simp only [Segment.starts,List.length_append,List.length_map,Segment.inputs,
      Segment.outputs,List.length_cons]
    omega
  change (t.reach p r.guide).length ≤ _
  rw [Segment.reach,List.length_cons,List.length_append,width]
  omega

theorem affected_size (R i : Nat) : (affected b p R i).length + 2 ≤ load h R := by
  unfold affected load
  rw [List.length_append,List.length_append]
  apply Nat.add_le_add_right
  refine Nat.add_le_add (Nat.add_le_add_left (radius r.pair R _) _) ?_
  refine Nat.le_trans (length_flat _ _ _ ?_) (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (r.scopeBack_size i)))
  intro q _
  exact Nat.le_trans (length_flat _ _ _ (fun _ _ => radius r.pair R _))
    (Nat.mul_le_mul_right _ (positions_size _ _))

theorem touched (fit : PhysicalInterval b h K s) (hr : h ≤ R)
    {q : Link} (m : q ∈ s.links) :
    q.src ∈ ball b R s.last ∧ At b q.src (tailSlot b.d q.blue) := by
  have len := fit.len
  rw [Segment.vertices,List.length_append,List.length_map,List.length_singleton] at len
  obtain ⟨a,u⟩ := (fit.walk.located r.unique).2 _ m
  exact ⟨grow a (by omega),u⟩

theorem hit_position (fit : PhysicalInterval b h K s) (hr : h ≤ R)
    (m : j ∈ (localize b R s).queries) :
    s.last ∈ (positions b j).flatMap (ball b R) := by
  rcases List.mem_append.mp m with a | c
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp a
    have ⟨near,loc⟩ := r.touched fit hr mq
    exact List.mem_flatMap.mpr ⟨q.src,at_position r.unique loc,reverse_ball r.unique near⟩
  · obtain ⟨x,near,q⟩ := List.mem_flatMap.mp c
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp q
    exact List.mem_flatMap.mpr ⟨x,at_position r.unique (at_iff.mpr mz),
      reverse_ball r.unique near⟩

/-- Inverting all coordinates read by one interval. The only possible
nonlocal influence is a clock assigned to a boundary target row. -/
theorem inverse (fit : PhysicalInterval b h K s) (hr : h ≤ R)
    (m : i ∈ (localize b R s).reach p r.guide) :
    s.last ∈ affected b p R i ∨ usesBoundary s (decode p i) := by
  have tag (a : i = (localize b R s).lastCoin p ∨ i = (localize b R s).earlyCoin p) :
      s.last ∈ affected b p R i := by
    apply List.mem_append_left
    apply List.mem_append_left
    simp only [Segment.lastCoin,Segment.earlyCoin,localize] at a
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  rcases List.mem_cons.mp m with a | a
  · exact .inl (tag (.inl a))
  rcases List.mem_append.mp a with c | c
  · rcases List.mem_cons.mp c with z | z
    · exact .inl (tag (.inr z))
    obtain ⟨q,mq,read⟩ := List.mem_flatMap.mp (List.mem_filter.mp z).1
    exact .inl (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨q,.tail _ (r.scope_back read),r.hit_position fit hr mq⟩))
  rcases List.mem_append.mp c with a | a
  · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp a
    left
    apply List.mem_append_left
    apply List.mem_append_right
    rw [show decode p (Timing.input p x) = x by unfold decode Timing.input; omega]
    apply reverse_ball r.unique
    rcases List.mem_cons.mp mx with eq | u
    · rw [eq]; exact center _ _ _
    rcases List.mem_append.mp u with v | w
    · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp v
      exact (r.touched fit hr mq).1
    · exact w
  · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp a
    have eq : decode p (Timing.target p x) = x := by unfold decode Timing.target; omega
    rw [eq]
    rcases List.mem_cons.mp mx with a | a
    · exact .inr (.inl a)
    rcases List.mem_cons.mp a with a | a
    · exact .inr (.inr a)
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp a
    left
    apply List.mem_append_right
    rw [eq,fit.names q mq]
    exact List.mem_flatMap.mpr ⟨_,.head _,r.hit_position fit hr
      (List.mem_append_left _ (List.mem_map_of_mem mq))⟩

end Realized

private theorem selected_le (xs : List Segment) (ids : List Nat)
    (test exception : Segment → Bool) (nd : (xs.map Segment.last).Nodup)
    (cover : ∀ s ∈ xs, test s → s.last ∈ ids ∨ exception s) :
    xs.countP test ≤ ids.length + xs.countP exception := by
  induction xs generalizing ids with
  | nil => simp
  | cons s xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.countP_cons,List.countP_cons]
    have tail := ih ids nd.2 (fun z hz => cover z (.tail _ hz))
    by_cases hit : test s = true
    · rw [if_pos hit]
      rcases cover _ (.head _) hit with m | ex
      · have rest := ih (ids.erase s.last) nd.2 (by
          intro z hz h
          rcases cover z (.tail _ hz) h with loc | e
          · have ne : z.last ≠ s.last := fun eq => nd.1 (List.mem_map.mpr ⟨z,hz,eq⟩)
            exact .inl ((List.mem_erase_of_ne ne).mpr loc)
          · exact .inr e)
        rw [List.length_erase_of_mem m] at rest
        have := List.length_pos_of_mem m
        omega
      · rw [if_pos ex]
        omega
    · rw [if_neg hit]
      omega

private theorem terminal_sub (ss : List Segment) :
    (ss.map Segment.last).Sublist (ss.flatMap Segment.vertices) := by
  induction ss with
  | nil => exact .slnil
  | cons s ss ih =>
    rw [List.flatMap_cons]
    exact (List.sublist_append_right (s.links.map Link.src) [s.last]).append ih

/-- This hypothesis refers only to the physical vertex labels, target
pair incidences and orders. No clock supports are supplied. -/
structure Intervals (b : Board) (ss : List Segment) (n h K : Nat) : Prop where
  fit : ∀ s ∈ ss, PhysicalInterval b h K s
  distinct : ∃ xs, List.Perm xs (List.range n) ∧ (ss.flatMap Segment.vertices).Sublist xs
  endpoints : ∀ i, ss.countP (fun s => decide (usesBoundary s i)) ≤ 2

namespace Realized

variable (r : Realized p b ps right)

include r

/-- With one anchor per interval, every wheel occurs at most a
bounded number of times, independent of the stack and number of
intervals. The radius can be increased to cover component tests. -/
theorem layout {ss : List Segment} (data : Intervals b ss n h K) (hr : h ≤ R) :
    Timing.Layout p r.guide (ss.map (localize b R)) K (width h R) (load h R) := by
  obtain ⟨vs,perm,sub⟩ := data.distinct
  have tags := (terminal_sub ss).trans sub
  have nd := tags.nodup (perm.symm.nodup List.nodup_range)
  constructor
  · constructor
    · rw [List.map_map]
      exact nd
    · intro s ms
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ms
      change t.last < n
      exact List.mem_range.mp (perm.mem_iff.mp (tags.mem (List.mem_map_of_mem mt)))
  · intro s m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (data.fit _ mt).order
  · intro s m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (data.fit _ mt).len
  · rw [List.flatMap_map]
    exact ⟨vs,perm,sub⟩
  · intro s m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact r.reach_size t R (data.fit _ mt).len
  · intro i
    rw [List.countP_map]
    refine Nat.le_trans (selected_le ss (affected b p R i) _
      (fun s => decide (usesBoundary s (decode p i))) nd ?_)
      (Nat.le_trans (Nat.add_le_add_left (data.endpoints _) _) (r.affected_size R i))
    intro s m h
    exact (r.inverse (data.fit s m) hr (of_decide_eq_true h)).imp_right decide_eq_true

end Realized

/-! ### Extracting the fixed intervals before the draws -/

/-- Remove all permanent exclusions, including the periodic ones,
but make no parity or marking choices. -/
def available (p : Pool n h) :=
  p.pieces.flatten.filter (fun i => !(p.blocked i))

theorem selected_sub (p : Pool n h) (v : State) :
    (Timing.arrows p v).Sublist (available p) :=
  (Trimming.prune_sublist _ _ _ _ _ _).trans (picks_sublist (choices p v))

structure Static (b : Board) (p : Pool n h) : Prop where
  ok : Sound b (available p) h
  inside : b.vs.length ≤ n
  present : ∀ i ∈ available p, ∃ x y, Edge b (available p) x i y

theorem physical_static (vx : Valid xs) (vy : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ord : Positioned (disp past)) (hp : 0 < h)
    (q : Physical.Prepared xs ys disp h past bad ps pool) :
    Static (Dependencies.input xs ys past (disp past)) pool := by
  let d := disp past
  let u := realized vx vy ne labels ord hp q
  have off (i) (m : i ∈ available pool) : bad i = false := by
    simpa [q.blocked] using (List.mem_filter.mp m).2
  have onward (i j : Nat) (m : i ∈ available pool)
      (e : [headSlot d i,tailSlot d j] ∈ sites xs ys past ∨
           [tailSlot d j,headSlot d i] ∈ sites xs ys past) :
      Phases.Link d (remaining (requests xs ys) past) i j := by
    have good (r : Request) (hr : r ∈ remaining (requests xs ys) past)
        (hit : i ∈ cuts r) : eligible d r = false := by
      cases he : eligible d r with
      | false => rfl
      | true =>
        have fixed := q.stable.fixed i
          (List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,he⟩,hit⟩)
        rw [off i m] at fixed
        contradiction
    rcases e with e | e
    · obtain ⟨r,hr,l,a⟩ := live_request vx vy e
      exact ⟨r,hr,good r hr (by simp [cuts,l,headSlot]),.inl ⟨l,a⟩⟩
    · obtain ⟨r,hr,l,a⟩ := live_request vx vy e
      exact ⟨r,hr,good r hr (by simp [cuts,a,headSlot]),.inr ⟨a,l⟩⟩
  refine ⟨⟨u.unique,u.pair,?_,?_⟩,?_,?_⟩
  · intro site ms s hs kept
    rcases site_dichotomy vx vy ord q.stable ms with real | lost
    · exact real
    · exact False.elim (Bool.noConfusion ((off _ kept).symm.trans (lost.2 s hs)))
  · intro i j k path
    apply q.stable.rows bad (fun _ x => x) i k
    induction path with
    | one m => exact .single (off _ m)
    | step m e _ ih => exact .cons (off _ m) (onward _ _ m e) ih
  · have cnt := active_count vx vy q.trace
    rw [physical_size vx vy labels] at cnt
    have small := pool.contracted
    rw [q.count,Incidences.size] at small
    change (sites xs ys past).length ≤ xs.length
    rw [sites,List.length_map]
    omega
  · intro i mi
    have ord' : pool.pieces.flatten.Perm (retained xs ys past) := by
      rw [q.order,flatten_pieces,q.partition]
      exact physical_tails vx vy labels q.trace
    have t := ord'.mem_iff.mp (List.mem_filter.mp mi).1
    have get (s : Slot) (eq : s.1 = i) :
        ∃ x, At (Dependencies.input xs ys past d) x s := by
      have ms : s ∈ names (retained xs ys past) := mem_names.mpr (eq.symm ▸ t)
      have all := live_slots vx vy labels q.trace
      rw [← sites_order] at all
      obtain ⟨site,loc,atSite⟩ := List.mem_flatten.mp (all.mem_iff.mpr ms)
      obtain ⟨x,lt,hx⟩ := List.getElem_of_mem loc
      exact ⟨x,site,(List.getElem?_eq_getElem lt).trans (congrArg some hx),atSite⟩
    obtain ⟨x,l⟩ := get (tailSlot d i) rfl
    obtain ⟨y,r⟩ := get (headSlot d i) rfl
    exact ⟨x,y,mi,l,r⟩

/-- An interval together with the blue label and source at each step. -/
inductive StringOf (b : Board) (a : List Nat) : Nat → Nat → List Link → Prop
  | point (x : Nat) : StringOf b a x x []
  | next {x i y z : Nat} {qs : List Link} (e : Edge b a x i y) (tail : StringOf b a y z qs) :
      StringOf b a x z (⟨i,x,i,false⟩ :: qs)

def red (qs : List Link) (x : Nat) := qs.map Link.src ++ [x]

def Starts (b : Board) (a : List Nat) (x : Nat) :=
  ¬∃ y i, Edge b a y i x

variable {z : Nat} {qs : List Link}

private theorem agree_end (ok : Sound b a h)
    (u : Route b a x y i) (v : Route b a x z j)
    (t : Terminal b a y) (r : Terminal b a z) : y = z ∧ i = j := by
  induction u generalizing j with
  | done =>
    cases v with
    | done => exact ⟨rfl,rfl⟩
    | step e _ => exact False.elim (t ⟨_,_,e⟩)
  | step e _ ih =>
    cases v with
    | done => exact False.elim (r ⟨_,_,e⟩)
    | step e' v =>
      obtain ⟨_,eq⟩ := forward ok e e'
      subst_vars
      have ⟨a,b⟩ := ih v t
      exact ⟨a,congrArg Nat.succ b⟩

namespace StringOf

theorem first (path : StringOf b a x z qs) : front qs z = x := by
  cases path <;> rfl

theorem listed (path : StringOf b a x z qs) :
    Trail b z qs ∧ (∀ q ∈ qs, q.target = q.blue) := by
  induction path with
  | point => exact ⟨.endPoint,by simp⟩
  | next e rest ih =>
    refine ⟨.cons e.2.1 (by rw [rest.first]; exact e.2.2) ih.1,?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · exact ih.2 _ m

theorem route (path : StringOf b a x z qs) : Route b a x z qs.length := by
  induction path with
  | point => exact .done
  | next e _ ih => exact .step e ih

theorem visits (path : StringOf b a x z qs) (m : y ∈ red qs z) :
    ∃ k ≤ qs.length, Route b a y z k := by
  induction path with
  | point =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨0,Nat.le_refl _,.done⟩
  | next e rest ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,Nat.le_refl _,.step e rest.route⟩
    · obtain ⟨k,le,r⟩ := ih m
      exact ⟨k,Nat.le_succ_of_le le,r⟩

theorem once (path : StringOf b a x z qs) (ok : Sound b a h)
    (t : Terminal b a z) : (red qs z).Nodup := by
  induction path with
  | point => simp [red]
  | next e rest ih =>
    refine List.nodup_cons.mpr ⟨?_,ih t⟩
    intro m
    obtain ⟨k,le,u⟩ := rest.visits m
    have eq := (agree_end ok (.step e rest.route) u t t).2
    omega

theorem pred (path : StringOf b a x z qs) (ok : Sound b a h)
    (e : Edge b a y i j) (m : j ∈ red qs z) :
    j = x ∨ (⟨i,y,i,false⟩ : Link) ∈ qs := by
  induction path with
  | point => exact .inl (List.mem_singleton.mp m)
  | next edge rest ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl rfl
    rcases ih m with rfl | found
    · obtain ⟨rfl,rfl⟩ := backward ok e edge
      exact .inr (.head _)
    · exact .inr (.tail _ found)

theorem covered (path : StringOf b a x z qs) (ok : Sound b a h)
    (root : Starts b a x) (r : Route b a y z j) : y ∈ red qs z := by
  induction r with
  | done => exact List.mem_append_right _ (.head _)
  | step e _ ih =>
    have m := ih path
    rcases path.pred ok e m with eq | m
    · exact False.elim (root ⟨_,_,eq ▸ e⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)

end StringOf

/-- Start at a terminal and take all available predecessors. The
permanent exclusions force this process to terminate within h steps. -/
theorem maximal (hp : 0 < h) (ok : Sound b a h) (z : Nat) :
    ∃ x qs, StringOf b a x z qs ∧ Starts b a x := by
  have aux (fuel : Nat) (x : Nat) (qs : List Link) (p : StringOf b a x z qs)
      (room : h ≤ fuel + qs.length) : ∃ y rs, StringOf b a y z rs ∧ Starts b a y := by
    induction fuel generalizing x qs with
    | zero =>
      have := p.route.short hp ok
      omega
    | succ k ih =>
      by_cases endHere : Starts b a x
      · exact ⟨_,_,p,endHere⟩
      obtain ⟨y,i,e⟩ := Classical.byContradiction
        (show (¬ ∃ y i, Edge b a y i x) → False from endHere)
      exact ih y _ (.next e p) (by rw [List.length_cons]; omega)
  exact aux h z [] (.point z) (by simp)

structure Interval where
  start : Nat
  finish : Nat
  steps : List Link

def Interval.vertices (u : Interval) := red u.steps u.finish

structure Whole (b : Board) (a : List Nat) (u : Interval) : Prop where
  inside : u.finish < b.vs.length
  root : Starts b a u.start
  sink : Terminal b a u.finish
  walk : StringOf b a u.start u.finish u.steps

theorem Whole.member {u : Interval} (path : Whole b a u) (ok : Sound b a h)
    (hp : 0 < h) :
    x ∈ u.vertices ↔ x < b.vs.length ∧ last b a x = u.finish := by
  obtain ⟨t,_,r⟩ := stops hp ok x
  constructor
  · intro mx
    obtain ⟨_,_,step⟩ := path.walk.visits mx
    refine ⟨?_,(agree_end ok r step t path.sink).1⟩
    have e : ∀ y i j, Route b a y j i → j < b.vs.length → y < b.vs.length := by
      intro y i j walk small
      cases walk with
      | done => exact small
      | step edge _ =>
        obtain ⟨_,m,_⟩ := edge.2.1
        exact (List.getElem?_eq_some_iff.mp m).choose
    exact e _ _ _ step path.inside
  · rintro ⟨_,eq⟩
    rw [eq] at r
    exact path.walk.covered ok path.root r

private theorem eq_count (xs : List Nat) (nd : xs.Nodup) (x : Nat) :
    xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at nd
    rw [List.count_cons,ih nd.2]
    by_cases eq : x = y
    · simp [eq,nd.1]
    · simp [eq,Ne.symm eq]

structure Partition (b : Board) (a : List Nat) (us : List Interval) : Prop where
  paths : ∀ u ∈ us, Whole b a u
  vertices : (us.flatMap Interval.vertices).Perm (List.range b.vs.length)

/-- Extract one interval for each terminal, including isolated vertices.
The intervals partition the physical red indices. -/
theorem partitioned (hp : 0 < h) (ok : Sound b a h) :
    ∃ us, Partition b a us := by
  let ts := (List.range b.vs.length).filter (fun x => decide (Terminal b a x))
  have make (z : Nat) : ∃ u : Interval, u.finish = z ∧ (z ∈ ts → Whole b a u) := by
    by_cases m : z ∈ ts
    · have ⟨idx,d⟩ := List.mem_filter.mp m
      have terminal := of_decide_eq_true d
      obtain ⟨x,qs,path,start⟩ := maximal hp ok z
      exact ⟨⟨x,z,qs⟩,rfl,fun _ => ⟨List.mem_range.mp idx,start,terminal,path⟩⟩
    · exact ⟨⟨z,z,[]⟩,rfl,fun h => False.elim (m h)⟩
  let us := ts.map (fun z => (make z).choose)
  have terminals : us.map Interval.finish = ts := by
    simp [us,List.map_map,Function.comp_def,fun z => (make z).choose_spec.1]
  have paths : ∀ u ∈ us, Whole b a u := by
    intro u mu
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mu
    exact (make z).choose_spec.2 m
  have nodup (is : List Interval) (all : ∀ u ∈ is, Whole b a u)
      (nd : (is.map Interval.finish).Nodup) : (is.flatMap Interval.vertices).Nodup := by
    induction is with
    | nil => exact .nil
    | cons u is ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      have first := all u (.head _)
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨first.walk.once ok first.sink,ih (fun _ m => all _ (.tail _ m)) nd.2,?_⟩
      rintro x mx y my rfl
      obtain ⟨v,mv,my⟩ := List.mem_flatMap.mp my
      have eq := ((all v (.tail _ mv)).member ok hp).mp my
      exact nd.1 (List.mem_map.mpr ⟨v,mv,eq.2.symm.trans ((first.member ok hp).mp mx).2⟩)
  have covers (x : Nat) : x ∈ us.flatMap Interval.vertices ↔ x ∈ List.range b.vs.length := by
    rw [List.mem_flatMap,List.mem_range]
    constructor
    · rintro ⟨u,mu,mx⟩
      exact (((paths _ mu).member ok hp).mp mx).1
    · intro small
      obtain ⟨terminal,_,path⟩ := stops hp ok x
      have idx : last b a x < b.vs.length := by
        have dest {x y i : Nat} (walk : Route b a x y i) (m : x < b.vs.length) :
            y < b.vs.length := by
          induction walk with
          | done => exact m
          | step edge _ ih =>
            obtain ⟨_,u,_⟩ := edge.2.2
            exact ih (List.getElem?_eq_some_iff.mp u).choose
        exact dest path small
      have m : last b a x ∈ us.map Interval.finish := by
        rw [terminals]
        exact List.mem_filter.mpr ⟨List.mem_range.mpr idx,decide_eq_true terminal⟩
      obtain ⟨u,mu,e⟩ := List.mem_map.mp m
      exact ⟨u,mu,((paths u mu).member ok hp).mpr ⟨small,e.symm⟩⟩
  refine ⟨us,paths,List.perm_iff_count.mpr ?_⟩
  intro x
  have nd : (us.map Interval.finish).Nodup := by
    rw [terminals]
    exact List.filter_sublist.nodup List.nodup_range
  rw [eq_count _ (nodup us paths nd),eq_count _ List.nodup_range]
  simp only [covers]

namespace Partition

variable {us : List Interval}

theorem contains (part : Partition b a us) (ok : Sound b a h)
    (e : Edge b a x i y) :
    ∃ u ∈ us, (⟨i,x,i,false⟩ : Link) ∈ u.steps := by
  obtain ⟨_,m,_⟩ := e.2.2
  have inside := List.mem_range.mpr (List.getElem?_eq_some_iff.mp m).choose
  obtain ⟨u,mu,my⟩ := List.mem_flatMap.mp (part.vertices.mem_iff.mpr inside)
  have path := part.paths _ mu
  rcases path.walk.pred ok e my with eq | hit
  · exact False.elim (path.root ⟨_,_,eq ▸ e⟩)
  · exact ⟨_,mu,hit⟩

theorem selected (part : Partition b (available p) us) (static : Static b p)
    (v : State) (m : i ∈ Timing.arrows p v) :
    ∃ u ∈ us, ∃ q ∈ u.steps, q.blue = i := by
  obtain ⟨_,_,e⟩ := static.present i ((selected_sub p v).mem m)
  obtain ⟨u,mu,hit⟩ := part.contains static.ok e
  exact ⟨u,mu,_,hit,rfl⟩

end Partition

/-! ### Assigning boundary clocks and local decision tables -/

/-- A boundary names a target row and the end of that row. The same
row may occur at both boundaries. -/
abbrev Name := Nat × Bool

structure Instructions where
  left : Nat → Name
  right : Nat → Name
  color : Nat → Balance.Port
  order : List Nat → Nat → List Nat
  sign : List Nat → Nat → Bool

namespace Instructions

variable (f : Instructions)

def labels (u : Interval) := [f.left u.start,f.right u.finish]

def port (x : Name) : Balance.Port :=
  if x.2 then (f.color x.1).flip else f.color x.1

/-- At a pure initial vertex the first unselected arrow makes the
initial singleton early. The isolated-vertex case uses no early pair. -/
noncomputable def segment (b : Board) (u : Interval) : Segment where
  tag := u.finish
  a := f.port (f.left u.start)
  b := f.port (f.right u.finish)
  left := (f.left u.start).1
  right := (f.right u.finish).1
  first := if Head b u.start then none else u.steps.head?
  inside := if Head b u.start then u.steps else u.steps.tail
  last := u.finish
  region := []
  nearby := []
  order := f.order
  sign := f.sign

theorem links (b : Board) (u : Interval) : (f.segment b u).links = u.steps := by
  unfold Segment.links segment
  dsimp only
  split
  · rfl
  · cases u.steps <;> rfl

theorem vertices (b : Board) (u : Interval) : (f.segment b u).vertices = u.vertices := by
  rw [Segment.vertices,links]
  rfl

theorem paired (b : Board) (R : Nat) (us : List Interval)
    (ids : List Nat) (missing : List Name)
    (duals : (us.flatMap f.labels).Perm
      ((ids.flatMap (fun i => [(i,false),(i,true)])) ++ missing)) :
    let ss := (us.map (f.segment b)).map (localize b R)
    (ss.flatMap (fun s => [s.a,s.b])).Perm
      (((ids.map f.color).flatMap (fun x => [x,x.flip])) ++ missing.map f.port) := by
  have mapped := duals.map f.port
  simp only [List.map_append,List.map_flatMap,labels,List.map_cons,List.map_nil] at mapped
  dsimp only
  rw [List.flatMap_map,List.flatMap_map,List.flatMap_map]
  exact mapped

private theorem count_one (xs : List Name) (nd : xs.Nodup) (x : Name) :
    xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at nd
    rw [List.count_cons]
    by_cases eq : y = x
    · rw [← eq,List.count_eq_zero.mpr nd.1]; simp
    · simpa [eq] using ih nd.2

private theorem count_bound (b : Board) (us : List Interval) (i : Nat) :
    (us.map (f.segment b)).countP (fun s => decide (usesBoundary s i)) ≤
      (us.flatMap f.labels).count (i,false) + (us.flatMap f.labels).count (i,true) := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.countP_cons,List.flatMap_cons,List.count_append,List.count_append]
    have one : (if decide (usesBoundary (f.segment b u) i) then 1 else 0) ≤
        (f.labels u).count (i,false) + (f.labels u).count (i,true) := by
      split
      · rename_i hit
        have m : (i,false) ∈ f.labels u ∨ (i,true) ∈ f.labels u := by
          have named (x : Name) (mx : x ∈ f.labels u) (eq : i = x.1) :
              (i,false) ∈ f.labels u ∨ (i,true) ∈ f.labels u := by
            rcases x with ⟨j,d⟩
            change i = j at eq
            subst i
            cases d
            · exact .inl mx
            · exact .inr mx
          rcases of_decide_eq_true hit with a | a
          · exact named (f.left u.start) (.head _) a
          · exact named (f.right u.finish) (.tail _ (.head _)) a
        rcases m with m | m <;> have := List.count_pos_iff.mpr m <;> omega
      · exact Nat.zero_le _
    omega

theorem intervals {us : List Interval} (static : Static b p)
    (part : Partition b (available p) us) (hp : 0 < h)
    (order : ∀ a x, (f.order a x).length ≤ K)
    (nd : (us.flatMap f.labels).Nodup) :
    Intervals b (us.map (f.segment b)) n h K := by
  constructor
  · intro s ms
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp ms
    have walk := (part.paths u m).walk
    have len := walk.route.short hp static.ok
    constructor
    · rw [links]
      exact walk.listed.1
    · rw [vertices,Interval.vertices,red,List.length_append,List.length_map,List.length_singleton]
      exact len
    · exact order
    · rw [links]
      exact walk.listed.2
  · rw [List.flatMap_map]
    have eq : (fun a => (f.segment b a).vertices) = Interval.vertices := funext (f.vertices b)
    rw [eq]
    obtain ⟨rest,pr⟩ := (List.range_sublist.mpr static.inside).exists_perm_append
    exact ⟨_,(part.vertices.append_right rest).trans pr.symm,List.sublist_append_left _ _⟩
  · intro i
    exact Nat.le_trans (f.count_bound b us i)
      (Nat.add_le_add (count_one _ nd _) (count_one _ nd _))

end Instructions

/-- A physical pool supplies a guide and a fixed partition into
intervals. Uniform clock support bounds depend only on h and on the
chosen radius R for the order tables. -/
theorem physical_layout (vx : Valid xs) (vy : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ord : Positioned (disp past)) (hp : 0 < h)
    (q : Physical.Prepared xs ys disp h past bad ps pool) :
    let b := Dependencies.input xs ys past (disp past)
    ∃ guide : Guide pool, ∃ us, Partition b (available pool) us ∧
      (∀ v i, i ∈ Timing.arrows pool v → ∃ u ∈ us, ∃ a ∈ u.steps, a.blue = i) ∧
      ∀ R, h ≤ R → ∀ K, ∀ f : Instructions,
        (∀ a x, (f.order a x).length ≤ K) →
        (us.flatMap f.labels).Nodup →
        Timing.Layout pool guide ((us.map (f.segment b)).map (localize b R))
          K (width h R) (load h R) := by
  intro b
  have r := realized vx vy ne labels ord hp q
  have static := physical_static vx vy ne labels ord hp q
  obtain ⟨us,part⟩ := partitioned hp static.ok
  refine ⟨r.guide,us,part,fun v _ m => part.selected static v m,?_⟩
  intro R hr K f order nd
  exact r.layout (f.intervals static part hp order nd) hr

/-! ### Radius of the actual trimmed component -/

open Trimming (Graph Connected)

/-- Repeated positions are unnecessary when tracing a connection in
the undirected dependency graph. Store the endpoints of the steps in
reverse order, leaving the initial position implicit. -/
private inductive Walk (f : Graph) (root : Nat) : Nat → List Nat → Prop
  | start : Walk f root root []
  | next {x y : Nat} {xs : List Nat} (old : Walk f root x xs)
      (e : (∃ a, f x = some a ∧ a.dst = y) ∨ (∃ a, f y = some a ∧ a.dst = x)) :
      Walk f root y (y :: xs)

variable {f : Graph} {ns : List Nat}

private theorem Walk.before (w : Walk f x y ns) (m : z ∈ ns) :
    ∃ ms, Walk f x z ms ∧ ms.Sublist ns := by
  induction w with
  | start => contradiction
  | next old e ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,.next old e,.refl _⟩
    obtain ⟨_,u,s⟩ := ih m
    exact ⟨_,u,.cons _ s⟩

private def Simple (f : Graph) (x y : Nat) :=
  ∃ ns, Walk f x y ns ∧ ns.Nodup ∧ ∀ z ∈ ns, Connected f x z

private theorem extend (u : Simple f x y) (m : Connected f x z)
    (e : (∃ a, f y = some a ∧ a.dst = z) ∨ (∃ a, f z = some a ∧ a.dst = y)) :
    Simple f x z := by
  obtain ⟨ns,w,nd,ok⟩ := u
  by_cases hit : z ∈ ns
  · obtain ⟨ms,a,b⟩ := w.before hit
    exact ⟨ms,a,b.nodup nd,fun _ h => ok _ (b.mem h)⟩
  refine ⟨_,.next w e,List.nodup_cons.mpr ⟨hit,nd⟩,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | h
  · exact m
  · exact ok i h

private theorem simple (m : Connected f x y) : Simple f x y := by
  induction m with
  | refl => exact ⟨[],.start,.nil,by simp⟩
  | forward p e ih => exact extend ih (.forward p e) (.inl ⟨_,e,rfl⟩)
  | backward p e ih => exact extend ih (.backward p e) (.inr ⟨_,e,rfl⟩)

private theorem list_length {is js : List Nat} (nd : is.Nodup) (sub : is ⊆ js) :
    is.length ≤ js.length := by
  induction is generalizing js with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at nd
    have m := sub (.head _)
    have less := ih (js := js.erase i) nd.2 (by
      intro j hj
      have ne : j ≠ i := fun e => nd.1 (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ hj)))
    rw [List.length_erase_of_mem m] at less
    have := List.length_pos_of_mem m
    rw [List.length_cons]
    omega

def componentSize (h : Nat) := (h+2)^(h*h+h*h)*h

def distance (h : Nat) := h + componentSize h * h

def extent (h : Nat) := distance h + h

structure Local (b : Board) (p : Pool n h) (ps : List Piece) (right : Nat → Bool)
    extends Realized p b ps right, Static b p where
  count : b.vs.length ≤ p.N
  direction : Aligned b ps right
  spacing : ∀ v, Separated b ps (sample p v).1

theorem physical_local (vx : Valid xs) (vy : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ord : Positioned (disp past)) (hp : 0 < h)
    (q : Physical.Prepared xs ys disp h past bad ps pool)
    (c : Coherent xs ys past (disp past) ps) :
    Local (Dependencies.input xs ys past (disp past)) pool ps
      (direction xs ys past (disp past)) := by
  refine ⟨realized vx vy ne labels ord hp q,physical_static vx vy ne labels ord hp q,
    ?_,aligned c,?_⟩
  · have cnt := active_count vx vy q.trace
    rw [physical_size vx vy labels] at cnt
    change (sites xs ys past).length ≤ pool.N
    rw [sites,List.length_map,q.count,Incidences.size]
    omega
  intro v
  refine ⟨q.partition.symm,?_⟩
  change ∀ i j u w, u ++ i::j::w ∈ pieces (disp past) ps →
    i ∈ (sample pool v).1 → j ∈ (sample pool v).1 → False
  rw [← q.order]
  exact picks_separated q.distinct (choices pool v) (.refl _)

namespace Local

variable (loc : Local b p ps right)
include loc

theorem trimmed (v : State) : Sound b (Timing.arrows p v) h :=
  loc.ok.sub (selected_sub p v).subset

theorem size (v : State) (x : Nat) :
    ∃ vs, List.length vs ≤ componentSize h ∧
      ∀ j, Connected (p.graph (Timing.arrows p v)) x j → j ∈ vs := by
  have nd := ((picks_sublist (choices p v)).trans List.filter_sublist).nodup loc.distinct
  have real : b.vs.length ≤ p.N := by
    exact loc.count
  unfold Timing.arrows Trimming.keep
  rw [loc.dep]
  exact components loc.pos (loc.sound v) (loc.spacing v) loc.direction real nd (sample p v).2 x

theorem close (v : State) (m : Connected (p.graph (Timing.arrows p v)) x y) :
    y ∈ ball b (componentSize h * h) x := by
  obtain ⟨vs,small,cover⟩ := loc.size v x
  obtain ⟨ns,w,nd,reach⟩ := simple m
  have le : ns.length ≤ componentSize h :=
    Nat.le_trans (list_length nd (fun _ hm => cover _ (reach _ hm))) small
  have walk {z ms} (u : Walk (p.graph (Timing.arrows p v)) x z ms) :
      z ∈ ball b (ms.length*h) x := by
    rw [loc.dep] at u
    induction u with
    | start => exact center _ _ _
    | next _ e ih =>
      rw [List.length_cons,Nat.succ_mul]
      apply travel ih
      rcases e with ⟨a,ma,rfl⟩ | ⟨a,ma,eq⟩
      · exact (graph_cover loc.pos (loc.trimmed v) a ma).2
      · rw [← eq]
        exact reverse_ball loc.ok.nd (graph_cover loc.pos (loc.trimmed v) a ma).2
  exact grow (walk w) (Nat.mul_le_mul_right _ le)

end Local

end BurntLimit.Wiring
