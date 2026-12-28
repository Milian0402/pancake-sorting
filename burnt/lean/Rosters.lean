import Lane
import IdealRows

/-!
Derive both lists of visits from the selected physical contacts.
Deleting a row does two things. Its openings become initial splits on
this side and its prescribed contacts become splits on the opposite side.
-/
namespace BurntLimit.Payment
open Centers.Projection Batching Ledger Splices Tally Phases Incidences

variable {src xs ys : Word} {h W n R L : Nat} {free goal free' goal' links base : Edges}

/-- The reference schedule before thinning or joining. -/
structure Roster (free goal : Edges) (h : Nat) where
  out : Int → Int
  initial : Edges
  rows : List Word
  short : IdealRows.validRows rows h
  cuts : (both initial ++ rows.flatMap (openings out)).Perm (both free)
  installed : (rows.flatMap (internal out)).Perm (both goal)

theorem both_append (a b : Edges) : both (a++b) = both a ++ both b := List.flatMap_append

private theorem from_indices (red : Edges) (is : List Nat) :
    both (is.map (atCut red)) = IdealRows.openedAll red is := by
  rw [both,List.flatMap_map]
  rfl

variable {disp : List Phase → Display} {past : List Phase} {bad : Nat → Bool}
  {ps : List Piece} {keep : List Nat}

theorem rosters_exact (v : Valid xs) (u : Valid ys)
    (eq : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (hp : 2 ≤ h)
    (sub : keep ⊆ retained xs ys past) :
    ∃ (a : Roster (active xs ys past) (picked xs ys keep) h)
      (b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h),
      a.initial = (IdealRows.changes xs ys past (disp past) h).map (atCut (active xs ys past)) ∧
      b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs)) ∧
      a.out = PhaseRows.out (active xs ys past) ∧ b.out = PhaseRows.out (residual ys xs) := by
  obtain ⟨left,sa,_,_,ca,ma⟩ := IdealRows.split_input_rows v u eq ok ord (by omega) sub
  obtain ⟨right,sb,_,_,cb,mb⟩ := IdealRows.target_rows u ok sub
  let ia := IdealRows.changes xs ys past (disp past) h
  let ib := IdealRows.exterior xs ys
  refine ⟨⟨PhaseRows.out (active xs ys past),ia.map (atCut (active xs ys past)),left,
    sa,by rw [from_indices]; exact ca,ma⟩,
    ⟨PhaseRows.out (residual ys xs),ib.map (atCut (residual ys xs)),right,
    fun x m => ⟨(sb x m).1,Nat.le_trans (sb x m).2 hp⟩,by rw [from_indices]; exact cb,mb⟩,
    rfl,rfl,rfl,rfl⟩

theorem rosters (v : Valid xs) (u : Valid ys)
    (eq : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (hp : 2 ≤ h) (le : h ≤ xs.length)
    (sub : keep ⊆ retained xs ys past) :
    ∃ (a : Roster (active xs ys past) (picked xs ys keep) h)
      (b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h),
      a.initial.length + 1 ≤ 48*(xs.length/h) ∧ b.initial.length ≤ 2 := by
  obtain ⟨a,b,x,y,_⟩ := rosters_exact v u eq ok ord hp sub
  refine ⟨a,b,?_,?_⟩
  · rw [x,List.length_map]
    exact IdealRows.changes_cost v u ok (by omega) le
  · rw [y,List.length_map,IdealRows.exterior_length]
    exact ok.splits

def openCuts (out : Int → Int) (rows : Chain) : Edges :=
  rows.flatten.map (fun x => (out x,-out (-x)))

theorem openCuts_exact (out : Int → Int) (rows : Chain) :
    both (openCuts out rows) = rows.flatMap (openings out) := by
  unfold openCuts both
  rw [List.flatMap_map]
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatten_cons,List.flatMap_append,List.flatMap_cons,ih]
    rfl

def formed (out : Int → Int) : Word → Edges
  | [] => []
  | [_] => []
  | a::b::t => (out a,-out (-b))::formed out (b::t)

theorem made_one (out : Int → Int) (w : Word) :
    both (formed out w) = internal out w ∧ (formed out w).length = w.length-1 := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a t ih =>
    cases t with
    | nil => exact ⟨rfl,rfl⟩
    | cons b t =>
      unfold both at ih ⊢
      rw [formed,List.flatMap_cons,ih.1,List.length_cons,ih.2]
      simp [PhaseRows.both,internal,joins]

def made (out : Int → Int) (ws : Chain) : Edges := ws.flatMap (formed out)

theorem made_all (out : Int → Int) (ws : Chain) :
    both (made out ws) = ws.flatMap (internal out) ∧ (made out ws).length ≤ ws.flatten.length := by
  induction ws with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons w ws ih =>
    rw [show made out (w::ws) = formed out w ++ made out ws from rfl,both_append,
      (made_one out w).1,ih.1,List.length_append,(made_one out w).2,
      List.flatten_cons,List.length_append]
    exact ⟨rfl,by omega⟩

private theorem turn_open (out : Int → Int) (w : Word) :
    (openings out (flip w)).Perm (openings out w) := by
  induction w with
  | nil => exact .refl _
  | cons x w ih =>
    have e : (openings out [-x]).Perm (openings out [x]) := by
      simp only [openings,List.flatMap_cons,List.flatMap_nil,List.append_nil,bond,Int.neg_neg]
      exact .swap _ _ _
    rw [show flip (x::w) = flip w ++ [-x] by simp [flip],openings_cat]
    exact ((ih.append e).trans List.perm_append_comm)

private theorem turn_made (out : Int → Int) (w : Word) :
    (internal out (flip w)).Perm (internal out w) := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    cases w with
    | nil => exact .refl _
    | cons b w =>
      have e : (seam out (flip (b::w)) [-a]).Perm (bond (out a) (-out (-b))) := by
        simp [seam,flip,bond]
        exact .swap _ _ _
      rw [show flip (a::b::w) = flip (b::w) ++ [-a] by simp [flip],glue,
        show internal out [-a] = [] by rfl,List.append_nil]
      have h := (ih.append e).trans List.perm_append_comm
      simpa only [internal,joins,Int.neg_neg] using h

private theorem under_key (f : Word → Edges) (inv : ∀ w, (f (flip w)).Perm (f w)) (ws : Chain) :
    ((ws.map blockKey).flatMap f).Perm (ws.flatMap f) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    have p : (f (blockKey w)).Perm (f w) := by
      unfold blockKey
      split
      · exact .refl _
      · exact inv _
    exact p.append ih

theorem reorient {a b : Chain} (e : (a.map blockKey).Perm (b.map blockKey))
    (f : Word → Edges) (inv : ∀ w, (f (flip w)).Perm (f w)) :
    (a.flatMap f).Perm (b.flatMap f) :=
  (under_key f inv a).symm.trans ((e.flatMap_right _).trans (under_key f inv b))

private theorem openings_flat (out : Int → Int) (ws : Chain) :
    openings out ws.flatten = ws.flatMap (openings out) := by
  induction ws with
  | nil => rfl
  | cons a ws ih => rw [List.flatten_cons,List.flatMap_cons,openings_cat,ih]

/-- Orient the rows after the choice of clocks. A removed row is
recorded in full, even if it is only a singleton. -/
structure Trim (p : Roster free goal h) where
  live : Chain
  gone : Chain
  cover : ((live ++ gone).map blockKey).Perm (p.rows.map blockKey)

namespace Trim
variable {p : Roster free goal h} (t : Trim p)

def saved := made p.out t.live
def lost := made p.out t.gone
def separated (more : Edges) := p.initial ++ openCuts p.out t.gone ++ more

theorem short : IdealRows.validRows t.live h := by
  intro x mx
  have m := t.cover.mem_iff.mp
    (List.mem_map.mpr ⟨x,List.mem_append_left _ mx,rfl⟩)
  obtain ⟨y,my,e⟩ := List.mem_map.mp m
  have := p.short _ my
  rcases blockKey_eq.mp e.symm with rfl|e
  · exact this
  · rw [e]
    have ne := this.1
    have len := (p.short y my).2
    exact ⟨by simpa [flip] using ne,
      by simpa [flip] using len⟩

theorem stock : (both t.saved ++ both t.lost).Perm (both goal) := by
  have eq := reorient t.cover (internal p.out) (turn_made p.out)
  rw [List.flatMap_append] at eq
  rw [saved,lost,(made_all _ _).1,(made_all _ _).1]
  exact eq.trans p.installed

theorem lost_le : t.lost.length ≤ t.gone.flatten.length :=
  (made_all _ _).2

theorem stock_size : t.saved.length + t.lost.length = goal.length := by
  have := t.stock.length_eq
  rw [List.length_append,both_length,both_length,both_length] at this
  omega

theorem inventory (more : Edges) :
    (t.live.flatMap (openings p.out) ++ both (t.separated more)).Perm (both (free ++ more)) := by
  have eq := reorient t.cover (openings p.out) (turn_open p.out)
  rw [List.flatMap_append] at eq
  rw [separated,both_append,both_append,both_append,openCuts_exact]
  apply List.perm_iff_count.mpr
  intro x
  have a := List.perm_iff_count.mp eq x
  have b := List.perm_iff_count.mp p.cuts x
  simp only [List.count_append] at a b ⊢
  omega

theorem starts (more : Edges) :
    (t.separated more).length = p.initial.length + t.gone.flatten.length + more.length := by
  rw [separated,List.length_append,List.length_append,openCuts,List.length_map]

theorem supply {real base : Edges} (inv : (bonds src).Perm (base ++ both goal ++ both real)) :
    (bonds src).Perm (base ++ both t.saved ++ both (real ++ t.lost)) := by
  rw [both_append]
  apply List.perm_iff_count.mpr
  intro x
  have a := List.perm_iff_count.mp inv x
  have b := List.perm_iff_count.mp t.stock x
  simp only [List.count_append] at a b ⊢
  omega

/-- Order rows into paths and cycles using exactly the accepted joins. -/
structure Routing (links : Edges) where
  paths : Group
  cycles : Group
  rows : (paths ++ cycles).flatten.Perm t.live
  live : ∀ b ∈ paths ++ cycles, b.flatten ≠ []
  long : ∀ b ∈ cycles, h < b.length
  paired : (wires p.out paths cycles).Perm (both links)

def lane (more : Edges) (r : t.Routing links) : Lane (free ++ more) t.saved links h h where
  out := p.out
  splits := t.separated more
  paths := r.paths
  cycles := r.cycles
  live := r.live
  long := r.long
  short := fun x m => t.short x (r.rows.mem_iff.mp m)
  cuts := by
    rw [openings_flat]
    exact ((r.rows.flatMap_right _).append_right _).trans (t.inventory more)
  contacts := by
    rw [saved,(made_all _ _).1]
    exact r.rows.flatMap_right _
  paired := r.paired

end Trim

end BurntLimit.Payment
