import rate.Footprints

/-!
Physical owners of the two kinds of clock jobs. Every target pair
is named by its first cut. Each input job consists of the fibers of
terminals scheduled together in a single connected component.
-/
namespace BurntLimit.Rate
open Assembly Wiring Timing Incidences Phases Trimming Clocks
open scoped Classical

variable {n h i j x : Nat} {xs ys : List Int} {past : List Phase}
    {disp : List Phase → Display} {ps : List Piece} {bad : Nat → Bool}

/-- First and second cut of the pair responsible for a phase job.
Every other target visit gets its own owner. -/
def ownerBlue : List Request → Nat → Nat
  | [], i => i
  | r::rs, i => if i = r.b.1 then r.a.1 else ownerBlue rs i

def partner : List Request → Nat → Nat
  | [], i => i
  | r::rs, i => if i = r.a.1 then r.b.1 else partner rs i

theorem spent_eq (past : List Phase) : (chosen past).flatMap cuts = spent past := by
  induction past with
  | nil => rfl
  | cons p ps ih =>
    change (p.pairs ++ chosen ps).flatMap cuts = p.pairs.flatMap cuts ++ spent ps
    rw [List.flatMap_append,ih]

theorem blue_free {rs : List Request} (free : i ∉ rs.flatMap cuts) : ownerBlue rs i = i := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.mem_append,not_or] at free
    have no : i ≠ r.b.1 := fun e => free.1 (by simp [e,cuts])
    rw [ownerBlue,if_neg no,ih free.2]

theorem blue_pair {r : Request} {rs : List Request} (d : (rs.flatMap cuts).Nodup)
    (m : r ∈ rs) :
    ownerBlue rs r.a.1 = r.a.1 ∧ ownerBlue rs r.b.1 = r.a.1 ∧ partner rs r.a.1 = r.b.1 := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [List.flatMap_cons,List.nodup_append] at d
    rcases List.mem_cons.mp m with rfl|u
    · have off : r.a.1 ∉ rs.flatMap cuts := fun e => d.2.2 _ (.head _) _ e rfl
      simp [ownerBlue,partner,r.distinct,blue_free off]
    · have dis (i) (mi : i ∈ cuts r) : i ≠ a.a.1 ∧ i ≠ a.b.1 := by
        have hit : i ∈ rs.flatMap cuts := List.mem_flatMap.mpr ⟨r,u,mi⟩
        exact ⟨fun e => d.2.2 _ (.head _) _ hit e.symm,
          fun e => d.2.2 _ (.tail _ (.head _)) _ hit e.symm⟩
      have l := dis _ (.head _)
      have t := dis _ (.tail _ (.head _))
      simpa only [ownerBlue,partner,if_neg l.1,if_neg l.2,if_neg t.2] using ih d.2.1 u

theorem blue_member {rs : List Request} (d : (rs.flatMap cuts).Nodup) (i : Nat) :
    ownerBlue rs i = i ∨ (partner rs (ownerBlue rs i) = i ∧ ownerBlue rs i ∈ rs.flatMap cuts) := by
  by_cases m : i ∈ rs.flatMap cuts
  · obtain ⟨r,mr,e⟩ := List.mem_flatMap.mp m
    obtain ⟨f,g,k⟩ := blue_pair d mr
    rcases List.mem_cons.mp e with rfl|e
    · exact .inl f
    rw [List.mem_singleton.mp e,g]
    exact .inr ⟨k,List.mem_flatMap.mpr ⟨_,mr,.head _⟩⟩
  · exact .inl (blue_free m)

structure Targets (n : Nat) (past : List Phase) : Prop where
  unique : ((chosen past).flatMap cuts).Nodup
  inside : (chosen past).flatMap cuts ⊆ List.range n

theorem physical_targets {q : Pool xs.length h}
    (len : ys.length = xs.length) (ne : ys ≠ [])
    (pre : Physical.Prepared xs ys disp h past bad ps q) : Targets xs.length past := by
  obtain ⟨d,sub⟩ := pre.trace.fresh (on_live xs ys)
  constructor
  · rwa [spent_eq]
  · rw [spent_eq]
    intro i hit
    have m : i ∈ ids (residual ys xs) := (List.mem_filter.mp (sub hit)).1
    have s := List.mem_range.mp m
    have := residual_count ne xs
    exact List.mem_range.mpr (by omega)

variable {b : Dependencies.Board} {p : Pool n h} {right : Nat → Bool}

private theorem terminal_limit (r : Local b p ps right) (v : State) (lt : x < n) :
    Dependencies.last b (arrows p v) x < n := by
  obtain ⟨_,m,path⟩ := Dependencies.stops r.pos (r.trimmed v) x
  have step {a y k} (path : Dependencies.Route b (arrows p v) a y k) (s : a < n) : y < n := by
    induction path with
    | done => exact s
    | step e _ ih =>
      apply ih
      obtain ⟨_,hit,_⟩ := e.2.2
      exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose
        (Nat.le_trans r.count p.contracted)
  exact step path lt

/-- An isolated or early row may always use its own clock. A shared
start is legal only within the trimmed component. -/
noncomputable def origin (p : Pool n h) (v : State) (seed : Nat → Nat) (x : Nat) : Nat :=
  if seed x < n ∧ Connected (p.graph (arrows p v)) (seed x) x then seed x else x

theorem origin_connected (p : Pool n h) (v : State) (seed : Nat → Nat) (x : Nat) :
    Connected (p.graph (arrows p v)) (origin p v seed x) x := by
  unfold origin
  split
  · exact (by assumption : seed x < n ∧ _).2
  · exact .refl _

noncomputable def owner (b : Dependencies.Board) (p : Pool n h) (past : List Phase)
    (v : State) (seed : Nat → Nat) (i : Nat) :=
  if i < n then ownerBlue (chosen past) i else
    n + origin p v seed (Dependencies.last b (arrows p v) (i-n))

variable {v : State} {seed : Nat → Nat}

theorem Targets.bound (blue : Targets n past) (i : Nat) (hi : i < n) :
    ownerBlue (chosen past) i < n := by
  rcases blue_member blue.unique i with e|e
  · rwa [e]
  exact List.mem_range.mp (blue.inside e.2)

theorem owner_limit (r : Local b p ps right) (blue : Targets n past)
    (i : Nat) (hi : i < 2*n) : owner b p past v seed i < 2*n := by
  unfold owner
  split
  · rename_i h
    have := blue.bound i h
    omega
  · have := terminal_limit r v (show i-n < n by omega)
    unfold origin
    split <;> omega

private theorem blue_group (blue : Targets n past) (hi : i < n) :
    ((List.range (2*n)).filter (fun j => owner b p past v seed j == i)).length ≤ 2 := by
  apply subset_length (ys := [i,partner (chosen past) i])
    (List.filter_sublist.nodup List.nodup_range)
  intro x mx
  have e := beq_iff_eq.mp (List.mem_filter.mp mx).2
  unfold owner at e
  split at e
  · rcases blue_member blue.unique x with f | f
    · exact List.mem_cons.mpr (.inl (by omega))
    · rw [← e]
      exact .tail _ (List.mem_singleton.mpr f.1.symm)
  · omega

private theorem red_group (r : Local b p ps right) (blue : Targets n past) (hi : n ≤ i) :
    ((List.range (2*n)).filter (fun j => owner b p past v seed j == i)).length ≤
      componentSize h * h := by
  obtain ⟨nodes,small,hit⟩ := r.size v (i-n)
  let fiber := Dependencies.fiber b (arrows p v) h
  let labels := (nodes.flatMap fiber).map (n + ·)
  have size : labels.length ≤ componentSize h * h := by
    unfold labels
    rw [List.length_map]
    exact Nat.le_trans (flat_bound _ _ h (by intros; simp [fiber,Dependencies.fiber]))
      (Nat.mul_le_mul_right h small)
  apply Nat.le_trans (subset_length (List.filter_sublist.nodup List.nodup_range) _) size
  intro x mx
  have e := beq_iff_eq.mp (List.mem_filter.mp mx).2
  unfold owner at e
  split at e
  · rename_i lt
    have := blue.bound x lt
    omega
  · let t := Dependencies.last b (arrows p v) (x-n)
    have inside : t ∈ nodes := hit _ (by
      rw [← e,Nat.add_sub_cancel_left]
      exact origin_connected p v seed t)
    exact List.mem_map.mpr ⟨x-n,List.mem_flatMap.mpr ⟨_,inside,
      Dependencies.in_fiber r.pos (r.trimmed v) _⟩,by omega⟩

noncomputable def book (hh : 4 ≤ h) (r : Local b p ps right)
    (blue : Targets n past) (scene : Venue h) (v : State) (seed : Nat → Nat) :
    Booking n h where
  venue := scene
  owner := owner b p past v seed
  inside := owner_limit r blue
  hands := by
    intro i
    by_cases small : i < n
    · have pos : 0 < componentSize h := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      exact Nat.le_trans (blue_group blue small)
        (Nat.le_trans (by omega : 2 ≤ h) (Nat.le_mul_of_pos_left _ pos))
    · exact red_group r blue (by omega)
  target := fun _ e => blue_group blue e

theorem pair_job (hh : 4 ≤ h) (r : Local b p ps right)
    (blue : Targets n past) (scene : Venue h) (v : State) (seed : Nat → Nat)
    {e : Request} (m : e ∈ chosen past) :
    let bk := book hh r blue scene v seed
    e.a.1 ∈ bk.roster e.a.1 ∧ e.b.1 ∈ bk.roster e.a.1 := by
  let bk := book hh r blue scene v seed
  have a : e.a.1 < n := List.mem_range.mp (blue.inside (List.mem_flatMap.mpr ⟨_,m,.head _⟩))
  have b : e.b.1 < n := List.mem_range.mp (blue.inside (List.mem_flatMap.mpr ⟨_,m,.tail _ (.head _)⟩))
  have pair := blue_pair blue.unique m
  exact ⟨bk.member.mpr ⟨by omega,by simpa only [bk,book,owner,if_pos a] using pair.1⟩,
    bk.member.mpr ⟨by omega,by simpa only [bk,book,owner,if_pos b] using pair.2.1⟩⟩

end BurntLimit.Rate
