import rate.BlockPlay

/-!
Between two cuts, follow only the intervening row transitions.
Within a row the consecutive cuts and contacts require no new joins.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Supports
namespace Schedule

variable {f : Frame} {node : Int → Nat} {out : Int → Int} {w : Word} {x y : Int}

private theorem in_cut {i : Int}
    (cut : Route f (node (-out i)) (node (-out (-i))) 1 [])
    (mx : x ∈ [-out i,-out (-i)]) (my : y ∈ [-out i,-out (-i)]) :
    ∃ k ≤ 1, Route f (node x) (node y) k [] := by
  simp at mx my
  rcases mx with rfl|rfl <;> rcases my with rfl|rfl
  · exact ⟨0,by decide,.here _⟩
  · exact ⟨1,by decide,cut⟩
  · exact ⟨1,by decide,cut.reverse⟩
  · exact ⟨0,by decide,.here _⟩

theorem in_row
    (old : ∀ a b, (-a,b) ∈ openings out w ++ internal out w →
      Route f (node a) (node b) 1 [])
    (mx : x ∈ labelsOf (openings out w)) (my : y ∈ labelsOf (openings out w)) :
    ∃ k < 2*w.length, Route f (node x) (node y) k [] := by
  induction w generalizing x y with
  | nil => contradiction
  | cons i w ih =>
    have asList : labelsOf (openings out (i::w)) =
        [-out i,-out (-i)] ++ labelsOf (openings out w) := by
      simp [labelsOf,openings,bond]
    have cut : Route f (node (-out i)) (node (-out (-i))) 1 [] := by
      apply old
      rw [Int.neg_neg]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,.head _,.head _⟩)
    rw [asList] at mx my
    rw [List.length_cons]
    have head (a : Int) (ma : a ∈ [-out i,-out (-i)]) (b : Int)
        (mb : b ∈ [-out i,-out (-i)]) :
        ∃ k < 2*(w.length+1), Route f (node a) (node b) k [] := by
      obtain ⟨k,le,h⟩ := in_cut cut ma mb
      exact ⟨k,by omega,h⟩
    cases w with
    | nil =>
      exact head x mx y my
    | cons j w =>
      have split : internal out (i::j::w) =
          bond (out i) (-out (-j)) ++ internal out (j::w) := by
        simp [internal,Batching.joins]
      rw [split,openings,List.flatMap_cons] at old
      have tail : ∀ a b, (-a,b) ∈ openings out (j::w) ++ internal out (j::w) →
          Route f (node a) (node b) 1 [] := by
        intro a b m
        apply old
        exact List.mem_append.mpr ((List.mem_append.mp m).imp
          (List.mem_append_right _) (List.mem_append_right _))
      have hop := old (-out i) (-out (-j)) (by
        rw [Int.neg_neg]
        exact List.mem_append_right _ (List.mem_append_left _ (.head _)))
      have start : -out (-j) ∈ labelsOf (openings out (j::w)) := by
        simp [labelsOf,openings,bond]
      have cross (a : Int) (ma : a ∈ [-out i,-out (-i)]) (b : Int)
          (mb : b ∈ labelsOf (openings out (j::w))) :
          ∃ k < 2*((j::w).length+1), Route f (node a) (node b) k [] := by
        obtain ⟨l,hl,p⟩ := in_cut cut ma (.head _)
        obtain ⟨r,hr,q⟩ := ih tail start mb
        exact ⟨l+1+r,by omega,.seq (.seq p hop) q⟩
      rcases List.mem_append.mp mx with l|l <;> rcases List.mem_append.mp my with r|r
      · exact head x l y r
      · exact cross x l y r
      · obtain ⟨k,le,p⟩ := cross y r x l
        exact ⟨k,le,p.reverse⟩
      · obtain ⟨k,le,p⟩ := ih tail l r
        exact ⟨k,by omega,p⟩

private theorem first_bridge {ws : Chain} (out : Int → Int) (a : w ≠ [])
    (b : ws.flatten ≠ []) :
    exitSlot out w ∈ labelsOf (openings out w) ∧
    entry out ws.flatten ∈ slotsOf out ws ∧
    (-(exitSlot out w),entry out ws.flatten) ∈ seam out w ws.flatten := by
  refine ⟨(row_ports out w a).symm.subset (List.mem_append_right _ (.tail _ (.head _))),
    (row_ports out _ b).symm.subset (List.mem_append_right _ (.head _)),?_⟩
  rw [seam,List.getLast?_eq_some_getLast a,List.head?_eq_some_head b,exitSlot,entry,Int.neg_neg]
  simp only [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast a,
    List.headD_eq_head?_getD,List.head?_eq_some_head b,Option.getD_some]
  exact .head _

variable {ws : Chain} {u v : Word} {decode : Nat → Int} {hs : History}

private def MarkedRoute (f : Frame) (node : Int → Nat) (decode : Nat → Int) (hs : History)
    (out : Int → Int) (ws : Chain) (u v : Word) (x y : Int) :=
  ∃ k < 2*ws.flatten.length, ∃ js : History, Route f (node x) (node y) k js ∧
    js.Nodup ∧ (∀ e ∈ js, e ∈ hs ∧ decode e.1 ∈ slotsOf out ws ∧ decode e.2 ∈ slotsOf out ws) ∧
    (js = [] → u = v)

private theorem backwards (p : MarkedRoute f node decode hs out ws u v x y) :
    MarkedRoute f node decode hs out ws v u y x := by
  obtain ⟨k,lt,js,path,nd,tags,empty⟩ := p
  exact ⟨k,lt,js.reverse,path.reverse,(List.reverse_perm js).symm.nodup nd,
    fun _ m => tags _ (List.mem_reverse.mp m),fun e => (empty (by simpa using e)).symm⟩

private theorem slot_split (out : Int → Int) (w : Word) (ws : Chain) :
    slotsOf out (w::ws) = labelsOf (openings out w) ++ slotsOf out ws := by
  rw [slotsOf,List.flatten_cons,openings_cat,labelsOf,List.map_append]
  rfl

private theorem across (live : w ≠ [])
    (nd : (slotsOf out (w::ws)).Nodup)
    (old : ∀ a b, (-a,b) ∈ openings out w ++ internal out w →
      Route f (node a) (node b) 1 [])
    (link : ∀ a b, (-a,b) ∈ seam out w ws.flatten →
      ∃ e ∈ hs, ((decode e.1 = a ∧ decode e.2 = b) ∨ (decode e.1 = b ∧ decode e.2 = a)) ∧
        Route f (node a) (node b) 1 [e])
    (tail : ∀ b ∈ slotsOf out ws, ∃ v, MarkedRoute f node decode hs out ws v u b y)
    (has : ws.flatten ≠ [])
    (mx : x ∈ labelsOf (openings out w)) :
    MarkedRoute f node decode hs out (w::ws) w u x y := by
  obtain ⟨left,right,bridge⟩ := first_bridge out live has
  obtain ⟨l,hl,path⟩ := in_row old mx left
  obtain ⟨e,good,ends,step⟩ := link _ _ bridge
  obtain ⟨v,r,hr,js,rest,clean,tags,_⟩ := tail _ right
  have avoid : e ∉ js := by
    intro m
    obtain ⟨_,m₁,m₂⟩ := tags _ m
    rw [slot_split] at nd
    apply (List.nodup_append.mp nd).2.2 _ left _ _ rfl
    rcases ends with ⟨a,_⟩|⟨_,a⟩
    · exact a ▸ m₁
    · exact a ▸ m₂
  refine ⟨l+1+r,by rw [List.flatten_cons,List.length_append];omega,
    e::js,.seq (.seq path step) rest,List.nodup_cons.mpr ⟨avoid,clean⟩,?_,by simp⟩
  intro j m
  rw [slot_split]
  rcases List.mem_cons.mp m with rfl|m
  · rcases ends with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      exact ⟨good,List.mem_append_left _ left,List.mem_append_right _ right⟩
    · rw [a,b]
      exact ⟨good,List.mem_append_right _ right,List.mem_append_left _ left⟩
  obtain ⟨valid,h₁,h₂⟩ := tags _ m
  exact ⟨valid,List.mem_append_right _ h₁,List.mem_append_right _ h₂⟩

private theorem from_slot (m : x ∈ slotsOf out ws) :
    ∃ w ∈ ws, x ∈ labelsOf (openings out w) := by
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,mi,t⟩ := List.mem_flatMap.mp hit
  obtain ⟨w,mw,iw⟩ := List.mem_flatten.mp mi
  exact ⟨w,mw,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨i,iw,t⟩)⟩

theorem in_block (live : ∀ w ∈ ws, w ≠ []) (nd : (slotsOf out ws).Nodup)
    (old : ∀ w ∈ ws, ∀ a b, (-a,b) ∈ openings out w ++ internal out w →
      Route f (node a) (node b) 1 [])
    (link : ∀ a b, (-a,b) ∈ bridges out ws →
      ∃ e ∈ hs, ((decode e.1 = a ∧ decode e.2 = b) ∨ (decode e.1 = b ∧ decode e.2 = a)) ∧
        Route f (node a) (node b) 1 [e])
    (mu : u ∈ ws) (mv : v ∈ ws)
    (mx : x ∈ labelsOf (openings out u)) (my : y ∈ labelsOf (openings out v)) :
    ∃ k < 2*ws.flatten.length, ∃ js : History, Route f (node x) (node y) k js ∧
      js.Nodup ∧ (∀ e ∈ js, e ∈ hs ∧ decode e.1 ∈ slotsOf out ws ∧ decode e.2 ∈ slotsOf out ws) ∧
      (js = [] → u = v) := by
  change MarkedRoute f node decode hs out ws u v x y
  induction ws generalizing u v x y with
  | nil => contradiction
  | cons w ws ih =>
    have tail := nd
    rw [slot_split] at tail
    have tailPath {x y : Int} {u v : Word} (mu : u ∈ ws) (mv : v ∈ ws)
        (mx : x ∈ labelsOf (openings out u)) (my : y ∈ labelsOf (openings out v)) :=
      ih (fun z m => live z (.tail _ m)) (List.nodup_append.mp tail).2.1
        (fun z m => old z (.tail _ m))
        (fun a b m => link a b (List.mem_append_right _ m)) mu mv mx my
    have crossing {z : Word} {a b : Int} (mz : z ∈ ws)
        (ma : a ∈ labelsOf (openings out w)) (mb : b ∈ labelsOf (openings out z)) :
        MarkedRoute f node decode hs out (w::ws) w z a b := by
      obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (live z (.tail _ mz))
      refine across (live _ (.head _)) nd (old _ (.head _))
        (fun i j e => link i j (List.mem_append_left _ e)) ?_
        (List.ne_nil_of_mem (List.mem_flatten.mpr ⟨z,mz,mi⟩)) ma
      intro c mc
      obtain ⟨r,mr,cr⟩ := from_slot mc
      exact ⟨r,tailPath mr mz cr mb⟩
    rcases List.mem_cons.mp mu with rfl|mu' <;> rcases List.mem_cons.mp mv with rfl|mv'
    · obtain ⟨k,le,path⟩ := in_row (old _ (.head _)) mx my
      exact ⟨k,by rw [List.flatten_cons,List.length_append];omega,[],path,.nil,
        by simp,fun _ => rfl⟩
    · exact crossing mv' mx my
    · exact backwards (crossing mu' my mx)
    obtain ⟨k,le,js,path,clean,tags,empty⟩ := tailPath mu' mv' mx my
    refine ⟨k,by rw [List.flatten_cons,List.length_append];omega,js,path,clean,?_,empty⟩
    intro e m
    obtain ⟨mem,h₁,h₂⟩ := tags _ m
    rw [slot_split]
    exact ⟨mem,List.mem_append_right _ h₁,List.mem_append_right _ h₂⟩

end Schedule
end BurntLimit.Rate
