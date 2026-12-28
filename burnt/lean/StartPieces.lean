import Rosters

/-!
Physical starting pieces after the scheduled splits and discarded blocks.
One cut is located inside a current piece in either orientation.
Opening it preserves the order of every letter, even for repeated labels.
-/

namespace BurntLimit.Payment
open Centers.Projection Batching Ledger Splices Tally

variable {src : Word} {h W : Nat} {free goal links kept base ds rem : Edges}
  {drop keep : Group}

private theorem locate {w : Word} {a b : Int} (m : (a,b) ∈ directed w) :
    ∃ u v, w = u ++ a::b::v := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil => contradiction
    | cons y w =>
      rcases List.mem_cons.mp m with e|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨[],w,rfl⟩
      · obtain ⟨u,v,z⟩ := ih m
        exact ⟨x::u,v,by rw [z]; rfl⟩

private theorem separate {ps : List Word} {e : Int × Int}
    (live : ∀ x ∈ ps, x ≠ []) (m : e ∈ ps.flatMap bonds) :
    ∃ qs : List Word, qs.flatten = ps.flatten ∧ (∀ x ∈ qs, x ≠ []) ∧
      (ps.flatMap bonds).Perm (qs.flatMap bonds ++ PhaseRows.both e) := by
  obtain ⟨w,mw,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨⟨a,b⟩,atPos,side⟩ := List.mem_flatMap.mp ((bonds_both w).mem_iff.mp hit)
  have cut : e = (a,b) ∨ e = Orientation.turn (a,b) := by
    simpa [PhaseRows.both,bond,Orientation.turn] using side
  obtain ⟨u,v,rfl⟩ := locate atPos
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mw
  refine ⟨l ++ (u ++ [a])::(b::v)::r, by simp, ?_, ?_⟩
  · intro x mx
    simp only [List.mem_append,List.mem_cons] at mx
    rcases mx with ml|rfl|rfl|mr
    · exact live _ (List.mem_append_left _ ml)
    · simp
    · simp
    · exact live _ (List.mem_append_right _ (.tail _ mr))
  · have join : Orientation.Motion [] ((u ++ [a])::(b::v)::r) [] [e]
        ((u ++ a::b::v)::r) := .join cut
    have eq := PhaseRows.conservation join
    rw [List.flatMap_append,List.flatMap_append,List.append_assoc]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      eq.append_left (l.flatMap bonds)

/-- Realise any requested submultiset of undirected cuts in the source.
The remaining inventory is stated in both directed orientations. -/
theorem start_pieces (inv : (bonds src).Perm (both ds ++ rem)) :
    ∃ before : List Word, before.flatten = src ∧ (∀ x ∈ before, x ≠ []) ∧
      (before.flatMap bonds).Perm rem := by
  induction ds generalizing rem with
  | nil =>
    change (bonds src).Perm rem at inv
    by_cases empty : src = []
    · subst src
      exact ⟨[],rfl,by simp,inv⟩
    · exact ⟨[src],by simp,by simpa using empty,by simpa using inv⟩
  | cons e ds ih =>
    change (bonds src).Perm (PhaseRows.both e ++ both ds ++ rem) at inv
    have order : (bonds src).Perm (both ds ++ (rem ++ PhaseRows.both e)) := by
      rw [List.append_assoc] at inv
      rw [← List.append_assoc]
      exact inv.trans List.perm_append_comm
    obtain ⟨ps,srcEq,live,eq⟩ := ih order
    have hit := eq.mem_iff.mpr (List.mem_append_right rem
      (show e ∈ PhaseRows.both e from .head _))
    obtain ⟨qs,flat,ne,split⟩ := separate live hit
    exact ⟨qs,flat.trans srcEq,ne,(List.perm_append_right_iff _).mp (split.symm.trans eq)⟩

private theorem discarded_cuts (out : Int → Int) (drop : Group) :
    both (openCuts out drop.flatten) = openings out drop.flatten.flatten := by
  rw [both,openCuts,List.flatMap_map]
  rfl

/-- Cut discarded openings and lane splits, leaving every surviving
opening inside the starting pieces. No turn or shuffle is needed yet. -/
theorem Lane.layout (p : Lane free goal links h W)
    (inv : (bonds src).Perm (base ++ both kept ++ both free))
    (partition : (drop ++ keep).flatten.flatten.Perm (p.paths ++ p.cycles).flatten.flatten) :
    ∃ l : Layout src p.out p.splits drop, l.after = l.before ∧
      (l.before.flatMap bonds).Perm (base ++ both kept ++ openings p.out keep.flatten.flatten) := by
  have cuts := openings_perm (out := p.out) partition
  rw [List.flatten_append,List.flatten_append,openings_cat] at cuts
  have inventory : (bonds src).Perm
      (both (p.splits ++ openCuts p.out drop.flatten) ++
        (base ++ both kept ++ openings p.out keep.flatten.flatten)) := by
    rw [both_append,discarded_cuts]
    apply List.perm_iff_count.mpr
    intro x
    have a := List.perm_iff_count.mp inv x
    have b := List.perm_iff_count.mp p.cuts x
    have c := List.perm_iff_count.mp cuts x
    simp only [List.count_append] at a b c ⊢
    omega
  obtain ⟨ps,flat,ne,stock⟩ := start_pieces inventory
  have cover : (ps.flatMap bonds ++ both p.splits ++ openings p.out drop.flatten.flatten).Perm
      (bonds src) := by
    rw [both_append,discarded_cuts] at inventory
    rw [List.append_assoc]
    exact ((stock.append_right _).trans List.perm_append_comm).trans inventory.symm
  exact ⟨⟨ps,ps,flat,ne,cover,.refl _⟩,rfl,stock⟩

end BurntLimit.Payment
