import rate.Realization

/-!
One reply table for all draws. A real bond reads only the subround of
its own row, and a good seam has a fixed partner independent of the draw.
The coin for a first entrance is indexed by the physical seam itself.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan
open scoped Classical

variable {h L k r : Nat} {es : Links} {a b c : Slot} {e f : Int × Int}

private theorem port_of_join (m : e ∈ es) (p : Joins e a b) :
    a ∈ (ports es).map decode := by
  induction es with
  | nil => contradiction
  | cons x es ih =>
    rcases List.mem_cons.mp m with rfl | m
    · rcases p with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact .head _
      · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (ih m))

private theorem seam_unique (nd : (ports es).Nodup)
    (m : e ∈ es) (p : Joins e a b) (u : f ∈ es) (q : Joins f a c) :
    e = f ∧ b = c := by
  induction es with
  | nil => contradiction
  | cons x es ih =>
    obtain ⟨i,j⟩ := x
    have d : ((ports ((i,j)::es)).map decode).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne eq => ne (decode_eq eq)))
    simp only [ports,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at d
    rcases List.mem_cons.mp m with rfl | m <;> rcases List.mem_cons.mp u with rfl | u
    · unfold Joins at p q
      grind
    · have off := port_of_join u q
      rcases p with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact (d.1.2 off).elim
      · exact (d.2.1 off).elim
    · have off := port_of_join m p
      rcases q with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact (d.1.2 off).elim
      · exact (d.2.1 off).elim
    · simp only [ports,List.nodup_cons] at nd
      exact ih nd.2.2 m u

private theorem index_edge (k : Nat) (m : e ∈ es) :
    k + es.idxOf e ∈ ids k es.length ∧ edge k es (k + es.idxOf e) = e := by
  have lt := List.idxOf_lt_length_iff.mpr m
  refine ⟨List.mem_range'_1.mpr ⟨by omega,by omega⟩,?_⟩
  rw [edge,Nat.add_sub_cancel_left]
  induction es with
  | nil => contradiction
  | cons x es ih =>
    by_cases eq : x = e
    · subst x
      simp
    · have rest := (List.mem_cons.mp m).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,show (x == e) = false by simpa using eq] using
        ih rest (List.idxOf_lt_length_iff.mpr rest)

theorem replies (D : Data h L k r) (owner : Nat → Option Nat)
    (R : ∀ v, v ∈ draw D.ws → Nat → Pairing)
    (ports : (Scan.ports D.good).Nodup)
    (free : ∀ v m t a b, (R v m t).bond a b → a ∉ (Scan.ports D.good).map decode)
    (locality : ∀ v m w u t a b c, (R v m t).bond a b → (R w u t).bond a c →
      (owner a.1).map v = (owner a.1).map w → b = c)
    (eligible : ∀ e ∈ D.good, ∀ a b, Joins e a b → ∀ j, owner b.1 = some j →
      owner a.1 ≠ some j → e ∈ D.eligible) :
    ∃ S : Signals, S.owner = owner ∧
      (∀ v m t a b, (R v m t).bond a b →
        ∃ q, S.reply t a ((S.owner a.1).map v) = some (turn b,q)) ∧
      (∀ v : State, ∀ t, ∀ e ∈ D.good, ∀ a b, Joins e a b →
        ∃ q, S.reply t a ((S.owner a.1).map v) = some (turn b,q) ∧
          ∀ j, S.owner b.1 = some j → S.owner a.1 ≠ some j →
            q ∈ ids k D.eligible.length ∧ Freezing.edge k D.eligible q = e) := by
  let answer (t : Nat) (x : Slot) (read : Option Nat) (z : Slot × Nat) :=
    (∃ v m y, (R v m t).bond x y ∧ (owner x.1).map v = read ∧ z = (turn y,0)) ∨
    (∃ e ∈ D.good, ∃ y, Joins e x y ∧ z = (turn y,k + D.eligible.idxOf e))
  have unique {t x read z z'} (p : answer t x read z) (p' : answer t x read z') : z = z' := by
    rcases p with ⟨v,m,y,hit,h,rfl⟩ | ⟨e,me,y,side,rfl⟩ <;>
      rcases p' with ⟨w,u,b,hit',h',rfl⟩ | ⟨f,mf,b,side',rfl⟩
    · rw [locality v m w u t x y b hit hit' (h.trans h'.symm)]
    · exact (free _ _ _ _ _ hit (port_of_join mf side')).elim
    · exact (free _ _ _ _ _ hit' (port_of_join me side)).elim
    · obtain ⟨rfl,rfl⟩ := seam_unique ports me side mf side'
      rfl
  let reply (t : Nat) (x : Slot) (read : Option Nat) :=
    if ex : ∃ z, answer t x read z then some ex.choose else none
  have respond {t x read z} (p : answer t x read z) : reply t x read = some z := by
    have ex : ∃ z, answer t x read z := ⟨z,p⟩
    exact (dif_pos ex).trans (congrArg some (unique ex.choose_spec p))
  refine ⟨⟨owner,reply⟩,rfl,?_,?_⟩
  · intro v m t a b hit
    exact ⟨0,respond (.inl ⟨v,m,b,hit,rfl,rfl⟩)⟩
  intro v t e me a b side
  exact ⟨_,respond (.inr ⟨e,me,b,side,rfl⟩),
    fun j own fresh => index_edge k (eligible e me a b side j own fresh)⟩

end BurntLimit.Rate.Freezing
