import Boxes
import AnyTiles

/-!
Physical batches in a dense set of bin records, for arbitrary arity.
Rows may have different orientations. Distinctness here is of ordered
lists of rows, not of their eventual destination words.
-/
namespace BurntLimit.Boxes
open Centers.Projection Batching Tiles

theorem choose_packets {κ D k a τ : Nat} {π : Word}
    (hk : 0 < k) (ha : 0 < a) (ht : 0 < τ)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (face : Nat → Direction) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (rows : List Nat) (nd : rows.Nodup)
    (ready : ∀ x ∈ rows, Ready k π out w d pieces rank (face x) x)
    (pos : 0 < D) (kn : 0 < κ) (large : threshold (k*a) k (2^k*D) ≤ κ)
    (many : κ^k ≤ D*(support κ k τ rows (fun x j => bin (rank x j))).length) :
    let N := (k+1)*3^(2*k)
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ rows ∧
      ∃ q, q ≤ 2*N ∧ Packet k out w src ys q := by
  have ne : rows ≠ [] := by
    intro e
    have nonempty : 0 < (support κ k τ rows (fun x j => bin (rank x j))).length :=
      Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos kn) many)
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos nonempty)
    have h := (List.mem_filter.mp m).2
    have b : 2^k*τ ≤ (bucket k rows (fun x j => bin (rank x j)) r).length :=
      of_decide_eq_true h
    have p : 0 < 2^k*τ := Nat.mul_pos (Nat.pow_pos (by decide)) ht
    simp [e,bucket] at b
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨_,⟨q,run,e⟩,_⟩ := ready x hx
  have valid := run.perm.symm
  rw [display_names,e] at valid
  simp only [order,columns,List.length_map,List.length_reverse,List.length_range] at valid
  obtain ⟨p,hp⟩ := general_pattern valid
  obtain ⟨bs,distinct,num,ok⟩ := dense_packets p hk ha out w d pieces src seen rank face bin
    ordered rows nd ready pos kn large many
  dsimp only
  refine ⟨bs,distinct,num,?_⟩
  intro ys my
  obtain ⟨size,nd',sub,packet⟩ := ok ys my
  exact ⟨size,nd',sub,_,hp,packet⟩

theorem dense_batches {κ D k a τ : Nat} {π : Word}
    (hk : 0 < k) (ha : 0 < a) (ht : 0 < τ)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (face : Nat → Direction) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (rows : List Nat) (nd : rows.Nodup)
    (ready : ∀ x ∈ rows, Ready k π out w d pieces rank (face x) x)
    (pos : 0 < D) (kn : 0 < κ) (large : threshold (k*a) k (2^k*D) ≤ κ)
    (many : κ^k ≤ D*(support κ k τ rows (fun x j => bin (rank x j))).length) :
    let N := (k+1)*3^(2*k)
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ rows ∧
      ∃ (dst : Word) (t : Nat) (damage extra : Ledger.Edges),
        Path src dst ((ys.map w).flatten.length + t) ∧ t ≤ 4*N ∧ damage.length ≤ 8*N ∧
        (bonds dst ++ (ys.map w).flatMap (openings out) ++ damage).Perm
          (bonds src ++ (ys.map w).flatMap (internal out) ++ extra) := by
  obtain ⟨bs,distinct,num,ok⟩ := choose_packets hk ha ht out w d pieces src seen rank face bin
    ordered rows nd ready pos kn large many
  refine ⟨bs,distinct,num,?_⟩
  intro ys my
  obtain ⟨size,nd',sub,q,hp,packet⟩ := ok ys my
  obtain ⟨us,vis,program⟩ := packet.program
  obtain ⟨dst,t,damage,extra,path,cost,lost,balance⟩ := program.execute vis
  exact ⟨size,nd',sub,dst,t,damage,extra,path,by omega,by omega,balance⟩

end BurntLimit.Boxes
