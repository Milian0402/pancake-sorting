import Pancakes.Locate
namespace Pancakes
open List Tok
variable {n a b i j k w z B x y : Nat} {p q r : Row} {P : Guard}
    {f : Env} {t : Tok} {ts us vs : View} {e : Edges}

/-- Look at one free end after assembling the known paths in a simulated order.
The actual input stays put. An answer can name an exposed endpoint of a
different path or split any gap in the input. -/
def choices (ts : View) (e : Edges) (z x : Nat) (us : View) : List State :=
  (ports us).map (fun d => State.mk ts ((x,d)::e) z) ++
  (positions ts).flatMap (fun (l,r) => fresh l r e z x)

theorem askSound {cmd last : List Nat}
    (s : small ts z) (o : old e z)
    (ex : execute e ts cmd = some (run x b :: us,k))
    (hx : x ∈ ports ts) (xz : x < z)
    (ends : onlyGaps us → closing B ts ((x,b)::e) last)
    (ok : ∀ t ∈ choices ts e z x us, Covered B t) :
    Covered B ⟨ts,e,z⟩ := by
  intro n f p w he fit pm ih
  change Fits n f anyVal ts p w at fit
  rcases locate fit (Near n (f x)) with avoid|⟨l,r,u,v,t,i,j,k',eq,ep,ew,hl,st,⟨y,mem,ad⟩,hr⟩
  · obtain ⟨q',g',hq'⟩ := execSound cmd he avoid ex
    obtain ⟨u',v',hv',chain',other'⟩ := hq'.runcons
    have pq' := g'.perm.symm.trans pm
    rw [hv'] at pq'
    rcases complete chain' pq' with ⟨empty,edge,_⟩|⟨y,ymem,ad⟩
    · have hh := other'.only empty
      exact closingSound (ends hh.1) (Holds.add he edge) fit hh.2 pm ih
    · obtain ⟨h1,h2,dis⟩ := nodup_append.mp (pq'.nodup_iff.mpr nodup_range)
      have nv : f x ∉ v' := fun hm => dis _ chain'.left _ hm rfl
      obtain ⟨a,ma,ea⟩ := other'.neighbor ymem ad h2
        (rangeOf pq' (by intro i hi; simp [hi])) (mem_range.mp (pq'.subset (mem_append_left _ chain'.left))) nv
      have m : State.mk ts ((x,a)::e) z ∈ choices ts e z x us :=
        mem_append_left _ (mem_map.mpr ⟨a,ma,rfl⟩)
      exact ok _ m n f p w (Holds.add he (by rw [ea];exact ad)) fit pm ih
  · subst ts; subst p; subst w
    exact freshSound he hl hr st s o pm ih hx xz mem ad (fun t ht =>
        ok t (mem_append_right _ (mem_flatMap.mpr ⟨(l,r),position l r,ht⟩)))
end Pancakes
