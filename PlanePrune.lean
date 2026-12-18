module

public import PlaneLeaf
public import PlaneContract

@[expose] public section

/-! A terminal piece attaches to the rest through a single connected
neighbor. Removing it therefore leaves a connected union. -/
namespace Tame.PlaneEngulf
open Set
local notation "P" => (ℝ × ℝ)

private theorem connected_removal {L R N : Set P} (cl : IsClosed L) (cr : IsClosed R)
    (conn : IsConnected (L ∪ R)) (cn : IsConnected N)
    (sub : N ⊆ R) (touch : L ∩ R ⊆ N) : IsConnected R := by
  refine ⟨cn.nonempty.mono sub,isPreconnected_closed_iff.mpr ?_⟩
  intro C D cc cd cover hit hit'
  by_contra bad
  have step (X Y : Set P) (cx : IsClosed X) (cy : IsClosed Y) (cov : R ⊆ X ∪ Y)
      (hx : (R ∩ X).Nonempty) (hy : (R ∩ Y).Nonempty) (none : ¬(R ∩ (X ∩ Y)).Nonempty) :
      (N ∩ X).Nonempty := by
    have all : L ∪ R ⊆ (R ∩ X) ∪ (L ∪ Y) := by
      rintro x (h|h)
      · exact Or.inr (Or.inl h)
      exact (cov h).elim (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr (Or.inr e))
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    obtain ⟨z,_,⟨zr,zx⟩,zl|zy⟩ := isPreconnected_closed_iff.mp conn.2
      _ _ (cr.inter cx) (cl.union cy) all ⟨x,Or.inr hx.1,hx⟩ ⟨y,Or.inr hy.1,Or.inr hy.2⟩
    · exact ⟨z,touch ⟨zl,zr⟩,zx⟩
    exact (none ⟨z,zr,zx,zy⟩).elim
  have hc := step C D cc cd cover hit hit' bad
  have hd := step D C cd cc (by rwa [union_comm]) hit' hit (by rwa [inter_comm D])
  obtain ⟨x,hx,h⟩ := isPreconnected_closed_iff.mp cn.2 _ _ cc cd (sub.trans cover) hc hd
  exact bad ⟨x,sub hx,h⟩

def region (s : Finset (Set P)) := ⋃ i ∈ s, i

variable {s t : Finset (Set P)} {L : Set P}
open scoped Classical

theorem cover (h : L ∈ t) : region t = L ∪ region (t.erase L) := by
  unfold region
  ext x
  simp only [mem_iUnion,mem_union,Finset.mem_erase]
  constructor
  · rintro ⟨N,hn,hx⟩
    by_cases e : N = L
    · exact Or.inl (e ▸ hx)
    exact Or.inr ⟨N,⟨e,hn⟩,hx⟩
  rintro (hx|⟨N,⟨_,hn⟩,hx⟩)
  · exact ⟨L,h,hx⟩
  exact ⟨N,hn,hx⟩

theorem neighbor (cp : ∀ i ∈ t, IsCompact i) (ne : ∀ i ∈ t, i.Nonempty)
    (conn : IsConnected (region t)) (hl : L ∈ t) (other : (t.erase L).Nonempty) :
    ∃ N ∈ t.erase L, (N ∩ L).Nonempty := by
  have cr : IsClosed (region (t.erase L)) :=
    ((t.erase L).isCompact_biUnion (f := id) (fun i hi => cp i (Finset.mem_of_mem_erase hi))).isClosed
  rw [cover hl] at conn
  obtain ⟨N,hn⟩ := other
  obtain ⟨x,hx⟩ := ne N (Finset.mem_of_mem_erase hn)
  have rx : x ∈ region (t.erase L) := mem_iUnion₂.mpr ⟨N,hn,hx⟩
  obtain ⟨y,hy⟩ := ne L hl
  obtain ⟨z,_,hz,rz⟩ := isPreconnected_closed_iff.mp conn.2 _ _ (cp L hl).isClosed cr
    (Subset.refl _) ⟨y,Or.inl hy,hy⟩ ⟨x,Or.inr rx,rx⟩
  obtain ⟨M,hm,mz⟩ := mem_iUnion₂.mp rz
  exact ⟨M,hm,z,mz,hz⟩

theorem prune (cp : ∀ i ∈ s, IsCompact i) (conn : ∀ i ∈ s, IsConnected i)
    (no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k)
    (ext : IsPathConnected (region s)ᶜ) (sub : t ⊆ s) (ct : IsConnected (region t))
    {r : Set P} (hr : r ∈ t) (other : (t.erase r).Nonempty) :
    ∃ L ∈ t, L ≠ r ∧ ∃ N ∈ t.erase L, (L ∩ N).Nonempty ∧
      IsConnected (region (t.erase L)) ∧ L ∩ region (t.erase L) ⊆ N ∧
      Disjoint L (region ((t.erase L).erase N)) := by
  have c (i) (hi : i ∈ t) := cp i (sub hi)
  have n (i) (hi : i ∈ t) := (conn i (sub hi)).nonempty
  obtain ⟨J,hj,adj⟩ := neighbor c n ct hr other
  obtain ⟨jr,jt⟩ := Finset.mem_erase.mp hj
  obtain ⟨L,hl,lr,leaf⟩ := plane_other_leaf id cp conn no3
    (fun a ha b hb => ext.joinedIn a ha b hb) sub hr jt jr adj
  obtain ⟨N,hn,h⟩ := neighbor c n ct hl ⟨r,Finset.mem_erase.mpr ⟨lr.symm,hr⟩⟩
  have edge : (L ∩ N).Nonempty := by rwa [inter_comm]
  obtain ⟨nl,nt⟩ := Finset.mem_erase.mp hn
  have same {M : Set P} (hm : M ∈ t.erase L) (touch : (L ∩ M).Nonempty) : M = N :=
    leaf _ (Finset.mem_of_mem_erase hm) _ nt (Finset.mem_erase.mp hm).1.symm nl.symm touch edge
  have hit : L ∩ region (t.erase L) ⊆ N := by
    rintro x ⟨xl,xr⟩
    obtain ⟨M,hm,xm⟩ := mem_iUnion₂.mp xr
    exact same hm ⟨x,xl,xm⟩ ▸ xm
  refine ⟨L,hl,lr,N,hn,edge,?_,hit,?_⟩
  · have cr : IsClosed (region (t.erase L)) :=
      ((t.erase L).isCompact_biUnion (f := id) (fun i hi => c i (Finset.mem_of_mem_erase hi))).isClosed
    exact connected_removal (c L hl).isClosed cr ((cover hl) ▸ ct) (conn N (sub nt))
      (fun _ hx => mem_iUnion₂.mpr ⟨N,hn,hx⟩) hit
  refine disjoint_left.mpr ?_
  intro x xl xr
  obtain ⟨M,hm,xm⟩ := mem_iUnion₂.mp xr
  obtain ⟨mn,mt⟩ := Finset.mem_erase.mp hm
  exact mn (same mt ⟨x,xl,xm⟩)

end Tame.PlaneEngulf
