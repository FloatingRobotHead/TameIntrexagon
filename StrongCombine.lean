module

public import StrongPatchDef

@[expose] public section

/-!
# Combining finitely many local obstructions

Disjoint compact sets admit pairwise disjoint open neighborhoods.
Construct the individual fields inside these neighborhoods and sum
them. At any frame in the union only the corresponding summand can
contribute, so the bound and both station equations are unchanged.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
open scoped Function
noncomputable section
variable {K : Knot} (D : ConeTest K) {ι : Type*} [Finite ι]

theorem Removed.disjoint_union (Z : ι → Set FourPoints)
    (rem : ∀ i, D.Removed (Z i)) (dis : Pairwise (Disjoint on Z)) :
    D.Removed (⋃ i, Z i) := by
  classical
  letI := Fintype.ofFinite ι
  refine ⟨isCompact_iUnion (fun i => (rem i).compact),?_,?_,?_⟩
  · apply Subset.antisymm _ (inter_subset_inter_right _ interior_subset)
    rintro x ⟨hx,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have m : x ∈ D.B ∩ interior (Z i) := by rw [← (rem i).clopen]; exact ⟨hx,hi⟩
    exact ⟨hx,interior_mono (subset_iUnion Z i) m.2⟩
  · rintro Q hQ C sub conn ⟨x,hx,hb,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    apply disjoint_left.mpr
    rintro y hy ⟨hyb,hyout⟩
    exact disjoint_left.mp ((rem i).saturated Q hQ C sub conn ⟨x,hx,hb,hi⟩) hy
      ⟨hyb, fun m => hyout (subset_iUnion Z i m)⟩
  choose F cf bound off avoids using fun i => (rem i).remove
  let G : Field := fun b y => ∑ i, F i b y
  have same (i : ι) (b : Bool) (v : FourPoints) (mem : v ∈ Z i) (s : ℝ) :
      G b (v,s) = F i b (v,s) :=
    Fintype.sum_eq_single i (fun j ne => off j b v (disjoint_left.mp (dis ne.symm) mem) s)
  have zero (b : Bool) (v : FourPoints) (out : v ∉ ⋃ i, Z i) (s : ℝ) : G b (v,s) = 0 :=
    Finset.sum_eq_zero fun i _ => off i b v (fun mem => out (subset_iUnion Z i mem)) s
  refine ⟨G,fun b => continuous_finsetSum _ fun i _ => cf i b,?_,zero,?_⟩
  · intro b v s hs
    by_cases mem : v ∈ ⋃ i, Z i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      rw [same i b v hi]
      exact bound i b v s hs
    rw [zero _ _ mem,norm_zero]
    exact (half_pos D.he).le
  intro z hit mem
  obtain ⟨i,hi⟩ := mem_iUnion.mp mem
  apply avoids i z _ hi
  obtain ⟨lev,gap,sep,hr,hs,red,blue,prog⟩ := hit
  unfold moved at red blue
  rw [same i _ _ hi] at red blue
  exact ⟨lev,gap,sep,hr,hs,red,blue,prog⟩

theorem Removed.combine (C : ι → Set FourPoints) (cc : ∀ i, IsCompact (C i))
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (loc : ∀ i, ∀ U : Set FourPoints, IsOpen U → C i ⊆ U →
      ∃ Z, D.Removed Z ∧ C i ⊆ interior Z ∧ Z ⊆ U) :
    ∃ Z, D.Removed Z ∧ ∀ i, C i ⊆ interior Z := by
  have nh : Pairwise (Disjoint on (fun i => 𝓝ˢ (C i))) :=
    fun i j h => disjoint_nhdsSet_nhdsSet (cc i).isClosed (cc j).isClosed (dis h)
  obtain ⟨U,good,sep⟩ := nh.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (C i))
  choose Z rem inside sub using fun i => loc i (U i) (good i).1 (good i).2
  have separated : Pairwise (Disjoint on Z) := fun i j h => (sep h).mono (sub i) (sub j)
  exact ⟨_,Removed.disjoint_union D Z rem separated,
    fun i => (inside i).trans (interior_mono (subset_iUnion Z i))⟩

end
end Tame.Ray.Box.ConeTest
