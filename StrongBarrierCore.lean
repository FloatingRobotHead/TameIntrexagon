module

public import StrongBarrierDef
public import ConeTags

@[expose] public section

/-!
# Adding a fixed field on a single slice

A cutoff on time and the four physical vertices is supported where
the last scalar equation fixes the selected time. A solution there
would be a solution of the excluded test. Consequently the added
term vanishes at every solution, even before passing to a limit.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {D : ConeTest K} {f : Schedule D.τ}
    {L : Time → PairLevel} {t : Time} {Z : Set FourPoints}

theorem replaceField {B : ConeTest K} {z : TestPoint B.τ} {F G : Field}
    (h : z ∈ B.shifted F 1)
    (eq : ∀ i r, F i (vertices K B.w z.1,r) = G i (vertices K B.w z.1,r)) :
    z ∈ B.shifted G 1 := by
  simpa only [shifted,mem_setOf_eq,moved,eq] using h

theorem Barrier.cutoff (bar : Barrier D f L t Z)
    (Q : StageFrame → ℝ) (G : ℕ → FrameField D.τ)
    (lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t,v) : StageFrame), Q y = y.1.val - t.val ∧
        ∀ j i x r, vertices K D.w x = y.2 → G j i ((y.1,x),r) = 0) :
    ∃ g : C(StageFrame,ℝ), (∀ p, g p ∈ Icc (0:ℝ) 1) ∧ (∀ v ∈ Z, g (t,v) = 1) ∧
      ∀ u x, g (u,vertices K D.w x) ≠ 0 → Q (u,vertices K D.w x) = 0 →
        u = t ∧ ∀ j i r, G j i ((u,x),r) = 0 := by
  let S := {y : StageFrame | Q y = y.1.val - t.val ∧
        ∀ j i x r, vertices K D.w x = y.2 → G j i ((y.1,x),r) = 0}
  have incl : ({t} ×ˢ Z : Set StageFrame) ⊆ interior S := by
    rintro ⟨u,v⟩ ⟨(rfl : u = t),hv⟩
    exact mem_interior_iff_mem_nhds.mpr (lock v hv)
  obtain ⟨g,off,on,bd⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := S)).isClosed_compl (isClosed_singleton.prod bar.compact.isClosed)
    (disjoint_left.mpr fun _ h k => h (incl k))
  refine ⟨g,bd,fun v hv => on ⟨rfl,hv⟩,?_⟩
  intro u x ne eq
  have h : (u,vertices K D.w x) ∈ S :=
    interior_subset (by_contra fun bad => ne (off bad))
  exact ⟨Subtype.ext (sub_eq_zero.mp (h.1.symm.trans eq)),fun j i r => h.2 j i x r rfl⟩

end
end Tame.Ray.Box.ConeTest
