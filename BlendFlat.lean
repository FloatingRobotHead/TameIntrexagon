module
public import ClipBlend
public import FlatTools

/-!
# The clipped joining strip lies in finitely many planes

Each cut is one of three scalar affine expressions. Fixing those choices
for the two cut coordinates puts the entire corresponding piece of the
strip in a single affine plane, allowing degeneracies.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set
noncomputable section

private theorem plane_range (X Y Z : R3) :
    FlatCover (range (fun p : ℝ × ℝ => X + p.1 • Y + p.2 • Z)) 2 := by
  classical
  let F : Finset R3 := {Y,Z}
  let L := Submodule.span ℝ (F : Set R3)
  refine ⟨{AffineSubspace.mk' X L},finite_singleton _,?_,?_⟩
  · rintro _ rfl
    rw [AffineSubspace.direction_mk']
    apply (finrank_span_finset_le_card (R := ℝ) F).trans
    simpa using Finset.card_insert_le Y ({Z} : Finset R3)
  rintro _ ⟨p,rfl⟩
  refine ⟨_,mem_singleton _,AffineSubspace.mem_mk'.mpr ?_⟩
  change X + p.1 • Y + p.2 • Z - X ∈ L
  rw [add_assoc,add_sub_cancel_left]
  exact L.add_mem (L.smul_mem _ (Submodule.subset_span (by simp [F])))
    (L.smul_mem _ (Submodule.subset_span (by simp [F])))

private def coeff (a b : ℝ) : Option Bool → ℝ × ℝ × ℝ
  | none => (a,0,b)
  | some false => (0,-1,0)
  | some true => (0,1,0)

private theorem cut_coeff (t w a b : ℝ) :
    ∃ i, cut t (a + b*w) =
      (coeff a b i).1 + t * (coeff a b i).2.1 + w * (coeff a b i).2.2 := by
  unfold cut
  rcases max_choice (-t) (min (a+b*w) t) with h|h
  · exact ⟨some false,by simp [h,coeff]⟩
  rw [h]
  rcases min_choice (a+b*w) t with h'|h'
  · exact ⟨none,by rw [h']; simp [coeff,mul_comm]⟩
  exact ⟨some true,by simp [h',coeff]⟩

theorem joinMap_flat (δ : ℝ) (C D A B P Q : R3) (a b c d : ℝ) :
    FlatCover (range (fun p : ℝ × ℝ =>
      joinMap δ C D A B P Q p.1 (a + b * p.2) (c + d * p.2))) 2 := by
  let r := fun i : Option Bool × Option Bool => coeff a b i.1
  let s := fun i : Option Bool × Option Bool => coeff c d i.2
  let X := fun i => C + δ • (a • A + (r i).1 • (B-A) + c • P + (s i).1 • (Q-P))
  let Y := fun i => D - C + δ • ((r i).2.1 • (B-A) + (s i).2.1 • (Q-P))
  let Z := fun i => δ • (b • A + (r i).2.2 • (B-A) + d • P + (s i).2.2 • (Q-P))
  apply (flatCover_iUnion (fun i => plane_range (X i) (Y i) (Z i))).mono
  rintro _ ⟨⟨t,w⟩,rfl⟩
  obtain ⟨i,hi⟩ := cut_coeff t w a b
  obtain ⟨j,hj⟩ := cut_coeff t w c d
  refine mem_iUnion.mpr ⟨(i,j),(t,w),?_⟩
  simp only [X,Y,Z,r,s,joinMap,blend,hi,hj]
  module

end
end WeakSakuma.Position
end
