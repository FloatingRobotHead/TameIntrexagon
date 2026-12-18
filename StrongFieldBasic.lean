module

public import StrongField
public import ReflectMix

@[expose] public section

/-!
# Scaling a physical displacement and the four height corrections

The affine evaluation is linear in the vertex data. Thus multiplying
the displacement by a cutoff is the same as multiplying all four
height corrections and the extra ray displacement by that cutoff.
-/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split Lift
noncomputable section
variable {K : Knot} (D : ConeTest K)

private theorem correction_scaled (v : FourPoints) (p : ℝ) (q : Model.Point)
    (n : Space) (r : Corrections) (a : ℝ) :
    evalFrame (correctedFrame n (fun i x => a * r i x) v) p q - evalFrame v p q =
      a • (evalFrame (correctedFrame n r v) p q - evalFrame v p q) := by
  simp only [evalFrame_apply,frameMap_apply,correctedFrame]
  module

theorem shiftFrame_scaled (n : Space) (r : Corrections) (a : ℝ) (i : Bool)
    (x : FrameBase D.τ) (s : ℝ) :
    D.shiftFrame n (fun j y => a * r j y) i x s = a • D.shiftFrame n r i x s :=
  correction_scaled _ _ _ n r a

theorem boundField (F : Field) (cf : ∀ i, Continuous (F i)) :
    ∃ M : ℝ, 0 < M ∧ ∃ H : Field, (∀ i, Continuous (H i)) ∧ (∀ i z, ‖H i z‖ ≤ M) ∧
      ∀ i (x : FrameBase D.τ), ∀ s ∈ Icc 0 (lastStation K), H i (vertices K D.w x,s) = F i (vertices K D.w x,s) := by
  let A := (range (vertices K (τ := D.τ) D.w)) ×ˢ Icc 0 (lastStation K)
  have ca : IsCompact A := (isCompact_range (vertices_continuous K D.w)).prod isCompact_Icc
  choose R pos bound using fun i => (ca.image (cf i)).isBounded.exists_pos_norm_le
  let M := max (R false) (R true)
  have hm : 0 < M := (pos false).trans_le (le_max_left _ _)
  have br (i : Bool) : R i ≤ M := by
    cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  let f (i : Bool) (x : FrameBase D.τ) (s : ℝ) := F i (vertices K D.w x,s)
  have cont (i) : Continuous (f i).uncurry :=
    (cf i).comp (((vertices_continuous K D.w).comp continuous_fst).prodMk continuous_snd)
  refine ⟨M,hm,D.physicalField f ?_ cont hm ?_⟩
  · intro i d u
    funext s
    simp only [f,vertices_seam]
  intro i x s hs
  exact (bound i _ (mem_image_of_mem _ (show (vertices K D.w x,s) ∈ A from
    ⟨mem_range_self _,hs⟩))).trans (br i)

def mixField (α : FourPoints → ℝ) (G H : Field) (e : ℝ) : Field :=
  fun i v => α v.1 • (e • H i v - G i v)

theorem mixField_hits {n : Space} {r : Corrections} {G H F : Field}
    (eg : ∀ i (x : FrameBase D.τ), ∀ s ∈ Icc 0 (lastStation K), G i (vertices K D.w x,s) = D.shiftFrame n r i x s)
    (eh : ∀ i (x : FrameBase D.τ), ∀ s ∈ Icc 0 (lastStation K), H i (vertices K D.w x,s) = F i (vertices K D.w x,s))
    (α : FourPoints → ℝ) (e : ℝ) (z : TestPoint D.τ) (hit : z ∈ D.shifted (mixField α G H e) 1) :
    D.AdjustedHits n (fun i y => α (vertices K D.w z.1) * r i y) F (α (vertices K D.w z.1)*e) z := by
  have eq (i : Bool) (s : ℝ) (hs : s ∈ Icc 0 (lastStation K)) :
      D.moved (mixField α G H e) 1 i z.1 s =
        D.adjustedRay n (fun j y => α (vertices K D.w z.1) * r j y) i z.1 s -
          (α (vertices K D.w z.1)*e) • F i (vertices K D.w z.1,s) := by
    unfold moved adjustedRay mixField
    rw [one_smul,eg _ _ _ hs,eh _ _ _ hs,D.shiftFrame_scaled,smul_sub,mul_smul]
    abel
  obtain ⟨_,_,_,hr,hb,red,blue,_⟩ := hit
  exact ⟨(eq false _ hr).symm.trans red,(eq true _ hb).symm.trans blue⟩

end
end Tame.Ray.Box.ConeTest
