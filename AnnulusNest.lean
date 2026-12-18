module

public import AnnulusShell
public import CylinderTubePatch
public import PlaneBlock

@[expose] public section

/-! A pair of simultaneously straightened planar annuli gives a shell
between any two corresponding products with nested intervals. -/
namespace Tame.Cylinder
open Set Topology Real
noncomputable section
local notation "P" => (ℝ × ℝ)

theorem ChartPatches.post {s : Base → Space} (ps : ChartPatches s)
    (H : Space ≃ₜ Space) (ph : PreservesRound H) : ChartPatches (H ∘ s) := by
  intro V op ne sub
  have le : H ⁻¹' V ⊆ s '' strip := by
    intro x hx
    obtain ⟨y,hy,e⟩ := sub hx
    exact ⟨y,hy,H.injective e⟩
  obtain ⟨W,A,ow,nw,sw,a,wa⟩ := ps _ (op.preimage H.continuous) (ne.preimage H.surjective) le
  refine ⟨H '' W,H.symm.trans A,H.isOpenMap _ ow,nw.image H,image_subset_iff.mpr sw,
    ph.symm.comp a,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simp only [Function.comp_apply,Homeomorph.trans_apply,H.symm_apply_apply,wa x hx]

def planeSlab (C : Set P) (I : Set ℝ) : Set Space := coord ⁻¹' (C ×ˢ I)

theorem block_slab (f : P ≃ₜ P) (g : ℝ ≃ₜ ℝ) (C : Set P) (I : Set ℝ) :
    block f g '' planeSlab C I = planeSlab (f '' C) (g '' I) := by
  ext x
  rw [Homeomorph.image_eq_preimage_symm]
  change coord (coord.symm (f.symm (coord x).1,g.symm (coord x).2)) ∈ C ×ˢ I ↔ _
  rw [coord.apply_symm_apply]
  simp only [planeSlab,mem_preimage,mem_prod,Homeomorph.image_eq_preimage_symm]

theorem nest {S T : Set P} {r R : ℝ} (hr : 0 < r) (lt : r < R)
    (f : P ≃ₜ P) (e : f '' S = ann 1) (e' : f '' T = ann (1/2)) :
    ∃ t : Base → Space, IsOpenEmbedding t ∧ ChartPatches t ∧ Shell t (thick S R) (thick T r) := by
  obtain ⟨g,l,s⟩ := two_intervals r R hr lt
  obtain ⟨u,cu,iu,nu,su,op⟩ := polar_exists
  have nz : log (1/2) ≠ 0 := (log_neg (by norm_num) (by norm_num)).ne
  have good := tube_patches u cu iu nu 0 _ 0 nz
  have ot := op 0 _ 0 nz
  have sh := tube_shell u nu su ot
  have outer : block f g '' thick S R = thick (ann 1) 1 :=
    (block_slab f g S (Icc (-R) R)).trans (by rw [e,l]; rfl)
  have inner : block f g '' thick T r = thick (ann (1/2)) (1/2) :=
    (block_slab f g T (Icc (-r) r)).trans (by rw [e',s]; rfl)
  rw [← outer,← inner] at sh
  have result := sh.map (block f g).symm
  rw [image_image, image_image,show (fun x => (block f g).symm (block f g x)) = id from funext (block f g).symm_apply_apply,image_id,image_id] at result
  exact ⟨_,(block f g).symm.isOpenEmbedding.comp ot,
    good.post _ (block_preserves f g).symm,result⟩

end
end Tame.Cylinder
