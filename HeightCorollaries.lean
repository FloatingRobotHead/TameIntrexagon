module

public import ClassicKnots

@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct
noncomputable section

private lemma peak {g : ℝ → ℝ} (cg : Continuous g) {a b c : ℝ}
    (ab : a<b) (bc : b<c) (l : g a<g b) (r : g c<g b) :
    ∃ p ∈ Ioo a c, IsLocalMax g p := by
  obtain ⟨p,hp,best⟩ := isCompact_Icc.exists_isMaxOn ⟨b,ab.le,bc.le⟩ cg.continuousOn
  have hb : g b ≤ g p := best ⟨ab.le,bc.le⟩
  have inside : p ∈ Ioo a c :=
    ⟨hp.1.lt_of_ne (by rintro rfl; linarith),hp.2.lt_of_ne (by rintro rfl; linarith)⟩
  exact ⟨p,inside,best.isLocalMax (Icc_mem_nhds inside.1 inside.2)⟩

/-- A height with three separate local maxima in one period, including for continuous knots. -/
theorem three_height_maxima (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (p q r : ℝ), H≠0 ∧ p<q ∧ q<r ∧ r<p+1 ∧
      IsLocalMax (H ∘ K.curve) p ∧ IsLocalMax (H ∘ K.curve) q ∧ IsLocalMax (H ∘ K.curve) r := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K tame kn
  obtain ⟨H,s,nz,h0,h1,h2,h3,h4,h5⟩ := alternating_plane tr
  simp only [Function.comp_apply] at h0 h1 h2 h3 h4 h5
  have cg := H.continuous_of_finiteDimensional.comp K.continuous
  have w : t 5 < t 0+1 := by linarith [(mem 0).1,(mem 5).2]
  obtain ⟨p,hp,mp⟩ := peak cg (ord (by decide : (0:Fin 6)<1)) (ord (by decide : (1:Fin 6)<2)) (h0.trans h1) (h2.trans h1)
  obtain ⟨q,hq,mq⟩ := peak cg (ord (by decide : (2:Fin 6)<3)) (ord (by decide : (3:Fin 6)<4)) (h2.trans h3) (h4.trans h3)
  obtain ⟨r,hr,mr⟩ := peak cg (ord (by decide : (4:Fin 6)<5)) w (h4.trans h5)
    (by simpa only [Function.comp_apply,K.periodic (t 0)] using h0.trans h5)
  exact ⟨H,p,q,r,nz,hp.2.trans hq.1,hq.2.trans hr.1,by linarith [hr.2,hp.1],mp,mq,mr⟩
end
end Tame.ClassicalKnots
#print axioms Tame.ClassicalKnots.three_height_maxima
