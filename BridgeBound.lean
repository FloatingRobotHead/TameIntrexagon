module

public import PlaneCorollaries

@[expose] public section

namespace Tame.ClassicalKnots
open Set Direct

private lemma twoPeaks {g : ℝ → ℝ} (cg : Continuous g) (period : Function.Periodic g 1)
    {a b c d s : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a+1)
    (ha : g a < s) (hb : s < g b) (hc : g c < s) (hd : s < g d) :
    ∃ p q, p < q ∧ q < p+1 ∧ IsLocalMax g p ∧ IsLocalMax g q := by
  have peak {x y z : ℝ} (xy : x<y) (yz : y<z) (l : g x<g y) (r : g z<g y) :
      ∃ p ∈ Ioo x z, IsLocalMax g p := by
    obtain ⟨p,hp,best⟩ := isCompact_Icc.exists_isMaxOn ⟨y,xy.le,yz.le⟩ cg.continuousOn
    have le : g y ≤ g p := best ⟨xy.le,yz.le⟩
    have inside : p ∈ Ioo x z :=
      ⟨hp.1.lt_of_ne (by rintro rfl; linarith),hp.2.lt_of_ne (by rintro rfl; linarith)⟩
    exact ⟨p,inside,best.isLocalMax (Icc_mem_nhds inside.1 inside.2)⟩
  obtain ⟨p,hp,mp⟩ := peak ab bc (ha.trans hb) (hc.trans hb)
  obtain ⟨q,hq,mq⟩ := peak cd da (hc.trans hd) (by rw [period a]; exact ha.trans hd)
  exact ⟨p,q,hp.2.trans hq.1,by linarith [hq.2,hp.1],mp,mq⟩

/-- The height-function form of the nontrivial bridge-number bound. -/
theorem two_height_maxima_every_direction (K : Knot) (ta : IsTame K)
    (kn : ¬ IsUnknot (range K.curve)) (H : Form) (nz : H ≠ 0) :
    ∃ p q : ℝ, p<q ∧ q<p+1 ∧ IsLocalMax (H ∘ K.curve) p ∧ IsLocalMax (H ∘ K.curve) q := by
  obtain ⟨a,b,c,d,l,h,ab,bc,cd,da,lh,all⟩ := milnor_four_cuts_every_direction K ta kn H nz
  obtain ⟨s,ls,sh⟩ := exists_between lh
  have cg := H.continuous_of_finiteDimensional.comp K.continuous
  have per : Function.Periodic (H ∘ K.curve) 1 := fun x => congrArg H (K.periodic x)
  rcases all s ⟨ls,sh⟩ with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · exact twoPeaks cg per bc cd da (by linarith : a+1 < b+1) hb hc hd
      (by simpa only [Function.comp_apply,K.periodic a] using ha)
  exact twoPeaks cg per ab bc cd da ha hb hc hd
end Tame.ClassicalKnots
