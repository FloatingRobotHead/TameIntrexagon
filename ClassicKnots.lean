module

public import DirectHull
public import FinishPlane

@[expose] public section

namespace Tame.ClassicalKnots
open Set Direct
noncomputable section

theorem second_hull (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    (Hull.secondHull K).Nonempty := Hull.from_statement tame_intrexagon_complete K tame kn

theorem second_hull_segment (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1, edge P Q u ∈ Hull.secondHull K := by
  obtain ⟨_,_,_,_,P,Q,w,h⟩ := Hull.of_six_points (tame_intrexagon_complete K tame kn)
  exact ⟨P,Q,w.1,h⟩

private theorem plane_through_pair (u v : Space) :
    ∃ G : Space →ₗ[ℝ] ℝ, G ≠ 0 ∧ G u = 0 ∧ G v = 0 := by
  let w : Bool → Space := fun i => if i then u else v
  let M := Submodule.span ℝ (range w)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := w) eq
    norm_num [Space, finrank_euclideanSpace] at dim
  obtain ⟨G, gn, sub⟩ := M.exists_le_ker_of_lt_top proper
  exact ⟨G, gn, sub (Submodule.subset_span ⟨true,rfl⟩),
    sub (Submodule.subset_span ⟨false,rfl⟩)⟩


private theorem halfPlane {v : V6} (tr : TrefoilHexagon v) :
    ∃ (H : Form) (s : ℝ), H (v 0)=s ∧ H (v 1)=s ∧ H (v 2)=s ∧
      s < H (v 3) ∧ H (v 4) < s ∧ s < H (v 5) := by
  obtain ⟨H,hn,a,b⟩ := plane_through_pair (v 1-v 0) (v 2-v 0)
  rw [map_sub] at a b
  rcases alt tr hn (sub_self _) a b with ⟨p,q,r⟩|⟨p,q,r⟩
  · exact ⟨H,_,rfl,sub_eq_zero.mp a,sub_eq_zero.mp b,by linarith,by linarith,by linarith⟩
  refine ⟨-H,-H (v 0),?_,?_,?_,?_,?_,?_⟩ <;> simp only [LinearMap.neg_apply] <;> linarith

theorem alternating_plane {v : V6} (tr : TrefoilHexagon v) :
    ∃ (H : Form) (s : ℝ), H ≠ 0 ∧ H (v 0)<s ∧ s<H (v 1) ∧ H (v 2)<s ∧
      s<H (v 3) ∧ H (v 4)<s ∧ s<H (v 5) := by
  obtain ⟨F,a,f0,f1,f2,f3,f4,f5⟩ := halfPlane tr
  obtain ⟨G,b,g3,g4,g5,g0,g1,g2⟩ := halfPlane (tr.rotate 3)
  change G (v 3) = b at g3
  change G (v 4) = b at g4
  change G (v 5) = b at g5
  change b < G (v 0) at g0
  change G (v 1) < b at g1
  change b < G (v 2) at g2
  refine ⟨F-G,a-b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    have e := LinearMap.congr_fun z (v 0)
    have h := LinearMap.congr_fun z (v 1)
    simp only [LinearMap.sub_apply,LinearMap.zero_apply] at e h
    linarith
  all_goals simp only [LinearMap.sub_apply]; linarith

private theorem cross {g : ℝ → ℝ} (cg : Continuous g) {a b s : ℝ} (ab : a<b)
    (sign : (g a<s ∧ s<g b) ∨ (g b<s ∧ s<g a)) :
    ∃ x ∈ Ioo a b, g x = s := by
  rcases sign with ⟨l,r⟩|⟨r,l⟩
  · obtain ⟨x,h,e⟩ := intermediate_value_Icc ab.le cg.continuousOn ⟨l.le,r.le⟩
    exact ⟨x,⟨h.1.lt_of_ne (by rintro rfl; linarith),h.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩
  obtain ⟨x,h,e⟩ := intermediate_value_Icc' ab.le cg.continuousOn ⟨r.le,l.le⟩
  exact ⟨x,⟨h.1.lt_of_ne (by rintro rfl; linarith),h.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩

/-- Each consecutive pair of crossings is separated by a sample strictly off the plane.
The final sample/arc uses the period-one lift. -/
theorem milnor_six_intersections (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (t x : Fin 6 → ℝ), H ≠ 0 ∧ StrictMono t ∧
      t 5 < t 0+1 ∧ (∀ i, H (K.curve (t i)) ≠ s) ∧
      (∀ i, t i < x i ∧ x i < (if i=5 then t 0+1 else t (i+1))) ∧
      ∀ i, H (K.curve (x i)) = s := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K tame kn
  obtain ⟨H,s,nz,h0,h1,h2,h3,h4,h5⟩ := alternating_plane tr
  simp only [Function.comp_apply] at h0 h1 h2 h3 h4 h5
  let g := fun r => H (K.curve r)
  have cg : Continuous g := H.continuous_of_finiteDimensional.comp K.continuous
  have width : t 5 < t 0+1 := by linarith [(mem 0).1,(mem 5).2]
  have cr (i : Fin 6) : ∃ y ∈ Ioo (t i) (if i=5 then t 0+1 else t (i+1)), g y=s := by
    apply cross cg
    · fin_cases i <;> first | exact width | exact ord (by decide)
    fin_cases i <;> simp [g, K.periodic (t 0)] <;> first | exact Or.inl ⟨by assumption,by assumption⟩ | exact Or.inr ⟨by assumption,by assumption⟩
  choose x hx eq using cr
  refine ⟨H,s,t,x,nz,ord,width,?_,hx,eq⟩
  intro i
  fin_cases i <;> first | apply ne_of_lt; assumption | apply ne_of_gt; assumption
end
end Tame.ClassicalKnots
#print axioms Tame.ClassicalKnots.milnor_six_intersections
