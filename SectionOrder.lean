module

public import ArrayEnds

@[expose] public section

/-!
# A continuous ordering of the plane section after cutting the circle

Use the unique lift of each point in the open period after the cut.
Compactness gives continuity of the inverse on the entire section,
including when the section has more than one component.
-/
namespace Tame.Ray.Box
open Set Topology
noncomputable section

theorem section_order {K : Knot} {P : Set Space} {x : ℝ}
    (hp : IsPlane P) (off : K.curve x ∉ P) :
    ∃ f : Space → ℝ, ContinuousOn f (range K.curve ∩ P) ∧
      ∀ s : ℝ, K.curve s ∈ P → x < f (K.curve s) ∧ f (K.curve s) < x+1 ∧
        K.curve (f (K.curve s)) = K.curve s ∧ ∃ z : ℤ, f (K.curve s) = s + z := by
  let D := Icc x (x+1) ∩ K.curve ⁻¹' P
  have cd : IsCompact D := isCompact_Icc.inter_right (hp.closed.preimage K.continuous)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp cd
  let g : D → Space := fun u => K.curve u.val
  have cg : Continuous g := K.continuous.comp continuous_subtype_val
  have lo (u : D) : x < u.val :=
    u.property.1.1.lt_of_ne (fun e => off (e.symm ▸ (show K.curve u.val ∈ P from u.property.2)))
  have inj : Function.Injective g := by
    intro u v e
    apply Subtype.ext
    rcases lt_trichotomy u.val v.val with h|h|h
    · exact (knot_distinct K h (by linarith [lo u,v.property.1.2]) e).elim
    · exact h
    exact (knot_distinct K h (by linarith [lo v,u.property.1.2]) e.symm).elim
  let f : Space → ℝ := Function.extend g Subtype.val (fun _ => 0)
  have eq (u : D) : f (g u) = u.val := inj.extend_apply _ _ u
  have lift (s : ℝ) (hs : K.curve s ∈ P) :
      ∃ u : D, g u = K.curve s ∧ u.val < x+1 ∧ ∃ z : ℤ, u.val = s + z := by
    let t := s - (⌊s-x⌋ : ℝ)
    have et : K.curve t = K.curve s := by
      simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := s) ⌊s-x⌋
    have l : x ≤ t := by unfold t; linarith [Int.floor_le (s-x)]
    have r : t < x+1 := by unfold t; linarith [Int.lt_floor_add_one (s-x)]
    exact ⟨⟨t,⟨l,r.le⟩,show K.curve t ∈ P by rwa [et]⟩,et,r,-⌊s-x⌋,by simp [t,sub_eq_add_neg]⟩
  refine ⟨f,?_,?_⟩
  · have emb := (cg.isClosedEmbedding inj).isEmbedding
    have cont : ContinuousOn f (range g) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have c := emb.toHomeomorph.symm.continuous.subtype_val
      refine c.congr ?_
      rintro ⟨_,u,rfl⟩
      exact (congrArg Subtype.val (emb.toHomeomorph.symm_apply_apply u)).trans (eq u).symm
    refine cont.mono ?_
    rintro _ ⟨⟨s,rfl⟩,hs⟩
    obtain ⟨u,hu,_⟩ := lift s hs
    exact ⟨u,hu⟩
  intro s hs
  obtain ⟨u,hu,hi,z,hz⟩ := lift s hs
  have v : f (K.curve s) = u.val := (congrArg f hu.symm).trans (eq u)
  rw [v]
  exact ⟨lo u,hi,hu,z,hz⟩

end
end Tame.Ray.Box
