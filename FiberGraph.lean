module

public import Tame.Stability

@[expose] public section

/-!
# Straightening a graph arc along the level sets of a linear functional

Invert the height coordinate on the compact arc. At each height, the
difference between the chord and the original point is in the kernel of
the functional. The difference vanishes at both ends, so extending it
by zero gives a continuous displacement on the entire height line.
-/
namespace Tame
open Set
noncomputable section

private theorem height_inverse {a b : ℝ} (ab : a < b) {h : ℝ → ℝ} (hc : Continuous h)
    (hm : StrictMonoOn h (Icc a b)) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ u, r u ∈ Icc a b) ∧
      (∀ x ∈ Icc a b, r (h x) = x) ∧
      (∀ u, u ≤ h a → r u = a) ∧ (∀ u, h b ≤ u → r u = b) := by
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have lt := hm ha hb ab
  have map (x : Icc a b) : h x ∈ Icc (h a) (h b) :=
    ⟨hm.monotoneOn ha x.property x.property.1,hm.monotoneOn x.property hb x.property.2⟩
  let g : Icc a b → Icc (h a) (h b) := fun x => ⟨h x,map x⟩
  have cg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      exact Subtype.ext (hm.injOn x.property y.property (congrArg Subtype.val e))
    intro y
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc ab.le hc.continuousOn y.property
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let G := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) cg
  let p := projIcc _ _ lt.le
  let r (u : ℝ) := (G.symm (p u)).val
  have read (x : ℝ) (hx : x ∈ Icc a b) : r (h x) = x := by
    have e : p (h x) = G ⟨x,hx⟩ := projIcc_of_mem _ (map ⟨x,hx⟩)
    unfold r
    rw [e,G.symm_apply_apply]
  refine ⟨r,continuous_subtype_val.comp (G.symm.continuous.comp continuous_projIcc),
    fun u => (G.symm (p u)).property,read,?_,?_⟩
  · intro u hu
    have e : p u = p (h a) := (projIcc_of_le_left lt.le hu).trans (projIcc_left lt.le).symm
    exact (congrArg (fun y => (G.symm y).val) e).trans (read a ha)
  intro u hu
  have e : p u = p (h b) := (projIcc_of_right_le lt.le hu).trans (projIcc_right lt.le).symm
  exact (congrArg (fun y => (G.symm y).val) e).trans (read b hb)

theorem graph_displacement {K : Knot} {a b : ℝ} (ab : a < b) (L : Space →L[ℝ] ℝ)
    (mono : StrictMonoOn (L ∘ K.curve) (Icc a b)) {ε : ℝ} (_pos : 0 < ε)
    (small : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (K.curve x) (K.curve y) ≤ ε) :
    ∃ d : ℝ → Space, Continuous d ∧ (∀ u, L (d u) = 0) ∧ (∀ u, ‖d u‖ ≤ ε) ∧
      (∀ u, u ∉ Ioo (L (K.curve a)) (L (K.curve b)) → d u = 0) ∧
      (fun x => x + d (L x)) '' (K.curve '' Ico a b) =
        edge (K.curve a) (K.curve b) '' Ico (0:ℝ) 1 := by
  let h := L ∘ K.curve
  have hc : Continuous h := L.continuous.comp K.continuous
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have lt : h a < h b := mono ha hb ab
  obtain ⟨r,cr,inside,read,left,right⟩ := height_inverse ab hc mono
  let t (x : ℝ) := (h x - h a) / (h b - h a)
  have ct : Continuous t := (hc.sub continuous_const).div_const _
  have t0 : t a = 0 := by simp [t]
  have t1 : t b = 1 := div_self (sub_pos.mpr lt).ne'
  have inc : StrictMonoOn t (Icc a b) := by
    intro x hx y hy xy
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mono hx hy xy) _) (sub_pos.mpr lt)
  let d (u : ℝ) := edge (K.curve a) (K.curve b) (t (r u)) - K.curve (r u)
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · have cc := K.continuous
    unfold d edge
    fun_prop
  · intro u
    simp only [d,edge,map_sub,map_add,map_smul,smul_eq_mul]
    change (1-t (r u))*h a + t (r u)*h b - h (r u) = 0
    have e : t (r u) * (h b - h a) = h (r u) - h a := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
    linarith only [e]
  · intro u
    have low := inc.monotoneOn ha (inside u) (inside u).1
    have high := inc.monotoneOn (inside u) hb (inside u).2
    rw [t0] at low
    rw [t1] at high
    unfold d
    rw [← dist_eq_norm,← Metric.mem_closedBall]
    exact convex_closedBall (K.curve (r u)) ε
      (Metric.mem_closedBall.mpr (small a ha _ (inside u)))
      (Metric.mem_closedBall.mpr (small b hb _ (inside u)))
      (sub_nonneg.mpr high) low (sub_add_cancel _ _)
  · intro u hu
    rcases le_or_gt u (h a) with le|gt
    · unfold d
      rw [left u le,t0,edge_zero,sub_self]
    have ge : h b ≤ u := le_of_not_gt (fun hu' => hu ⟨gt,hu'⟩)
    unfold d
    rw [right u ge,t1,edge_one,sub_self]
  · have rule (x : ℝ) (hx : x ∈ Icc a b) :
        K.curve x + d (L (K.curve x)) = edge (K.curve a) (K.curve b) (t x) := by
      change K.curve x + d (h x) = _
      unfold d
      rw [read x hx]
      abel
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have inx : x ∈ Icc a b := ⟨hx.1,hx.2.le⟩
      exact ⟨t x,⟨t0 ▸ inc.monotoneOn ha inx hx.1,t1 ▸ inc inx hb hx.2⟩,(rule x inx).symm⟩
    rintro _ ⟨s,hs,rfl⟩
    have hs' : s ∈ Icc (t a) (t b) := by rw [t0,t1]; exact ⟨hs.1,hs.2.le⟩
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc ab.le ct.continuousOn hs'
    have lt' : x < b := hx.2.lt_of_ne fun eq => hs.2.ne (e.symm.trans (eq ▸ t1))
    exact ⟨_,⟨x,⟨hx.1,lt'⟩,rfl⟩,(rule x hx).trans (congrArg _ e)⟩

end
end Tame
