module

public import FixedArmDef

@[expose] public section

/-! Align the initial point of any other turn with the period immediately
preceding the fixed terminal point. Connectedness of both sections forces
the fixed gap to lie entirely within the translated turn, with planar
subarcs on either side. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

theorem curve_shift (K : Knot) (r : Bool) (t : ℝ) (z : ℤ) :
    K.curve (orientTime r (t + (z:ℝ))) = K.curve (orientTime r t) := by
  cases r
  · simpa only [orientTime,Bool.false_eq_true,↓reduceIte,mul_one]
      using K.periodic.int_mul z t
  simp only [orientTime,if_true,neg_add]
  simpa only [mul_one,sub_eq_add_neg] using K.periodic.sub_int_mul_eq (x := -t) z

private theorem section_turn {K : Knot} {P D : Set Space}
    (sec : SectionInterval K P D) (hp : IsClosed P)
    {r : Bool} {c s t : ℝ} (off : K.curve (orientTime r c) ∉ D)
    (hs : K.curve (orientTime r s) ∈ D) (ht : K.curve (orientTime r t) ∈ D)
    (sc : s ∈ Ioo c (c+1)) (tc : t ∈ Ioo c (c+1)) :
    ∀ u ∈ uIcc s t, K.curve (orientTime r u) ∈ D := by
  cases r
  · exact sec.in_turn hp off hs ht sc tc
  simp only [orientTime,if_true] at off hs ht ⊢
  have off' : K.curve (-c-1) ∉ D := by
    have eq : K.curve (-c-1) = K.curve (-c) := by simpa using (K.periodic (-c-1)).symm
    rwa [eq]
  intro u hu
  apply sec.in_turn hp off' hs ht ⟨by linarith [sc.2],by linarith [sc.1]⟩
      ⟨by linarith [tc.2],by linarith [tc.1]⟩
  rw [mem_uIcc] at hu ⊢
  rcases hu with ⟨l,h⟩|⟨l,h⟩
  · exact Or.inr ⟨neg_le_neg h,neg_le_neg l⟩
  exact Or.inl ⟨neg_le_neg h,neg_le_neg l⟩

variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y : ℝ}

namespace FixedArm
variable (arm : FixedArm A E rev x y)
include arm

theorem enclose {s t : ℝ} (hi : K.curve (orientTime rev s) ∈ A.I)
    (hj : K.curve (orientTime rev t) ∈ A.J) (lt : s < t) (short : t < s+1) :
    ∃ z : ℤ, s + z ≤ x ∧ y ≤ t + z ∧
      (∀ u ∈ Icc (s + z) x, K.curve (orientTime rev u) ∈ A.I) ∧
      (∀ u ∈ Icc y (t + z), K.curve (orientTime rev u) ∈ A.J) := by
  let z := -⌊s-(y-1)⌋
  have hs : K.curve (orientTime rev (s + z)) ∈ A.I := by rwa [curve_shift]
  have ht : K.curve (orientTime rev (t + z)) ∈ A.J := by rwa [curve_shift]
  have sy : s + z < y := by
    unfold z
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one (s-(y-1))]
  have ys : y-1 < s + z := by
    have le : y-1 ≤ s + z := by
      unfold z
      rw [Int.cast_neg]
      linarith [Int.floor_le (s-(y-1))]
    apply le.lt_of_ne
    intro e
    have es : s + z + ((1:ℤ):ℝ) = y := by rw [Int.cast_one]; linarith
    apply A.pin.left.outside A.pin.right arm.distinct hs
    rw [← curve_shift K rev (s+z) 1, es]
    exact arm.last
  have sx : s + z ≤ x := le_of_not_gt fun h => (arm.outside _ ⟨h,sy⟩).1 hs
  have hp := listed_closed A.pin.listed
  have off : K.curve (orientTime rev (y-1)) ∉ A.I := by
    have es : y-1 + ((1:ℤ):ℝ) = y := by rw [Int.cast_one]; ring
    rw [← curve_shift K rev (y-1) 1,es]
    exact A.pin.right.outside A.pin.left arm.distinct.symm arm.last
  have front := section_turn A.pin.left hp off hs arm.first
    ⟨ys,by linarith⟩ ⟨by linarith [arm.short],by linarith [arm.gap.lt]⟩
  have rear := section_turn A.pin.right hp
    (A.pin.left.outside A.pin.right arm.distinct hs) arm.last ht
    ⟨sy,by linarith⟩ ⟨by linarith,by linarith⟩
  have yt : y ≤ t + z := by
    by_contra! ty
    have xt : x < t + z := by
      by_contra! tx
      apply A.pin.left.outside A.pin.right arm.distinct arm.first
      exact rear x (by rw [uIcc_of_ge ty.le]; exact ⟨tx,arm.gap.lt.le⟩)
    exact (arm.outside _ ⟨xt,ty⟩).2 ht
  rw [uIcc_of_le sx] at front
  rw [uIcc_of_le yt] at rear
  exact ⟨z,sx,yt,front,rear⟩

end FixedArm
end
end Tame.Ray.Box.Mixed
