module

public import CylinderPeriodDef
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A map on one closed strip whose endpoint values agree after translation
extends to a continuous map commuting with all integer translations. -/
namespace Tame.Cylinder
open Set Topology
noncomputable section
variable {S : Type} [TopologicalSpace S]

/-- Continuity can be checked on each closed strip separately. -/
theorem continuous_of_strips {Z : Type} [TopologicalSpace Z] {G : S × ℝ → Z}
    (c : ∀ n : ℤ, Continuous (fun p : S × unitInterval => G (move n (embed p)))) :
    Continuous G := by
  let A (n : ℤ) : Set (S × ℝ) := Prod.snd ⁻¹' Icc (n : ℝ) (n+1)
  have closed (n : ℤ) : IsClosed (A n) := isClosed_Icc.preimage continuous_snd
  have strip (n : ℤ) : ContinuousOn G (A n) := by
    have small (z : A n) : z.val.2 - n ∈ unitInterval := by
      have hz : (n : ℝ) ≤ z.val.2 ∧ z.val.2 ≤ n + 1 := z.property
      exact ⟨sub_nonneg.mpr hz.1,by linarith [hz.2]⟩
    let p (z : A n) : S × unitInterval := (z.val.1,⟨z.val.2 - n,small z⟩)
    have cp : Continuous p := continuous_subtype_val.fst.prodMk
      ((continuous_subtype_val.snd.sub continuous_const).subtype_mk small)
    rw [continuousOn_iff_continuous_domRestrict]
    convert (c n).comp cp using 1
    funext z
    exact congrArg G (Prod.ext rfl (sub_add_cancel z.val.2 (n:ℝ)).symm)
  rw [continuous_iff_continuousAt]
  intro z
  let n := ⌊z.2⌋
  apply ((strip (n-1)).union_of_isClosed (strip n) (closed _) (closed _)).continuousAt
  have lo : (n : ℝ) - 1 < z.2 := by linarith [show (n : ℝ) ≤ z.2 from Int.floor_le _]
  have hi : z.2 < n + 1 := Int.lt_floor_add_one _
  refine Filter.mem_of_superset (continuous_snd.continuousAt
    (Ioo_mem_nhds lo hi)) ?_
  intro w hw
  change (n:ℝ) - 1 < w.2 ∧ w.2 < n + 1 at hw
  rcases le_total w.2 (n:ℝ) with h|h
  · left
    change ((↑(n-1) : ℝ) ≤ w.2 ∧ w.2 ≤ (↑(n-1) : ℝ) + 1)
    rw [Int.cast_sub,Int.cast_one,sub_add_cancel]
    exact ⟨hw.1.le,h⟩
  exact Or.inr ⟨h,hw.2.le⟩

theorem periodic_extension (g : S × unitInterval → S × ℝ) (cg : Continuous g)
    (seam : ∀ x : S, g (x,1) = move 1 (g (x,0))) :
    ∃ G : S × ℝ → S × ℝ, Continuous G ∧
      (∀ e : S × unitInterval, G (embed e) = g e) ∧
      (∀ n z, G (move n z) = move n (G z)) := by
  let r (t : ℝ) : unitInterval := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  let G (z : S × ℝ) := move ⌊z.2⌋ (g (z.1,r z.2))
  have shift (n : ℤ) (z : S × ℝ) : G (move n z) = move n (G z) := by
    have rr : r (z.2+n) = r z.2 := Subtype.ext (Int.fract_add_intCast _ _)
    simp only [G,move,Int.floor_add_intCast,rr,Int.cast_add,add_assoc]
  have agree (e : S × unitInterval) : G (embed e) = g e := by
    rcases e with ⟨x,t⟩
    change move ⌊t.val⌋ (g (x,r t.val)) = g (x,t)
    rcases t.property.2.eq_or_lt with eq|lt
    · have rt : r 1 = 0 := Subtype.ext (show Int.fract (1:ℝ) = 0 from by simp)
      rw [show t = 1 from Subtype.ext eq]
      change move ⌊(1:ℝ)⌋ (g (x,r 1)) = g (x,1)
      rw [Int.floor_one,rt,seam]
    have rt : r t.val = t := Subtype.ext (Int.fract_eq_self.mpr ⟨t.property.1,lt⟩)
    rw [Int.floor_eq_zero_iff.mpr ⟨t.property.1,lt⟩,rt]
    simp [move]
  refine ⟨G,continuous_of_strips ?_,agree,shift⟩
  intro n
  simp only [shift,agree]
  exact cg.fst.prodMk (cg.snd.add continuous_const)

end
end Tame.Cylinder
