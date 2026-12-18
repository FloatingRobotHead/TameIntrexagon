module

public import ClusterTimes
public import ConeReduction
public import PlanarReduction

@[expose] public section

/-!
# From the collapsed front to the five-point marker

The common point of the rear edge and the last chord fixes the marker
weights even in the collinear case. Injectivity of the model map also
gives two independent planar directions, so any off-plane point completes
the required frame.
-/
namespace Tame.Ray.Box
open Set Model
noncomputable section

private theorem pentagon_mix_two (A F G : Space) (p r : ℝ) (x y : ℝ × ℝ) :
    pentagonMap A F G p ((1-r) • x + r • y) =
      (1-r) • pentagonMap A F G p x + r • pentagonMap A F G p y := by
  simpa only [zero_smul,add_zero] using
    pentagonMap_mix A F G p x y 0 (1-r) r 0 (by ring)

theorem Presented.pentagon {b d p μ : ℝ} {A Q F G T : Space}
    (h : Presented b d p μ A Q F G T) :
    Triangle.Pentagon ![A,Q,F,G,T] := by
  obtain ⟨_,_,⟨_,_,t,u,y,g,r,ht,hu,fg,at',hy,hg,hr,sum,q⟩,q',tip⟩ := h
  let Y := pentagonMap A F G p (1,-X μ d)
  have yf : Y = (1-t) • F + t • G := by
    unfold Y
    rw [fg,pentagon_mix_two,pentagonMap_left,pentagonMap_right]
  have yt : Y = (1-u) • A + u • T := by
    unfold Y
    rw [at',pentagon_mix_two,pentagonMap_zero,tip]
  have inside : Q = y • Y + g • G + r • T := by
    rw [← q',q,pentagonMap_mix _ _ _ _ _ _ _ _ _ _ sum,pentagonMap_right,tip]
  have un := hu.1.ne'
  let z := t/u
  let w := (1-t)/u
  let a := (1-u)/u
  have zw : z+w = 1/u := by unfold z w; rw [← add_div,add_sub_cancel]
  have zt : z/(z+w) = t := by rw [zw]; unfold z; field_simp
  have wt : w/(z+w) = 1-t := by rw [zw]; unfold w; field_simp
  change Nonempty (Triangle.Marker A Q F G T)
  refine ⟨⟨a,z,w,r,g,y,div_pos (sub_pos.mpr hu.2) hu.1,div_pos ht.1 hu.1,
    div_pos (sub_pos.mpr ht.2) hu.1,hr,hg,hy,?_,by linarith,?_,?_⟩⟩
  · rw [zw]
    unfold a
    field_simp
    ring
  · apply smul_right_injective Space un
    dsimp only
    rw [smul_sub,smul_add,smul_smul,smul_smul,smul_smul]
    simp only [z,w,a,mul_div_cancel₀ _ un]
    rw [add_comm (t • G),← yf,yt,add_sub_cancel_left]
  rw [zt,wt,add_comm (t • G),← yf,inside]
  abel

theorem Presented.strict {b d p μ : ℝ} {A Q F G T M : Space}
    (h : Presented b d p μ A Q F G T) (ind : Function.Injective (pentagonMap A F G p))
    {H : Space →ₗ[ℝ] ℝ} {e : ℝ} (ha : H A = e) (hf : H F = e)
    (hg : H G = e) (off : H M ≠ e) : Triangle.StrictAt ![A,Q,F,G,T] M := by
  refine ⟨h.pentagon,?_⟩
  have nz : F - A ≠ 0 := by
    intro eq
    have k := ind (((pentagonMap_left A F G p).trans (sub_eq_zero.mp eq)).trans
      (pentagonMap_zero A F G p).symm)
    exact one_ne_zero (congrArg Prod.fst k)
  have out : G-A ∉ Submodule.span ℝ {F-A} := by
    intro bad
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp bad
    have eq : pentagonMap A F G p (r,r * -p) = G := by
      calc
        _ = A + r • (F-A) := by unfold pentagonMap; dsimp; module
        _ = G := by rw [hr,add_sub_cancel]
    have k := ind (eq.trans (pentagonMap_right A F G p).symm)
    have fst : r = 1 := congrArg Prod.fst k
    have snd : r * -p = 1-p := congrArg Prod.snd k
    rw [fst] at snd
    linarith
  let W := Submodule.span ℝ {M-A,F-A,G-A}
  let V := W ⊓ H.ker
  have v2 : F-A ∈ V := ⟨Submodule.subset_span (by simp),by simp [ha,hf]⟩
  have v3 : G-A ∈ V := ⟨Submodule.subset_span (by simp),by simp [ha,hg]⟩
  have step₁ : Submodule.span ℝ {F-A} < V := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v2)) ?_
    intro eq
    exact out (eq.symm ▸ v3)
  have step₂ : V < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    have mem : M-A ∈ V := by rw [eq]; exact Submodule.subset_span (by simp)
    exact off (by simpa [ha,sub_eq_zero] using mem.2)
  have dim₁ := Submodule.finrank_lt_finrank_of_lt step₁
  rw [finrank_span_singleton (K := ℝ) nz] at dim₁
  have dim₂ := Submodule.finrank_lt_finrank_of_lt step₂
  change W = ⊤
  by_contra ht
  have dim₃ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  rw [finrank_top,finrank_euclideanSpace_fin] at dim₃
  omega

end
end Tame.Ray.Box

namespace Tame.Ray.Box.ScaleArray.Cluster
open Set
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a : ℝ} (c : A.Cluster m n E a (-a))

theorem arm_pentagon (pic : c.picture) : Triangle.Pentagon (K.curve ∘ c.armTimes) := by
  rw [c.arm_points]
  rcases pic with h|h
  · rw [if_pos h.2.1]
    exact h.pentagon
  rw [if_neg h.2.1.not_gt]
  exact h.pentagon

theorem strict_at (ind : c.independent) (pic : c.picture) (M : Space)
    (off : E.H M ≠ E.d) : Triangle.StrictAt (K.curve ∘ c.armTimes) M := by
  have plane (i) : E.H (K.curve (c.t i)) = E.d := by
    have h := c.on_plane i
    rw [E.plane] at h
    exact h
  rw [c.arm_points]
  rcases pic with h|h
  · rw [if_pos h.2.1]
    exact h.strict ind.1 (plane 0) (plane 3) (plane 4) off
  rw [if_neg h.2.1.not_gt]
  exact h.strict ind.2 (plane 0) (plane 4) (plane 3) off

end
end Tame.Ray.Box.ScaleArray.Cluster
