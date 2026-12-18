module

public import MarkerRatio

@[expose] public section

/-! A spanning pentagon forces its rear contact off the tip axis. -/
namespace Tame.Triangle
open Set

theorem Narrow.off {U T S R V M Y : Space} {B d : ℝ} {H X : Space →ₗ[ℝ] ℝ}
    (n : Narrow U T S R V B) (frame : Submodule.span ℝ {M-U,S-U,R-U} = ⊤)
    (off : H M ≠ d) (hu : H U = d) (hs : H S = d) (hr : H R = d)
    (hy : H Y = 0) (xy : X Y = 1) (xv : X (V-U) = 0) : X (S-U) ≠ 0 := by
  intro xs
  obtain ⟨m,_⟩ := n
  have e := (m.transverse xv).1
  rw [xs,mul_zero,neg_zero] at e
  have xr := (mul_eq_zero.mp e).resolve_left m.hz.ne'
  let F := (H M - d) • X - X (M-U) • H
  have sub : Submodule.span ℝ {M-U,S-U,R-U} ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    intro W hW
    change F W = 0
    rcases hW with (rfl|rfl|rfl) <;>
      simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,
        smul_eq_mul,xs,xr,map_sub H,hu,hs,hr] <;> ring
  rw [frame] at sub
  have bad : F Y = 0 := sub (Submodule.mem_top)
  simp only [F,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,xy,hy,mul_one,
    mul_zero,sub_zero] at bad
  exact off (sub_eq_zero.mp bad)

end Tame.Triangle
