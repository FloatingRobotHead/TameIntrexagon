module

public import Tame.TriangleTest
public import Tame.Realization

@[expose] public section

/-!
# Affine transport of a pentagon and its spanning frame

The signed tip formula and the strict triangle formula have total
coefficient one. A transverse rescaling within the plane also preserves
the spanning frame when the marker itself remains fixed.
-/
namespace Tame.Triangle

theorem Marker.affine {E Q F G T : Space} (mk : Marker E Q F G T)
    (A : Space →ᵃ[ℝ] Space) :
    Nonempty (Marker (A E) (A Q) (A F) (A G) (A T)) := by
  have shift (x : Space) : A x = A.linear x + A 0 := by
    have eq : A.linear (x-0) = A x - A 0 := A.linearMap_vsub x 0
    rw [sub_zero] at eq
    exact (sub_eq_iff_eq_add.mp eq.symm)
  refine ⟨⟨mk.a,mk.z,mk.w,mk.t,mk.l,mk.m,mk.ha,mk.hz,mk.hw,mk.ht,mk.hl,mk.hm,
    mk.sumd,mk.sumq,?_,?_⟩⟩
  · rw [shift T,shift G,shift F,shift E,congrArg A.linear mk.tip,map_sub,map_add,map_smul,map_smul,map_smul]
    calc
      _ = mk.z • A.linear G + mk.w • A.linear F - mk.a • A.linear E +
          (mk.z+mk.w-mk.a) • A 0 := by rw [mk.sumd,one_smul]
      _ = _ := by module
  · let z := mk.z/(mk.z+mk.w)
    let w := mk.w/(mk.z+mk.w)
    have zw : z+w = 1 := by
      dsimp only [z,w]
      rw [← add_div,div_self (add_pos mk.hz mk.hw).ne']
    have sum : mk.t+mk.l+mk.m*(z+w) = 1 := by rw [zw,mul_one,mk.sumq]
    rw [shift Q,shift T,shift G,shift F,congrArg A.linear mk.inside]
    simp only [map_add,map_smul]
    calc
      _ = mk.t • A.linear T + mk.l • A.linear G +
          mk.m • (z • A.linear G + w • A.linear F) +
          (mk.t+mk.l+mk.m*(z+w)) • A 0 := by rw [sum,one_smul]
      _ = _ := by dsimp only [z,w]; module

theorem span_undo_full {E F G M : Space} {X H : Space →ₗ[ℝ] ℝ} {a r d : ℝ} {n : Space}
    (hn : H n = 0) (he : H E=d) (hf : H F=d) (hg : H G=d) (hm : H M≠d)
    (base : Submodule.span ℝ {M-Realization.scale X a n r E,
      Realization.scale X a n r F - Realization.scale X a n r E,
      Realization.scale X a n r G - Realization.scale X a n r E} = ⊤)
    (pr : r ≠ 0) (xn : X n=1) :
    Submodule.span ℝ {M-E,F-E,G-E} = ⊤ := by
  let A := Realization.dilation X a n xn r pr
  have height (x : Space) : H (A x) = H x := by
    change H (x + ((r-1)*(X x-a)) • n) = H x
    rw [map_add,map_smul,hn,smul_zero,add_zero]
  have full : Submodule.span ℝ {A M-A E,A F-A E,A G-A E} = ⊤ :=
    frame_of_height (E := A E) (F := A F) (G := A G) (n := M-A E) base
      ((height E).trans he) ((height F).trans hf) ((height G).trans hg) (by rw [height]; exact hm)
  have sub (x : Space) : A.linear (x-E) = A x - A E := A.toAffineMap.linearMap_vsub x E
  apply top_unique
  intro x _
  have mem : A.linear x ∈ Submodule.span ℝ {A M-A E,A F-A E,A G-A E} := by
    rw [full]
    exact Submodule.mem_top
  obtain ⟨i,j,k,eq⟩ := Submodule.mem_span_triple.mp mem
  apply Submodule.mem_span_triple.mpr
  refine ⟨i,j,k,A.linear.injective ?_⟩
  simpa only [map_add,map_smul,sub] using eq

end Tame.Triangle
