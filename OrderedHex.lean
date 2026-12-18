module

public import Tame.Cyclic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Reading a hexagon in either cyclic orientation

Reversal sends an interior edge point to parameter 1 − s on the reversed
edge. A vertex remains at parameter zero, now on the other adjacent edge.
-/

namespace Tame
noncomputable section

private def reverseParam (p : Fin 6 × EdgeTime) : Fin 6 × EdgeTime :=
  if h : p.2.val = 0 then (-p.1,p.2)
  else (-(p.1 + 1),⟨1 - p.2.val, sub_nonneg.mpr p.2.property.2.le,
    sub_lt_self _ (lt_of_le_of_ne p.2.property.1 (Ne.symm h))⟩)

private theorem reverseParam_involutive : Function.Involutive reverseParam := by
  rintro ⟨i,t⟩
  by_cases zero : t.val = 0
  · simp [reverseParam,zero]
  · have nz : 1 - t.val ≠ 0 := (sub_pos.mpr t.property.2).ne'
    simp [reverseParam,zero,nz]

private theorem reverseParam_edge (v : Fin 6 → Space) (p : Fin 6 × EdgeTime) :
    polygonMap v (reverseParam p) = polygonMap (fun i => v (-i)) p := by
  rcases p with ⟨i,t⟩
  by_cases zero : t.val = 0
  · simp [reverseParam,zero,polygonMap,edge]
  · simp [reverseParam,zero,polygonMap,edge,add_comm]

theorem TrefoilHexagon.reverse {v : Fin 6 → Space} (h : TrefoilHexagon v) :
    TrefoilHexagon (fun i => v (-i)) := by
  obtain ⟨inj,m,iso⟩ := h
  refine ⟨?_,m,by rwa [polygon_range_reverse]⟩
  intro p q e
  apply reverseParam_involutive.injective
  apply inj
  rwa [reverseParam_edge,reverseParam_edge]

namespace Directions

private theorem ordered_forward {K : Knot} {a u v w z d : ℝ}
    (ord : a < u ∧ u < v ∧ v < w ∧ w < z ∧ z < d ∧ d < a + 1)
    (h : TrefoilHexagon ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d]) :
    HasTrefoilHexagon K := by
  obtain ⟨au,uv,vw,wz,zd,da⟩ := ord
  let t := ![a,u,v,w,z,d]
  have mono : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact au
    · exact uv
    · exact vw
    · exact wz
    · exact zd
  have verts : K.curve ∘ t =
      ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d] := by
    funext i
    fin_cases i <;> rfl
  rw [← verts] at h
  obtain ⟨inj,m,iso⟩ := h
  exact hexagon_of_cyclic_source_order K t mono da inj m iso

/-- An ordered trefoil in either orientation on a lifted turn gives a trefoil
at increasing times in the standard period. -/
theorem ordered_hex {K : Knot} {a u v w z d : ℝ}
    (ord : (a < u ∧ u < v ∧ v < w ∧ w < z ∧ z < d ∧ d < a + 1) ∨
           (a < d ∧ d < z ∧ z < w ∧ w < v ∧ v < u ∧ u < a + 1))
    (h : TrefoilHexagon ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d]) :
    HasTrefoilHexagon K := by
  rcases ord with fwd | rev
  · exact ordered_forward fwd h
  · apply ordered_forward rev
    have verts : ![K.curve a,K.curve d,K.curve z,K.curve w,K.curve v,K.curve u] =
        fun i => ![K.curve a,K.curve u,K.curve v,K.curve w,K.curve z,K.curve d] (-i) := by
      funext i
      fin_cases i <;> rfl
    rw [verts]
    exact h.reverse

end Directions
end
end Tame
