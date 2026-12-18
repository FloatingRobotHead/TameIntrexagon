module

public import SliceCoordinates
public import PentagonTests

@[expose] public section

/-!
# From planar slice geometry to a trefoil

The two open segments EP and GF meet at Y. Renormalize the two
barycentric equations at Y, then use the contact signs at P and Q or G.
-/
namespace Tame.Triangle
open Set Filter Topology
noncomputable section

theorem SliceGeometry.marker {E Q F G P M : Space} (s : SliceGeometry E Q F G P M) :
    Nonempty (Marker E Q F G P) := by
  obtain ⟨_,Y,u,b,i,j,k,hu,hb,hi,hj,hk,total,edge,mix,inside⟩ := s
  let d := (1-u)⁻¹
  have dp : 0 < d := inv_pos.mpr (sub_pos.mpr hu.2)
  have dc : d*(1-u)=1 := inv_mul_cancel₀ (sub_pos.mpr hu.2).ne'
  refine ⟨⟨d*u,d*b,d*(1-b),k,j,i,mul_pos dp hu.1,mul_pos dp hb.1,
    mul_pos dp (sub_pos.mpr hb.2),hk,hj,hi,by linear_combination dc,by linarith,?_,?_⟩⟩
  · calc
      P = (d*(1-u)) • P := by rw [dc,one_smul]
      _ = d • (u • E + (1-u) • P) - (d*u) • E := by module
      _ = _ := by rw [←edge,mix]; module
  · have sum : d*b+d*(1-b)=d := by ring
    rw [sum,mul_div_cancel_left₀ _ dp.ne',mul_div_cancel_left₀ _ dp.ne',←mix,inside]
    module

theorem slice_trefoil {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d m : ℝ} {b : Bool} {p : Fin 5 → ℝ}
    (geo : SliceGeometry (K.curve (p 0)) (K.curve (p 1)) (K.curve (p 2)) (K.curve (p 3))
      (K.curve (p 4)) (K.curve m))
    (ord : Inserted b m p) (plane : ∀ a, H (K.curve (p a)) = d)
    (above : d < H (K.curve m)) (positive : ∃ᶠ s in 𝓝 (p 4), d < H (K.curve s))
    (signs : (b = false ∧ ∃ᶠ s in 𝓝 (p 1), H (K.curve s) < d) ∨
      (∃ᶠ s in 𝓝 (p 3), d < H (K.curve s))) : HasTrefoilHexagon K := by
  apply StrictAt.trefoil ⟨geo.marker,geo.1⟩ ord plane above
  rcases signs with ⟨rfl,nq⟩ | hg
  · exact Or.inl ⟨nq,Or.inr (Or.inr (Or.inr positive))⟩
  · exact Or.inr (Or.inl ⟨Or.inr hg,Or.inr positive⟩)

end
end Tame.Triangle
