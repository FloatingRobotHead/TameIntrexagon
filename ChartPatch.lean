module
public import SakumaIII

/-!
# Small chart patches and interior points at the terminal level
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Radial Metric
noncomputable section

theorem puncture_patch {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    (e : OpenPartialHomeomorph X Y) (p : X) (src : p ∈ e.source)
    (U : Set X) (u : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      Nonempty (↥(ball (e p) r \ {e p}) ≃ₜ ↥(W \ {p})) := by
  have tgt := e.map_source src
  have n : e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    e.continuousAt_symm tgt (show U ∈ 𝓝 (e.symm (e p)) by rwa [e.left_inv src])
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds tgt) n)
  let W := e.source ∩ e ⁻¹' ball (e p) r
  have hw : W ∈ 𝓝 p := inter_mem (e.open_source.mem_nhds src)
    (e.continuousAt src (ball_mem_nhds _ hr))
  have small : W ⊆ U := by
    intro x hx
    have mem : e.symm (e x) ∈ U := (sub hx.2).2
    rwa [e.left_inv hx.1] at mem
  let A := ball (e p) r \ {e p}
  let B := W \ {p}
  have back (x : ↥A) : e.symm x.val ∈ B := by
    have ht := (sub x.property.1).1
    refine ⟨⟨e.map_target ht,show e (e.symm x.val) ∈ ball (e p) r by
      rw [e.right_inv ht]; exact x.property.1⟩,?_⟩
    intro eq
    exact x.property.2 ((e.right_inv ht).symm.trans (congrArg e eq))
  have forth (x : ↥B) : e x.val ∈ A :=
    ⟨x.property.1.2,fun eq => x.property.2 (e.injOn x.property.1.1 src eq)⟩
  refine ⟨W,hw,small,r,hr,⟨{
    toFun := fun x => ⟨_,back x⟩
    invFun := fun x => ⟨_,forth x⟩
    left_inv := fun x => Subtype.ext (e.right_inv (sub x.property.1).1)
    right_inv := fun x => Subtype.ext (e.left_inv x.property.1.1)
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp
      (e.continuousOn_invFun.mono (show A ⊆ e.target from fun _ h => (sub h.1).1))).subtype_mk _
  exact (continuousOn_iff_continuous_domRestrict.mp
    (e.continuousOn.mono (show B ⊆ e.source from fun _ h => h.1.1))).subtype_mk _

namespace Presentation.Rise
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
  (H : P.Rise f)

theorem interior_near (charts : HasBoundaryCharts H.interiorSetᶜ)
    {x : H.B.X} {U : Set H.B.X} (u : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ H.interiorSet := by
  by_cases inside : x ∈ H.interiorSet
  · exact ⟨x,mem_of_mem_nhds u,inside⟩
  obtain ⟨e,src,base⟩ := charts x inside
  have tgt := e.map_source src
  have n : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    e.continuousAt_symm tgt (show U ∈ 𝓝 (e.symm (e x)) by rwa [e.left_inv src])
  have clos := Frontier.Sector.closure_cap (e x) 1 (mem_ball_self one_pos)
  obtain ⟨z,⟨t,a⟩,_,b⟩ := mem_closure_iff_nhds.mp clos _
    (inter_mem (e.open_target.mem_nhds tgt) n)
  refine ⟨e.symm z,a,?_⟩
  by_contra bad
  have eq := (base _ (e.map_target t)).mp bad
  rw [e.right_inv t] at eq
  exact (show 0 < z.val.2 from b).ne' eq

theorem projection_open (cf : Continuous F) {x : H.B.X} (hx : x ∈ H.interiorSet)
    {U : Set H.B.X} (u : U ∈ 𝓝 x) :
    (P.e ∘ H.r.q) '' U ∈ 𝓝 ((P.e ∘ H.r.q) x) := by
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  rw [eq]
  exact e.image_mem_nhds src u

end Presentation.Rise
end
end WeakSakuma
end
