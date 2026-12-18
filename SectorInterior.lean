module
public import Sector

/-!
# Relative interior of the normal section

The angular interior detects the ambient interior away from the axis.
On the axis the criterion is that the entire circle occurs.
-/
@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Function Filter Metric
noncomputable section
variable {E : Set R3} {m : R3} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

namespace Sector

theorem mem_unitDir (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) : unitDir p ∈ S ↔ p ∈ S :=
  hom p _ (inv_pos.mpr (norm_pos_iff.mpr h))

theorem interior_of_direction
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) {s : ↥fullPlane.unit} (hs : s ∈ interior (sector S))
    (e : unitDir p = s.val) : p ∈ interior S := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  apply mem_interior_iff_mem_nhds.mpr
  have away : ∀ᶠ z in 𝓝 p, z ≠ 0 := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h
  filter_upwards [away,cont_unitDir h (ball_mem_nhds (unitDir p) hδ)] with z nz hz
  apply (mem_unitDir hom nz).mp
  let t : ↥fullPlane.unit := ⟨unitDir z,mem_univ _,unitDir_norm nz⟩
  apply sub (a := t)
  rw [mem_ball,Subtype.dist_eq]
  change dist (unitDir z) s.val < δ
  rw [← e]
  exact hz

theorem interior_scale_iff
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (s : ↥fullPlane.unit) {t : ℝ} (ht : 0 < t) :
    t • s.val ∈ interior S ↔ s ∈ interior (sector S) := by
  have sz : ‖t • s.val‖ = t := by
    have norm : ‖s.val‖ = 1 := s.property.2
    rw [norm_smul_of_nonneg ht.le,norm,mul_one]
  have nz : t • s.val ≠ 0 := norm_pos_iff.mp (sz.symm ▸ ht)
  have eq : unitDir (t • s.val) = s.val := by
    rw [unitDir,sz,inv_smul_smul₀ ht.ne']
  constructor
  · intro h
    obtain ⟨w,hw,ew⟩ := unitDir_mem hom nz h
    exact (show w = s from Subtype.ext (ew.trans eq)) ▸ hw
  exact fun h => interior_of_direction hom nz h eq

theorem interior_test (op : IsOpenMap q)
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ z in 𝓝 m, z ∈ interior E ↔ q (z-m) ∈ interior S := by
  have c : Continuous (fun z => q (z-m)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  filter_upwards [interior_normal op near,near.eventually_nhds] with z h loc
  refine ⟨h,fun hz => mem_interior_iff_mem_nhds.mpr ?_⟩
  have hp : (fun x => q (x-m)) ⁻¹' S ∈ 𝓝 z :=
    c.continuousAt (mem_interior_iff_mem_nhds.mp hz)
  filter_upwards [loc,hp] with x hx hxs using hx.mpr hxs

end Sector
open Sector

theorem sector_test (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ z in 𝓝 m, ∀ s : ↥fullPlane.unit, ∀ t : ℝ, 0 < t → q (z-m) = t • s.val →
      (z ∈ interior E ↔ s ∈ interior (sector S)) := by
  filter_upwards [interior_test op near] with z hz s t ht e
  rw [hz,e,interior_scale_iff hom s ht]

theorem sector_all (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) (hm : m ∈ E) :
    sector S = univ ↔ m ∈ interior E := by
  have test := (interior_test op near).self_of_nhds
  rw [sub_self,map_zero] at test
  rw [test]
  constructor
  · intro all
    have z := near.self_of_nhds.mp hm
    rw [sub_self,map_zero] at z
    have whole : S = univ := by
      apply eq_univ_of_forall
      intro p
      by_cases h : p = 0
      · exact h.symm ▸ z
      apply (mem_unitDir hom h).mp
      exact show (⟨unitDir p,mem_univ _,unitDir_norm h⟩ : ↥fullPlane.unit) ∈ sector S by
        rw [all]
        exact mem_univ _
    rw [whole,interior_univ]
    exact mem_univ _
  intro z
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp z)
  apply eq_univ_of_forall
  intro v
  apply (hom v.val _ (half_pos hδ)).mp
  apply sub
  have n : ‖v.val‖ = 1 := v.property.2
  rw [mem_ball,dist_zero_right,norm_smul_of_nonneg (half_pos hδ).le,n,mul_one]
  exact half_lt_self hδ

end
end WeakSakuma.Frontier
end
