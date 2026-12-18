module
public import MidWitness
public import SectorInterior

/-!
# How a triangular link meets the boundary

At a point of the normalized link, move a little way from the midpoint
towards the point. The resulting barycentric coordinates detect the
full support of the corresponding simplex. The same test point lies on
a positive multiple of the projected ray in the normal plane.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Filter Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)
variable {i w : A.V} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem ray_test (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (inj : InjOn (A.dir i q) (cone A.K i w)) (op : IsOpenMap q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 (A.mid i w), z ∈ A.region ↔ q (z - A.mid i w) ∈ S)
    (p : ↥(Frontier.normalized A.K i w)) (r : ↥fullPlane.unit)
    (hr : r.val = A.ray i q p.val) :
    r ∈ sector S ∧ ((⟨p.val,p.property.1⟩ : ↥(cone A.K i w)) ∈ coneBoundary A.bound i w ↔
        r ∉ interior (sector S)) := by
  classical
  let v := A.point p.val - (∑ j, p.val j) • A.center i
  let z := fun t : ℝ => A.mid i w + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have lim : Tendsto z (𝓝[>] 0) (𝓝 (A.mid i w)) := by
    simpa [z] using ct.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨⟨ht,hy,face⟩,hz⟩,bd⟩ :=
    (((ht'.and (A.restore_near ne p.property.1 0)).and (lim.eventually near)).and
       (lim.eventually (sector_test op hom near))).exists
  let y : ↥A.K.points := ⟨_,hy⟩
  have eq : A.point y.val = z t := (A.restore_formula i w 0 t p.val).trans (by simp [z,v])
  have pos := A.dir_norm_pos ne h inj p.property
  have plus := mul_pos ht pos
  have e : q (z t - A.mid i w) = (t * ‖A.dir i q p.val‖) • r.val := by
    rw [hr,ray,mul_smul,smul_inv_smul₀ pos.ne']
    simp [z, v, dir]
  have inR : z t ∈ A.region := eq ▸ A.point_in_region y.property
  refine ⟨(hom _ _ plus).mp (e ▸ hz.mp inR),?_⟩
  rw [A.bound_iff (p := ⟨p.val,p.property.1⟩) (y := y) face]
  change A.point y.val ∉ interior A.region ↔ _
  rw [eq,bd r _ plus e]

end
end WeakSakuma.Arrangement
end
