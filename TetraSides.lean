module
public import TetraLocal
public import SideCount

/-!
# A triangle has at most two incident tetrahedra

Each possible fourth vertex occupies one open side of the projected
triangle. Distinct vertices cannot occupy the same side by injectivity
on the incident pieces of the terminal tower. Both sides occur exactly
when the projected point has an ambient neighborhood in those pieces.
-/

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)
    {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {i j : D.V} {a b : ℝ}

theorem same_side (nz : L ≠ 0) (hi : i ∈ D.extra x)
    (left : D.fillsSide x L i a) (right : D.fillsSide x L j b)
    (same : 0 < a * b) : i = j := by
  obtain ⟨z,⟨li,ri⟩,t,ht,hz⟩ := small_height nz (left.2.and right.2) a
  have pos : 0 < L z * a := by
    rw [hz,mul_assoc]
    exact mul_pos ht (mul_self_pos.mpr left.1)
  have pos' : 0 < L z * b := by
    rw [hz,mul_assoc]
    exact mul_pos ht same
  obtain ⟨y,hy,ey,py,_⟩ := li pos.le
  obtain ⟨w,hw,ew,_,sw⟩ := ri pos'.le
  have eq : y = w := H.L.inj_incident H.last.tracks H.r x hy hw
    (P.emb.injective (ey.trans ew.symm))
  have active : y ∈ D.star i := py (hz.symm ▸ mul_ne_zero ht.ne' left.1)
  exact (sw i (eq ▸ active)).resolve_right hi.1

theorem both_sides (cf : Continuous F)
    (left : D.fillsSide x L i a) (right : D.fillsSide x L j b)
    (pos : 0 < a) (neg : b < 0) : x ∈ H.interiorSet := by
  apply H.interior_of_incident cf
  apply mem_interior_iff_mem_nhds.mpr
  have around : ∀ᶠ z in 𝓝 (0 : R3),
      P.e (H.r.q x) + z ∈ P.e '' H.L.localTarget H.B x := by
    filter_upwards [left.2,right.2] with z l r
    rw [← H.L.incident_target H.r x]
    rcases le_total 0 (L z) with p|p
    · obtain ⟨y,hy,ey,_⟩ := l (mul_nonneg p pos.le)
      exact ⟨_,⟨y,hy,rfl⟩,ey⟩
    obtain ⟨y,hy,ey,_⟩ := r (mul_nonneg_of_nonpos_of_nonpos p neg.le)
    exact ⟨_,⟨y,hy,rfl⟩,ey⟩
  have image := (isOpenMap_add_left (P.e (H.r.q x))).image_mem_nhds around
  rw [add_zero] at image
  exact mem_of_superset image (by rintro _ ⟨_,h,rfl⟩; exact h)

theorem triangle_sides (cf : Continuous F) (ad : P.Adapted m) (x : H.B.X)
    (card : {i | x ∈ D.star i}.ncard = 3) :
    (D.extra x).ncard ≤ 2 ∧ ((D.extra x).ncard = 2 ↔ x ∈ H.interiorSet) := by
  obtain ⟨⟨v,aff⟩,inj⟩ := D.project_cells cf ad
  obtain ⟨L,nz,plane⟩ := triangle_normal v _ card
  obtain ⟨k,hk⟩ := D.K.star_exists D.e x
  let c := L (v k)
  have flat (i) (h : x ∈ D.star i) : L (v i) = c := plane i h k hk
  let s := fun i => L (v i) - c
  have side (i) (hi : i ∈ D.extra x) : D.fillsSide x L i (s i) :=
    D.extra_fills card aff inj nz flat hi
  obtain ⟨le,iff⟩ := side_count (D.extra x) s (fun i hi => (side i hi).1)
    (fun i hi j hj => D.same_side nz hi (side i hi) (side j hj))
  refine ⟨le,iff.trans ⟨?_,?_⟩⟩
  · rintro ⟨⟨i,hi,p⟩,j,hj,n⟩
    exact D.both_sides cf (side i hi) (side j hj) p n
  intro inside
  obtain ⟨i,hi,p⟩ := D.extra_direction cf inside aff nz flat one_ne_zero
  obtain ⟨j,hj,n⟩ := D.extra_direction cf inside aff nz flat (neg_ne_zero.mpr one_ne_zero)
  exact ⟨⟨i,hi,by simpa [s] using p⟩,j,hj,by simpa [s] using n⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
