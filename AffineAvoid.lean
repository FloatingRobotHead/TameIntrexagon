module

public import Tame.FrameMap
public import Tame.LineFamily
public import PlaneAvoid

@[expose] public section

/-!
# Avoiding the inverse image of a compact totally disconnected set

If the two endpoints have distinct images, choose a two-dimensional
slice through them on which the affine map is injective. Cutting this
slice with a ball keeps the forbidden part compact. In the same-image
case the entire segment between the endpoints is free.
-/
namespace Tame
open Set Metric Topology
noncomputable section

private def sliceMap (x y z : Model.Point) : (ℝ × ℝ) →ᵃ[ℝ] Model.Point :=
  ((LinearMap.fst ℝ ℝ ℝ).smulRight (y-x) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (z-x)).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) x

private theorem slice_image (F : Model.Point →ᵃ[ℝ] Space) (x y z : Model.Point)
    (q : ℝ × ℝ) :
    F (sliceMap x y z q) = q.1 • (F y - F x) + q.2 • (F z - F x) + F x := by
  change F ((q.1 • (y-x) + q.2 • (z-x)) +ᵥ x) = _
  rw [F.map_vadd,vadd_eq_add,map_add,map_smul,map_smul,
    show F.linear (y-x) = F y - F x from F.linearMap_vsub y x,
    show F.linear (z-x) = F z - F x from F.linearMap_vsub z x]

private theorem inj_slice (F : Model.Point →ᵃ[ℝ] Space) {x y z : Model.Point}
    (diff : F x ≠ F y) (off : F z ∉ Ray.axisLine (F x) (F y - F x)) :
    Function.Injective (F ∘ sliceMap x y z) := by
  intro p q h
  simp only [Function.comp_apply,slice_image,add_left_inj] at h
  have e : (p.2-q.2) • (F z - F x) = (q.1-p.1) • (F y - F x) := by
    rw [sub_smul,sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, h, add_comm])
  have snd : p.2 = q.2 := by
    by_contra neg
    apply off
    apply Submodule.mem_span_singleton.mpr
    exact ⟨(p.2-q.2)⁻¹ * (q.1-p.1),by rw [mul_smul,← e,inv_smul_smul₀ (sub_ne_zero.mpr neg)]⟩
  rw [snd] at h
  exact Prod.ext ((smul_left_injective ℝ (sub_ne_zero.mpr diff.symm)) (add_right_cancel h)) snd

theorem affine_join
    {U : Set Model.Point} {A : Set Space} (F : Model.Point →ᵃ[ℝ] Space)
    (rank : ∀ P v, ¬ Set.range F ⊆ Ray.axisLine P v)
    (op : IsOpen U) (cv : Convex ℝ U) (hc : IsCompact A) (hd : IsTotallyDisconnected A)
    {x y : Model.Point} (hx : x ∈ U \ (F ⁻¹' A)) (hy : y ∈ U \ (F ⁻¹' A)) :
    JoinedIn (U \ (F ⁻¹' A)) x y := by
  by_cases eq : F x = F y
  · let V := U ∩ F ⁻¹' {F x}
    have convex : Convex ℝ V := cv.inter (Convex.affine_preimage F (convex_singleton _))
    have mx : x ∈ V := ⟨hx.1,rfl⟩
    have my : y ∈ V := ⟨hy.1,eq.symm⟩
    apply ((convex.isPathConnected ⟨x,mx⟩).joinedIn _ mx _ my).mono
    rintro z ⟨hz,h⟩
    exact ⟨hz,fun ha => hx.2 (show F x ∈ A from (show F z = F x from h) ▸ (show F z ∈ A from ha))⟩
  obtain ⟨_,⟨z,rfl⟩,off⟩ := Set.not_subset.mp (rank (F x) (F y - F x))
  let j := sliceMap x y z
  have cj : Continuous j := j.continuous_of_finiteDimensional
  have cf : Continuous (F ∘ j) := F.continuous_of_finiteDimensional.comp cj
  let V := j ⁻¹' U ∩ ball 0 2
  let B := (F ∘ j) ⁻¹' A ∩ closedBall 0 2
  have ov : IsOpen V := (op.preimage cj).inter isOpen_ball
  have cv' : Convex ℝ V := (cv.affine_preimage j).inter (convex_ball _ _)
  have cb : IsCompact B := (isCompact_closedBall _ _).inter_left (hc.isClosed.preimage cf)
  have db : IsTotallyDisconnected B := by
    apply isTotallyDisconnected_of_image cf.continuousOn (inj_slice F eq off)
    exact fun T sub => hd T (sub.trans (image_subset_iff.mpr (fun _ h => h.1)))
  have ax : j (0,0) = x := by
    change (0:ℝ) • (y-x) + (0:ℝ) • (z-x) + x = x
    simp
  have ay : j (1,0) = y := by
    change (1:ℝ) • (y-x) + (0:ℝ) • (z-x) + x = y
    simp
  have keep {q : ℝ × ℝ} (inside : q ∈ ball 0 2) (free : j q ∈ U \ (F ⁻¹' A)) :
      q ∈ V \ B := ⟨⟨free.1,inside⟩,fun bad => free.2 bad.1⟩
  have left : ((0,0) : ℝ × ℝ) ∈ V \ B :=
    keep (by norm_num [mem_ball,dist_zero_right,Prod.norm_def]) (by rw [ax]; exact hx)
  have right : ((1,0) : ℝ × ℝ) ∈ V \ B :=
    keep (by norm_num [mem_ball,dist_zero_right,Prod.norm_def]) (by rw [ay]; exact hy)
  have lift := (plane_join ov cv' cb db left right).map cj.continuousOn
  rw [ax,ay] at lift
  apply lift.mono
  rintro _ ⟨q,⟨⟨hu,hb⟩,free⟩,rfl⟩
  exact ⟨hu,fun ha => free ⟨ha,ball_subset_closedBall hb⟩⟩

theorem dense_compl_affine {A : Set Space} (F : Model.Point →ᵃ[ℝ] Space)
    (rank : ∀ P v, ¬ Set.range F ⊆ Ray.axisLine P v)
    (_hc : IsCompact A) (hd : IsTotallyDisconnected A) : Dense (F ⁻¹' A)ᶜ := by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨x,hx⟩
  obtain ⟨_,⟨y,rfl⟩,off⟩ := Set.not_subset.mp (rank (F x) 0)
  have diff : F y ≠ F x := fun eq => off (by rw [eq]; simp [Ray.axisLine])
  let g : ℝ → Model.Point := fun t => t • (y-x) + x
  have cg : Continuous g := (continuous_id.smul continuous_const).add continuous_const
  have z : g 0 = x := by simp [g]
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (cg.continuousAt (x := 0) (op.mem_nhds (show g 0 ∈ U by rwa [z])))
  have conn : IsPreconnected ((F ∘ g) '' Ioo a b) := isPreconnected_Ioo.image (F ∘ g)
    (F.continuous_of_finiteDimensional.comp cg).continuousOn
  by_contra bad
  have inc : (F ∘ g) '' Ioo a b ⊆ A := by
    rintro _ ⟨t,ht,rfl⟩
    exact by_contra (fun exc => bad ⟨g t,sub ht,exc⟩)
  obtain ⟨u,hu,hb'⟩ := exists_between hb
  have e : F (g u) = F (g 0) := hd _ inc conn
    (mem_image_of_mem _ (show u ∈ Ioo a b from ⟨ha.trans hu,hb'⟩))
    (mem_image_of_mem _ (show (0:ℝ) ∈ Ioo a b from ⟨ha,hb⟩))
  rw [z] at e
  change F (u • (y-x) +ᵥ x) = F x at e
  rw [F.map_vadd,vadd_eq_add,map_smul,
    show F.linear (y-x) = F y - F x from F.linearMap_vsub _ _,add_eq_right] at e
  exact (smul_ne_zero hu.ne' (sub_ne_zero.mpr diff)) e

end
end Tame
