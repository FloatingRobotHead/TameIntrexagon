module
public import EdgeView
public import EdgeLink

/-!
# Connected sets of normal directions at a boundary point

An ambient interior cap in a half-space chart is connected. The zero
normal direction is excluded from its projection by openness. All
directions in the local sector are limits of directions on that cap.
-/
@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Function Filter Metric
noncomputable section

def sector (S : Set Plane) : Set ↥fullPlane.unit := {s | s.val ∈ S}

namespace Sector

def cap (x : HalfSpace3) (r : ℝ) : Set HalfSpace3 :=
  ball x r ∩ {y | 0 < y.val.2}

theorem cap_preconnected (x : HalfSpace3) (r : ℝ) : IsPreconnected (cap x r) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have eq : Subtype.val '' cap x r =
      ball x.val r ∩ {y : Plane × ℝ | 0 < y.2} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz.1,hz.2⟩
    intro h
    exact ⟨⟨y,le_of_lt (show 0 < y.2 from h.2)⟩,⟨h.1,h.2⟩,rfl⟩
  rw [eq]
  exact ((convex_ball _ _).inter
    (convex_halfSpace_gt (LinearMap.snd ℝ Plane ℝ).isLinear 0)).isPreconnected

theorem closure_cap (x : HalfSpace3) (r : ℝ) : ball x r ⊆ closure (cap x r) := by
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ε (r - dist y x) / 2
  have pos : 0 < min ε (r - dist y x) := lt_min hε (sub_pos.mpr (mem_ball.mp hy))
  have ht : 0 < t := half_pos pos
  have lt : t < min ε (r - dist y x) := half_lt_self pos
  let z : HalfSpace3 := ⟨(y.val.1,y.val.2+t),add_nonneg y.property ht.le⟩
  have d : dist y z = t := by
    rw [Subtype.dist_eq,Prod.dist_eq]
    change max (dist y.val.1 y.val.1) (dist y.val.2 (y.val.2+t)) = t
    rw [dist_self,Real.dist_eq,sub_add_cancel_left,abs_neg,abs_of_pos ht,max_eq_right ht.le]
  have hr : dist z x < r := by
    apply lt_of_le_of_lt (dist_triangle z y x)
    rw [dist_comm z y,d]
    exact (lt_sub_iff_add_lt.mp (lt.trans_le (min_le_right _ _)))
  exact ⟨z,⟨mem_ball.mpr hr,add_pos_of_nonneg_of_pos y.property ht⟩,
    d.trans_lt (lt.trans_le (min_le_left _ _))⟩

variable {E : Set R3} {m : R3}

/-- Near the marked point there is a preconnected set in the ambient
interior, arbitrarily small, whose closure contains a relative neighborhood. -/
theorem chart_cap (hm : m ∈ E)
    (chart : BoundaryChartAt ((Subtype.val : ↥E → R3) ⁻¹' (interior E)ᶜ) ⟨m,hm⟩)
    {G : Set R3} (g : G ∈ 𝓝 m) :
    ∃ C : Set R3, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ interior E ∩ G ∧
      ∀ᶠ z in 𝓝 m, z ∈ E → z ∈ closure C := by
  let a : ↥E := ⟨m,hm⟩
  obtain ⟨e,src,base⟩ := chart
  let v := (Subtype.val : ↥E → R3) ∘ e.symm
  have cv (z) (h : z ∈ e.target) : ContinuousAt v z :=
    continuousAt_subtype_val.comp (e.continuousAt_symm h)
  have same : v (e a) = m := congrArg Subtype.val (e.left_inv src)
  have tgt := e.map_source src
  have g' : v ⁻¹' G ∈ 𝓝 (e a) := cv _ tgt (show G ∈ 𝓝 (v (e a)) from same.symm ▸ g)
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds tgt) g')
  let D := cap (e a) r
  have dne : D.Nonempty := Set.Nonempty.of_closure ⟨e a,closure_cap _ _ (mem_ball_self pos)⟩
  refine ⟨v '' D,dne.image v,(cap_preconnected _ _).image v
    (fun z hz => (cv _ (sub hz.1).1).continuousWithinAt),?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨ht,hg⟩ := sub hz.1
    refine ⟨?_,hg⟩
    by_contra no
    have eq := (base _ (e.map_target ht)).mp no
    rw [e.right_inv ht] at eq
    exact (show 0 < z.val.2 from hz.2).ne' eq
  have near : e.source ∩ e ⁻¹' ball (e a) r ∈ 𝓝 a :=
    inter_mem (e.open_source.mem_nhds src) (e.continuousAt src (ball_mem_nhds _ pos))
  obtain ⟨δ,hδ,mem⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds m hδ] with z hz h
  let b := (⟨z,h⟩ : ↥E)
  have bh : b ∈ ball a δ := hz
  obtain ⟨s,t⟩ := mem bh
  have zc : v (e b) ∈ closure (v '' D) :=
    mem_closure_image (cv _ (e.map_source s)) (closure_cap _ _ t)
  have eq : v (e b) = z := congrArg Subtype.val (e.left_inv s)
  rwa [eq] at zc

variable {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}

theorem interior_normal (op : IsOpenMap q)
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S) :
    ∀ᶠ x in 𝓝 m, x ∈ interior E → q (x-m) ∈ interior S := by
  filter_upwards [near.eventually_nhds] with x hx h
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset ((op.comp (isOpenMap_sub_right m)).image_mem_nhds
    (inter_mem (mem_interior_iff_mem_nhds.mp h) hx))
  rintro _ ⟨z,⟨h₁,h₂⟩,rfl⟩
  exact h₂.mp h₁

theorem zero_not_interior (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    (bd : m ∉ interior E) : (0 : Plane) ∉ interior S := by
  intro inS
  have c : Continuous (fun z => q (z-m)) :=
    q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have g : (fun z => q (z-m)) ⁻¹' S ∈ 𝓝 m :=
    c.continuousAt (show S ∈ 𝓝 (q (m-m)) by simpa using mem_interior_iff_mem_nhds.mp inS)
  apply bd
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near,g] with z hz h using hz.mpr h

def unitDir (p : Plane) := ‖p‖⁻¹ • p

theorem cont_unitDir {p : Plane} (h : p ≠ 0) : ContinuousAt unitDir p :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id

theorem unitDir_norm {p : Plane} (h : p ≠ 0) : ‖unitDir p‖ = 1 := by
  rw [unitDir,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitDir_mem
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    {p : Plane} (h : p ≠ 0) (hp : p ∈ interior S) :
    ∃ v ∈ interior (sector S), v.val = unitDir p := by
  let v : ↥fullPlane.unit := ⟨unitDir p,mem_univ _,unitDir_norm h⟩
  have pos := norm_pos_iff.mpr h
  let f := fun w : ↥fullPlane.unit => ‖p‖ • w.val
  have cf : Continuous f := by unfold f; fun_prop
  have eq : f v = p := smul_inv_smul₀ pos.ne' p
  have sub : f ⁻¹' interior S ⊆ sector S := fun w hw =>
    (hom _ _ pos).mp (interior_subset hw)
  exact ⟨v,interior_maximal sub (isOpen_interior.preimage cf)
    (show f v ∈ interior S by rwa [eq]),rfl⟩

theorem dir_limit (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    {C : Set R3} (cl : ∀ᶠ z in 𝓝 m, z ∈ E → z ∈ closure C) :
    Subtype.val '' sector S ⊆ closure ((fun x => unitDir (q (x-m))) '' C) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw⟩ := onto v.val
  have lim : Tendsto (fun t : ℝ => m+t • w) (𝓝[>] 0) (𝓝 m) := by
    have c : Continuous (fun t : ℝ => m+t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ct : Tendsto (fun t : ℝ => m+t • w) (𝓝[>] 0) (𝓝 (m+(0:ℝ) • w)) :=
      c.continuousWithinAt
    rwa [zero_smul,add_zero] at ct
  obtain ⟨t,ht,a,b⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t > 0 from self_mem_nhdsWithin).and
    (lim.eventually (near.and cl)) |>.exists
  have eq : q (m+t • w-m) = t • v.val := by rw [add_sub_cancel_left,map_smul,hw]
  have mem : m + t • w ∈ closure C := b (a.mpr (eq.symm ▸ (hom _ _ ht).mpr hv))
  have n : ‖v.val‖ = 1 := v.property.2
  have sz : ‖q (m+t • w-m)‖ = t := by rw [eq,norm_smul_of_nonneg ht.le,n,mul_one]
  have nonzero := norm_pos_iff.mp (sz.symm ▸ ht : 0 < ‖q (m+t • w-m)‖)
  have ct : ContinuousAt (fun x => unitDir (q (x-m))) (m+t • w) :=
    (cont_unitDir nonzero).comp (f := fun x => q (x-m))
      (q.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).continuousAt
  have c := mem_closure_image ct mem
  have res : unitDir (q (m+t • w-m)) = v.val := by
    rw [unitDir,sz,eq,inv_smul_smul₀ ht.ne']
  exact res ▸ c

end Sector

open Sector

/-- A cone model at a half-space boundary point has connected angular
section and contains a nonempty relatively open arc. -/
theorem sector_connected {E : Set R3} {m : R3} {q : R3 →ₗ[ℝ] Plane} {S : Set Plane}
    (op : IsOpenMap q) (onto : Surjective q)
    (hom : ∀ x : Plane, ∀ t : ℝ, 0 < t → (t • x ∈ S ↔ x ∈ S))
    (near : ∀ᶠ z in 𝓝 m, z ∈ E ↔ q (z-m) ∈ S)
    (hm : m ∈ E) (bd : m ∉ interior E)
    (chart : BoundaryChartAt ((Subtype.val : ↥E → R3) ⁻¹' (interior E)ᶜ) ⟨m,hm⟩) :
    IsPreconnected (sector S) ∧ (interior (sector S)).Nonempty := by
  obtain ⟨C,ne,pc,sub,cl⟩ := chart_cap hm chart
    (G := {x | x ∈ interior E → q (x-m) ∈ interior S}) (interior_normal op near)
  have inS (x) (h : x ∈ C) : q (x-m) ∈ interior S := (sub h).2 (sub h).1
  have nz (x) (h : x ∈ C) : q (x-m) ≠ 0 :=
    fun e => zero_not_interior near bd (e ▸ inS x h)
  let u := fun x => unitDir (q (x-m))
  have c : ContinuousOn u C := fun x hx =>
    ((cont_unitDir (nz x hx)).comp (f := fun x => q (x-m))
      (q.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)).continuousAt).continuousWithinAt
  constructor
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    refine (pc.image u c).subset_closure ?_ (dir_limit onto hom near cl)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,e⟩ := unitDir_mem hom (nz x hx) (inS x hx)
    exact ⟨v,interior_subset hv,e⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨v,hv,_⟩ := unitDir_mem hom (nz x hx) (inS x hx)
  exact ⟨v,hv⟩

end
end WeakSakuma.Frontier
end
