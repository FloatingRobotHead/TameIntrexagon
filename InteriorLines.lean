module
public import NoLines
public import ChartPatch

/-!
# Avoiding projected lines in the interior of the terminal space

The interior is dense and preconnected. In the interior the projection
is a local chart, and avoiding finitely many lines preserves these two
properties. The argument uses open balls and open half-balls in charts.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Filter Radial Metric
noncomputable section

private theorem preconnected_dense_patches {X : Type} [TopologicalSpace X]
    {A G : Set X} (conn : IsPreconnected A) (sub : G ⊆ A) (dense : Dense G)
    (patch : ∀ x ∈ A, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ G)) : IsPreconnected G := by
  intro U V u v cover meetU meetV
  have closedCover : A ⊆ closure (G ∩ U) ∪ closure (G ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover,
      dense.closure_eq]
    exact subset_univ _
  have hit (T : Set X) (h : (G ∩ T).Nonempty) : (A ∩ closure (G ∩ T)).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,sub hx.1,subset_closure hx⟩
  obtain ⟨x,hx,hU,hV⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_closure
    isClosed_closure closedCover (hit _ meetU) (hit _ meetV)
  obtain ⟨W,hw,c⟩ := patch x hx
  have near (T : Set X) (h : x ∈ closure (G ∩ T)) : (W ∩ G ∩ T).Nonempty := by
    obtain ⟨y,hy,hg,ht⟩ := mem_closure_iff_nhds.mp h W hw
    exact ⟨y,⟨hy,hg⟩,ht⟩
  obtain ⟨y,⟨_,hg⟩,h⟩ := c U V u v (inter_subset_right.trans cover) (near _ hU) (near _ hV)
  exact ⟨y,hg,h⟩

private theorem chart_slice {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
    {x : X} {G : Set X} (e : OpenPartialHomeomorph X Y) (src : x ∈ e.source) (T : Set Y)
    (reg : ∀ᶠ y in 𝓝 x, y ∈ G ↔ e y ∈ T)
    (conn : ∀ r : ℝ, 0 < r → IsPreconnected (ball (e x) r ∩ T)) :
    ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ G) := by
  let A := {y | y ∈ G ↔ e y ∈ T}
  have tgt := e.map_source src
  have n : e.symm ⁻¹' A ∈ 𝓝 (e x) :=
    e.continuousAt_symm tgt (show A ∈ 𝓝 (e.symm (e x)) by rw [e.left_inv src]; exact reg)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds tgt) n)
  let W := e.source ∩ e ⁻¹' ball (e x) r
  have hw : W ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds src)
    (e.continuousAt src (ball_mem_nhds _ hr))
  have eq : W ∩ G = e.symm '' (ball (e x) r ∩ T) := by
    ext y
    constructor
    · rintro ⟨⟨s,b⟩,g⟩
      have h : e.symm (e y) ∈ A := (sub b).2
      rw [e.left_inv s] at h
      exact ⟨e y,⟨b,h.mp g⟩,e.left_inv s⟩
    rintro ⟨z,⟨b,t⟩,rfl⟩
    obtain ⟨s,h⟩ := sub b
    have h' : e.symm z ∈ A := h
    exact ⟨⟨e.map_target s,show e (e.symm z) ∈ ball (e x) r by rwa [e.right_inv s]⟩,
      h'.mpr (by rwa [e.right_inv s])⟩
  refine ⟨W,hw,?_⟩
  rw [eq]
  exact (conn r hr).image e.symm (e.continuousOn_invFun.mono fun _ h => (sub h.1).1)

namespace Presentation.Rise
variable {F : Domain → R3} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    (H : P.Rise f)

theorem interior_dense (charts : HasBoundaryCharts H.interiorSetᶜ) : Dense H.interiorSet := by
  intro x
  exact mem_closure_iff_nhds.mpr fun _ h => H.interior_near charts h

theorem interior_preconnected (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ) :
    IsPreconnected H.interiorSet := by
  letI : CompactSpace ↥H.L.block := isCompact_iff_compactSpace.mp H.L.compact
  letI : ConnectedSpace H.B.X := H.last.connected H.cg
  apply preconnected_dense_patches isPreconnected_univ (subset_univ _) (H.interior_dense charts)
  intro x _
  by_cases hx : x ∈ H.interiorSet
  · obtain ⟨e,src,_⟩ := P.local_projection cf H.r.q x hx
    apply chart_slice e src univ
    · filter_upwards [(H.interior_open cf).mem_nhds hx] with y hy
      exact iff_of_true hy (mem_univ _)
    intro r _
    rw [inter_univ]
    exact (convex_ball _ _).isPreconnected
  obtain ⟨e,src,base⟩ := charts x hx
  apply chart_slice e src {y | 0 < y.val.2} _ (fun r _ => Frontier.Sector.cap_preconnected _ r)
  filter_upwards [e.open_source.mem_nhds src] with y hy
  have h : y ∉ H.interiorSet ↔ (e y).val.2 = 0 := base y hy
  exact ⟨fun a => lt_of_le_of_ne (e y).property (fun p => h.mpr p.symm a),
    fun p => Classical.byContradiction (fun a => (show 0 < (e y).val.2 from p).ne' (h.mp a))⟩

variable {I : Type} [Fintype I]

theorem interior_lines_dense (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (a b : I → R3) : Dense {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i} := by
  apply dense_iff_inter_open.mpr
  intro U op ne
  obtain ⟨x,hx,xi⟩ := (H.interior_dense charts).inter_open_nonempty U op ne
  have near := H.projection_open cf xi
    (inter_mem (op.mem_nhds hx) ((H.interior_open cf).mem_nhds xi))
  obtain ⟨_,⟨y,⟨u,h⟩,rfl⟩,free⟩ := mem_closure_iff_nhds.mp (lines_dense a b _) _ near
  exact ⟨y,u,h,free⟩

theorem interior_lines (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    (a b : I → R3) : IsPreconnected {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i} := by
  apply preconnected_dense_patches (H.interior_preconnected cf charts) (show {x : H.B.X | x ∈ H.interiorSet ∧ ¬∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i} ⊆ H.interiorSet from fun _ h => h.1)
    (H.interior_lines_dense cf charts a b)
  intro x hx
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx
  apply chart_slice e src {z | ¬ ∃ i : I, ∃ t : ℝ, z = a i + t • b i} _
    (fun r hr => no_lines a b _ hr)
  filter_upwards [(H.interior_open cf).mem_nhds hx] with y hy
  have h : P.e (H.r.q y) = e y := congrFun eq y
  simp only [hy,true_and,h]

end Presentation.Rise
end
end WeakSakuma
end
