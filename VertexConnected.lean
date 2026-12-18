module
public import TetraConnected

/-!
# Local dual connectivity around a vertex

Intersect an open vertex star with the interior, and then remove
the preimages of the projected edge lines. Each restriction preserves
preconnectedness by the corresponding local statement in a chart.
The remaining points in the star lie on triangles through the vertex
or in tetrahedra containing it.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Tower Radial Terminal Metric
noncomputable section

private theorem open_dense_patches {X : Type} [TopologicalSpace X] {A G : Set X}
    (op : IsOpen A) (conn : IsPreconnected A) (dense : Dense G)
    (patch : ∀ x ∈ A, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ (A ∩ G))) :
    IsPreconnected (A ∩ G) := by
  intro U V u v cover meetU meetV
  have closedCover : A ⊆ closure (A ∩ G ∩ U) ∪ closure (A ∩ G ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    intro x hx
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨y,hg,hy,ha⟩ := dense.inter_nhds_nonempty (inter_mem hw (op.mem_nhds hx))
    exact ⟨y,hy,ha,hg⟩
  have hit (T : Set X) (h : (A ∩ G ∩ T).Nonempty) :
      (A ∩ closure (A ∩ G ∩ T)).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx.1.1,subset_closure hx⟩
  obtain ⟨x,hx,hU,hV⟩ := isPreconnected_closed_iff.mp conn _ _ isClosed_closure
    isClosed_closure closedCover (hit _ meetU) (hit _ meetV)
  obtain ⟨W,hw,c⟩ := patch x hx
  have near (T : Set X) (h : x ∈ closure (A ∩ G ∩ T)) :
      (W ∩ (A ∩ G) ∩ T).Nonempty := by
    obtain ⟨y,hy,hg,ht⟩ := mem_closure_iff_nhds.mp h W hw
    exact ⟨y,⟨hy,hg⟩,ht⟩
  obtain ⟨y,⟨_,hg⟩,h⟩ := c U V u v (inter_subset_right.trans cover) (near _ hU) (near _ hV)
  exact ⟨y,hg,h⟩

private theorem vertex_slice {X Y : Type} [TopologicalSpace X] [MetricSpace Y]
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

private theorem patch_interior (cf : Continuous F) (charts : HasBoundaryCharts H.interiorSetᶜ)
    {A : Set H.B.X} (op : IsOpen A) (conn : IsPreconnected A) :
    IsPreconnected (A ∩ H.interiorSet) := by
  apply open_dense_patches op conn (H.interior_dense charts)
  intro x ha
  by_cases hx : x ∈ H.interiorSet
  · obtain ⟨e,src,_⟩ := P.local_projection cf H.r.q x hx
    apply vertex_slice e src univ
    · filter_upwards [op.mem_nhds ha,(H.interior_open cf).mem_nhds hx] with y ay hy
      exact iff_of_true ⟨ay,hy⟩ (mem_univ _)
    intro r _
    rw [inter_univ]
    exact (convex_ball _ _).isPreconnected
  obtain ⟨e,src,base⟩ := charts x hx
  apply vertex_slice e src {y | 0 < y.val.2} _ (fun r _ => Frontier.Sector.cap_preconnected _ r)
  filter_upwards [op.mem_nhds ha,e.open_source.mem_nhds src] with y ay hy
  have h : y ∉ H.interiorSet ↔ (e y).val.2 = 0 := base y hy
  exact ⟨fun a => lt_of_le_of_ne (e y).property (fun p => h.mpr p.symm a.2),
    fun p => ⟨ay,Classical.byContradiction (fun a => (show 0 < (e y).val.2 from p).ne' (h.mp a))⟩⟩

theorem patch_lines {I : Type} [Fintype I] (cf : Continuous F)
    (charts : HasBoundaryCharts H.interiorSetᶜ) {A : Set H.B.X}
    (op : IsOpen A) (conn : IsPreconnected A) (a b : I → R3) :
    IsPreconnected (A ∩ {x : H.B.X | x ∈ H.interiorSet ∧
      ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i}) := by
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q x) = a i + t • b i}
  have eq : A ∩ G = (A ∩ H.interiorSet) ∩ G :=
    Set.ext fun x => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq]
  have opened := op.inter (H.interior_open cf)
  apply open_dense_patches opened (H.patch_interior cf charts op conn)
    (H.interior_lines_dense cf charts a b)
  intro x hx
  obtain ⟨e,src,eq⟩ := P.local_projection cf H.r.q x hx.2
  apply vertex_slice e src {z | ¬ ∃ i : I, ∃ t : ℝ, z = a i + t • b i} _
    (fun r hr => no_lines a b _ hr)
  filter_upwards [opened.mem_nhds hx] with y hy
  have h : P.e (H.r.q y) = e y := congrFun eq y
  change y ∈ A ∩ H.interiorSet ∧ y ∈ H.interiorSet ∧ (¬ ∃ i : I, ∃ t : ℝ, P.e (H.r.q y) = a i + t • b i) ↔ (¬ ∃ i : I, ∃ t : ℝ, e y = a i + t • b i)
  rw [h,and_iff_right hy,and_iff_right hy.2]

end Presentation.Rise

private theorem line_through_pair {V : Type} [Fintype V] (v : V → R3) (u : V → ℝ)
    (total : ∑ i, u i = 1) {a b : V} (sub : {i | u i ≠ 0} ⊆ {a,b}) :
    ∑ i, u i • v i = v a + u b • (v b - v a) := by
  have diff : (∑ i, u i • v i) - v a = ∑ i, u i • (v i - v a) := by
    simp [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total]
  rw [add_comm,← sub_eq_iff_eq_add,diff]
  apply Finset.sum_eq_single b
  · intro i _ ne
    by_cases e : u i = 0
    · simp [e]
    have eq : i = a := (show i = a ∨ i = b from sub e).resolve_right ne
    simp [eq]
  simp

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {m : ℤ} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    {H : P.Rise f} (D : H.Triangulation)

private theorem three_stars_at (u : D.V) {v : D.V → R3}
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (x : H.B.X) (xu : x ∈ D.star u) (off : ¬ ∃ i : D.V × D.V, ∃ t : ℝ,
      P.e (H.r.q x) = v i.1 + t • (v i.2 - v i.1)) :
    ∃ t : Overlap D.star 3, u ∈ t.val ∧ ∀ i ∈ t.val, x ∈ D.star i := by
  classical
  have ge : 3 ≤ {i | x ∈ D.star i}.ncard := by
    rw [D.support_eq]
    by_contra! lt
    obtain ⟨i,_⟩ := D.K.star_exists D.e x
    obtain ⟨a,b,sub⟩ := pair_cover _ i (Nat.le_of_lt_succ lt)
    apply off
    have eq := aff (D.e.symm x)
    rw [D.e.apply_symm_apply] at eq
    exact ⟨(a,b),_,eq.trans (line_through_pair v _ (D.K.total _ (D.e.symm x).property) sub)⟩
  let S := {i | x ∈ D.star i}
  have hu : u ∈ S := xu
  have size : 2 ≤ (S \ {u}).ncard := by
    have eq := Set.ncard_diff_singleton_add_one hu (toFinite S)
    change 3 ≤ S.ncard at ge
    omega
  obtain ⟨T,sub,h⟩ := Set.exists_subset_card_eq size
  let t := insert u (Set.toFinite T).toFinset
  have mem : u ∉ T := fun a => (sub a).2 rfl
  have ct : t.card = 3 := by
    rw [Set.ncard_eq_toFinset_card] at h
    have notmem : u ∉ (Set.toFinite T).toFinset := fun z => mem (by simpa only [Set.Finite.mem_toFinset] using z)
    unfold t
    rw [Finset.card_insert_of_notMem notmem,h]
  have stars : ∀ i ∈ t, x ∈ D.star i := by
    intro i hi
    simp only [t,Finset.mem_insert,Set.Finite.mem_toFinset] at hi
    rcases hi with rfl|h
    · exact xu
    exact (sub h).1
  exact ⟨⟨t,ct,x,stars⟩,Finset.mem_insert_self _ _,stars⟩

theorem vertex_connected (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) (u : D.V) :
    ∀ w : {s : Overlap D.star 4 // u ∈ s.val} → Bit,
      (∀ i j, (∃ t : Overlap D.star 3, u ∈ t.val ∧ t.val ⊆ i.val.val ∧ t.val ⊆ j.val.val) →
        w i = w j) → ∀ i j, w i = w j := by
  classical
  intro w same i j
  obtain ⟨v,aff⟩ := (D.project_cells cf ad).1
  let a := fun p : D.V × D.V => v p.1
  let b := fun p : D.V × D.V => v p.2 - v p.1
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ p : D.V × D.V, ∃ t : ℝ, P.e (H.r.q x) = a p + t • b p}
  have conn : IsPreconnected (D.star u ∩ G) :=
    H.patch_lines cf charts (D.K.star_open D.e u) (D.K.star_preconnected D.e u) a b
  have dense : Dense G := H.interior_lines_dense cf charts a b
  let group (f : {s : Overlap D.star 4 // u ∈ s.val} → Prop) :=
    ⋃ s : {s // f s}, {x : H.B.X | ∀ k, x ∈ D.star k → k ∈ s.val.val.val}
  have closed (f) : IsClosed (group f) := by
    apply isClosed_iUnion_of_finite
    intro s
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply mem_of_superset (D.stars_near x)
    exact fun y hy h => hx fun k hk => h k (hy k hk)
  have hit (f) (s) (hs : f s) : (D.star u ∩ G ∩ group f).Nonempty := by
    obtain ⟨x,hx⟩ := s.val.property.2
    obtain ⟨y,hg,hy⟩ := dense.inter_nhds_nonempty (D.stars_near x)
    obtain ⟨t,ht⟩ := D.point_coface (D.pure cf ad charts) y
    have sub : s.val.val ⊆ t.val := fun k hk => ht k (hy k (hx k hk))
    have eq : s.val = t := Subtype.ext (Finset.eq_of_subset_of_card_le sub
      (by rw [s.val.property.1,t.property.1]))
    subst t
    exact ⟨y,⟨hy u (hx u s.property),hg⟩,mem_iUnion.mpr ⟨⟨s,hs⟩,ht⟩⟩
  let A := fun s => w s = w i
  let B := fun s => w s ≠ w i
  have cover : D.star u ∩ G ⊆ group A ∪ group B := by
    intro x hx
    obtain ⟨s,hs⟩ := D.point_coface (D.pure cf ad charts) x
    let z : {s : Overlap D.star 4 // u ∈ s.val} := ⟨s,hs u hx.1⟩
    by_cases e : w z = w i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z,e⟩,hs⟩)
    exact Or.inr (mem_iUnion.mpr ⟨⟨z,e⟩,hs⟩)
  by_contra ne
  obtain ⟨x,hg,p,q⟩ := isPreconnected_closed_iff.mp conn _ _ (closed A) (closed B) cover
    (hit A i rfl) (hit B j (Ne.symm ne))
  obtain ⟨s,hs⟩ := mem_iUnion.mp p
  obtain ⟨z,hz⟩ := mem_iUnion.mp q
  obtain ⟨t,tu,ht⟩ := D.three_stars_at u aff x hg.1 hg.2.2
  have eq := same s.val z.val ⟨t,tu,fun k hk => hs k (ht k hk),fun k hk => hz k (ht k hk)⟩
  exact z.property (eq.symm.trans s.property)

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
