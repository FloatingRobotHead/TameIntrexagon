module
public import Foundations

/-!
# Edge stars in a triangulated disk

Projecting a star with at most one extra vertex into a closed half-plane
would put its interior edge on the boundary line. In the other direction,
two incident triangles already provide a planar neighborhood of the edge.
-/
@[expose] public section
namespace WeakSakuma.Tower.Complex
open Set Topology Function Filter
open scoped Classical
noncomputable section
namespace DiskEdge

abbrev P := ℝ × ℝ

/-- The planar open mapping theorem used in the local calculation. -/
def PlaneRule : Prop :=
  ∀ {f : P → P} {s : Set P} {p : P}, s ∈ 𝓝 p → ContinuousOn f s →
    InjOn f s → f '' s ∈ 𝓝 (f p)

variable {V : Type} [Fintype V] {K : Tower.Complex V}
  (coord : StandardDisk ≃ₜ ↥K.points) (op : PlaneRule)

def chart : ↥K.points → P :=
  _root_.Complex.equivRealProdCLM.toHomeomorph ∘ Subtype.val ∘ coord.symm

theorem emb : IsEmbedding (chart coord) :=
  _root_.Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp coord.symm.isEmbedding)

theorem local_chart (x : ↥K.points) (hx : ‖(coord.symm x).val‖ < 1) :
    Set.range (chart coord) ∈ 𝓝 (chart coord x) := by
  let h := _root_.Complex.equivRealProdCLM.toHomeomorph
  have m : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (coord.symm x).val :=
    Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball])
  have eq : Set.range (chart coord) = h '' Metric.closedBall (0 : ℂ) 1 := by
    change range (h ∘ Subtype.val ∘ coord.symm) = _
    rw [range_comp,coord.symm.surjective.range_comp,Subtype.range_val]
  rw [eq]
  exact h.isOpenMap.image_mem_nhds m

include op in
theorem open_at (x : ↥K.points) (hx : ‖(coord.symm x).val‖ < 1)
    {s : Set ↥K.points} (hs : s ∈ 𝓝 x) {f : ↥K.points → P}
    (c : Continuous f) (inj : InjOn f s) : f '' s ∈ 𝓝 (f x) := by
  let j := chart coord
  have ej : IsEmbedding j := emb coord
  haveI : Nonempty ↥K.points := ⟨x⟩
  let g := f ∘ invFun j
  have hj (y) : g (j y) = f y := congrArg f (leftInverse_invFun ej.injective y)
  have h : j '' s ∈ 𝓝 (j x) := by
    have k := ej.map_nhds_eq x
    rw [nhdsWithin_eq_nhds.mpr (local_chart coord x hx)] at k
    rw [← k]
    exact image_mem_map hs
  have cg : ContinuousOn g (j '' s) :=
    ej.isInducing.continuousOn_image_iff.mpr (by rw [show g ∘ j = f from funext hj]; exact c.continuousOn)
  have ig : InjOn g (j '' s) := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ k
    rw [hj,hj] at k
    exact congrArg j (inj ha hb k)
  have u := op h cg ig
  rw [image_image,show (fun y => g (j y)) = f from funext hj,hj] at u
  exact u

include coord op in
theorem disk_patch {s : Set P} {p : P} (nh : s ∈ 𝓝 p)
    (f : ↥s → ↥K.points) (cf : Continuous f) (inj : Injective f) :
    range f ∈ 𝓝 (f ⟨p,mem_of_mem_nhds nh⟩) := by
  let g (t : P) := if h : t ∈ s then chart coord (f ⟨t,h⟩) else (0:P)
  have eg (t : ↥s) : g t.val = chart coord (f t) := dif_pos t.property
  have cg : ContinuousOn g s := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show s.domRestrict g = chart coord ∘ f from funext eg]
    exact (emb coord).continuous.comp cf
  have ig : InjOn g s := by
    intro a ha b hb eq
    have h := (eg ⟨a,ha⟩).symm.trans (eq.trans (eg ⟨b,hb⟩))
    exact congrArg Subtype.val (inj ((emb coord).injective h))
  have m := op nh cg ig
  rw [show g p = _ from eg ⟨p,mem_of_mem_nhds nh⟩] at m
  have near := (emb coord).continuous.continuousAt.preimage_mem_nhds m
  refine mem_of_superset near ?_
  rintro x ⟨q,hq,e⟩
  exact ⟨⟨q,hq⟩,(emb coord).injective ((eg ⟨q,hq⟩).symm.trans e)⟩

include op in
theorem no_half {x : ↥K.points} (hx : ‖(coord.symm x).val‖ < 1)
    {s : Set ↥K.points} (hs : s ∈ 𝓝 x) {f : ↥K.points → P}
    (c : Continuous f) (inj : InjOn f s) (zero : (f x).2 = 0)
    (nn : ∀ y ∈ s, 0 ≤ (f y).2) : False := by
  have near := open_at coord op x hx hs c inj
  let p := fun t : ℝ => ((f x).1,-t)
  have cp : Continuous p := continuous_const.prodMk continuous_id.neg
  have p0 : p 0 = f x := by exact Prod.ext rfl (by simpa [p] using zero.symm)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ f '' s :=
    cp.continuousWithinAt (by rwa [p0])
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨y,hy,e⟩,ht⟩ := (h.and pos).exists
  have m := nn y hy
  rw [e] at m
  exact (neg_lt_zero.mpr ht).not_ge m

theorem from_all_but_one (x y : ↥K.points) (i : V) (same : ∀ j, j ≠ i → x.val j = y.val j) :
    x = y := by
  have h : ∑ j, x.val j = ∑ j, y.val j :=
    (K.total _ x.property).trans (K.total _ y.property).symm
  have eq : ∑ j ∈ Finset.univ.erase i, x.val j = ∑ j ∈ Finset.univ.erase i, y.val j :=
    Finset.sum_congr rfl (fun j hj => same j (Finset.mem_erase.mp hj).1)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => y.val j) (Finset.mem_univ i),eq] at h
  apply Subtype.ext
  funext j
  by_cases a : j = i
  · subst j
    exact add_left_cancel h
  exact same j a

def wings (K : Tower.Complex V) (i j : V) : Set V :=
  {k | k ≠ i ∧ k ≠ j ∧ ∃ y : ↥K.points, y.val i ≠ 0 ∧ y.val j ≠ 0 ∧ y.val k ≠ 0}

theorem coord_nhds (x : ↥K.points) (i : V) (h : x.val i ≠ 0) :
    ∀ᶠ y in 𝓝 x, y.val i ≠ 0 := by
  have c := (continuous_apply i).comp (continuous_subtype_val (p := fun x => x ∈ K.points))
  exact c.continuousAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h)

include op in
theorem two_wings (x : ↥K.points) (hx : ‖(coord.symm x).val‖ < 1)
    (i j : V) (ij : i ≠ j) (h : ∀ k, x.val k ≠ 0 ↔ k = i ∨ k = j) :
    ∃ a ∈ wings K i j, ∃ b ∈ wings K i j, a ≠ b := by
  let s := {y : ↥K.points | y.val i ≠ 0 ∧ y.val j ≠ 0}
  have hs : s ∈ 𝓝 x := (coord_nhds x i ((h i).mpr (.inl rfl))).and
    (coord_nhds x j ((h j).mpr (.inr rfl)))
  by_contra no
  have one : ∃ a : V, ∀ b ∈ wings K i j, b = a := by
    by_cases m : (wings K i j).Nonempty
    · obtain ⟨a,ha⟩ := m
      exact ⟨a,fun b hb => by_contra fun ne => no ⟨b,hb,a,ha,ne⟩⟩
    exact ⟨i,fun b hb => (m ⟨b,hb⟩).elim⟩
  obtain ⟨a,ha⟩ := one
  let f := fun y : ↥K.points => (y.val i,1 - (y.val i + y.val j))
  have ci : Continuous fun y : ↥K.points => y.val i := (continuous_apply i).comp continuous_subtype_val
  have cj : Continuous fun y : ↥K.points => y.val j := (continuous_apply j).comp continuous_subtype_val
  have cf : Continuous f := ci.prodMk (continuous_const.sub (ci.add cj))
  have eq : x.val i + x.val j = 1 := by
    rw [← Fintype.sum_eq_add i j ij (fun k hk => by_contra fun hn =>
      ((h k).mp hn).elim hk.1 hk.2)]
    exact K.total _ x.property
  apply no_half coord op hx hs cf _ (sub_eq_zero.mpr eq.symm)
  · intro y _
    apply sub_nonneg.mpr
    rw [← K.total _ y.property,← Finset.sum_pair ij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => K.nonneg _ y.property k)
  intro y hy z hz same
  have ei : y.val i = z.val i := congrArg Prod.fst same
  have ej : y.val j = z.val j := by
    have e : 1 - (y.val i + y.val j) = 1 - (z.val i + z.val j) := congrArg Prod.snd same
    linarith
  apply from_all_but_one y z a
  intro k ka
  by_cases ki : k = i
  · exact ki.symm ▸ ei
  by_cases kj : k = j
  · exact kj.symm ▸ ej
  have zero (u : ↥K.points) (hu : u ∈ s) : u.val k = 0 :=
    by_contra fun ne => ka (ha k ⟨ki,kj,u,hu.1,hu.2,ne⟩)
  exact (zero y hy).trans (zero z hz).symm

end DiskEdge
end
end WeakSakuma.Tower.Complex
end
