module
public import Triangulate
public import CircleNeighbors

/-!
# The simple graph of the marked circle

A simplex on the marked circle contains all of its faces. Consequently
every incident edge can be detected in arbitrarily small neighborhoods
of its vertex. The two local branches of the circle therefore determine
the full neighbor set.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
  {H : P.Rise f} (D : H.Triangulation)

def neighbor (i j : D.V) : Prop :=
  i ≠ j ∧ ∃ x ∈ range H.curve, x ∈ D.star i ∧ x ∈ D.star j

theorem neighbor_symm {i j : D.V} (h : D.neighbor i j) : D.neighbor j i := by
  obtain ⟨n,x,hx,hi,hj⟩ := h
  exact ⟨n.symm,x,hx,hj,hi⟩

def curveCoord (s : T) := (D.e.symm (H.curve s)).val

theorem curveCoord_embedding (em : IsClosedEmbedding H.curve) : IsEmbedding D.curveCoord :=
  IsEmbedding.subtypeVal.comp (D.e.symm.isEmbedding.comp em.isEmbedding)

theorem curveCoord_mem (s : T) : D.curveCoord s ∈ D.K.points :=
  (D.e.symm (H.curve s)).property

theorem curveCoord_small (s : T) : ({i | D.curveCoord s i ≠ 0} : Set D.V).ncard ≤ 2 :=
  D.mdim (D.e.symm (H.curve s)) (by rw [D.e.apply_symm_apply]; exact mem_range_self _)

theorem curve_face (s : T) (u : D.V → ℝ) (nn : ∀ i, 0 ≤ u i) (total : ∑ i, u i = 1)
    (sub : ∀ i, D.curveCoord s i = 0 → u i = 0) : ∃ t, D.curveCoord t = u := by
  let y : ↥D.K.points := ⟨u,D.K.face _ (D.curveCoord_mem s) u nn total sub⟩
  obtain ⟨W,hw⟩ := D.marked
  have supp := (hw (D.e.symm (H.curve s))).mp (by rw [D.e.apply_symm_apply]; exact mem_range_self _)
  obtain ⟨t,e⟩ := (hw y).mpr fun i hi => supp i (mt (sub i) hi)
  refine ⟨t,?_⟩
  unfold curveCoord
  rw [e,D.e.symm_apply_apply]

theorem curve_vertex (i : D.V) (mem : (D.star i ∩ range H.curve).Nonempty) :
    ∃ s, D.curveCoord s i = 1 ∧ ∀ j, j ≠ i → D.curveCoord s j = 0 := by
  classical
  obtain ⟨_,hx,t,rfl⟩ := mem
  have p : 0 < D.curveCoord t i := hx
  let u : D.V → ℝ := fun j => if j = i then 1 else 0
  have sub (j) (h : D.curveCoord t j = 0) : u j = 0 :=
    if_neg (fun e : j = i => p.ne' (e ▸ h))
  obtain ⟨s,e⟩ := D.curve_face t u (fun j => by unfold u; split <;> norm_num)
    (by simp [u]) sub
  exact ⟨s,by rw [e]; exact if_pos rfl,fun j n => by rw [e]; exact if_neg n⟩

theorem neighbor_iff_near (em : IsClosedEmbedding H.curve) {i : D.V} {s : T}
    (off : ∀ k, k ≠ i → D.curveCoord s k = 0) (j : D.V) :
    D.neighbor i j ↔ ∀ W ∈ 𝓝 s, ∃ t ∈ W, j ≠ i ∧
      0 < D.curveCoord t i ∧ 0 < D.curveCoord t j := by
  constructor
  · rintro ⟨n,_,⟨z,rfl⟩,hi,hj⟩ W hw
    have pi : 0 < D.curveCoord z i := hi
    have pj : 0 < D.curveCoord z j := hj
    rw [(D.curveCoord_embedding em).isInducing.nhds_eq_comap,mem_comap] at hw
    obtain ⟨U,hu,sub⟩ := hw
    let y (a : ℝ) := (1-a) • D.curveCoord s + a • D.curveCoord z
    have c : Continuous y :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have near : ∀ᶠ a : ℝ in 𝓝[>] 0, y a ∈ U :=
      c.continuousWithinAt (by simpa [y] using hu)
    have lo : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    have up : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,ha,l,r⟩ := (near.and (lo.and up)).exists
    have left (k) := mul_nonneg (sub_nonneg.mpr r.le) (D.K.nonneg _ (D.curveCoord_mem s) k)
    have nn (k) : 0 ≤ y a k :=
      add_nonneg (left k) (mul_nonneg l.le (D.K.nonneg _ (D.curveCoord_mem z) k))
    have tot : ∑ k, y a k = 1 := by
      simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,D.K.total _ (D.curveCoord_mem s),D.K.total _ (D.curveCoord_mem z)]
      ring
    have supp (k) (h : D.curveCoord z k = 0) : y a k = 0 := by
      have ne : k ≠ i := fun e => pi.ne' (e ▸ h)
      simp [y,h,off _ ne]
    obtain ⟨t,e⟩ := D.curve_face z (y a) nn tot supp
    refine ⟨t,sub (show D.curveCoord t ∈ U from e.symm ▸ ha),n.symm,?_⟩
    rw [e]
    exact ⟨add_pos_of_nonneg_of_pos (left i) (mul_pos l pi),
      add_pos_of_nonneg_of_pos (left j) (mul_pos l pj)⟩
  intro h
  obtain ⟨t,_,n,hi,hj⟩ := h univ univ_mem
  exact ⟨n.symm,H.curve t,mem_range_self _,hi,hj⟩

theorem valence
    (em : IsClosedEmbedding H.curve) (i : D.V) (mem : (D.star i ∩ range H.curve).Nonempty) :
    ∃ a b : D.V, a ≠ b ∧ ∀ j, D.neighbor i j ↔ j = a ∨ j = b := by
  obtain ⟨s,one,off⟩ := D.curve_vertex i mem
  have e := D.curveCoord_embedding em
  obtain ⟨a,b,ne,localBranches⟩ := circle_neighbors D.curveCoord e.continuous e.injective
    (fun t => D.K.nonneg _ (D.curveCoord_mem t)) (fun t => D.K.total _ (D.curveCoord_mem t))
    D.curveCoord_small i s one
  exact ⟨a,b,ne,fun j => (D.neighbor_iff_near em off j).trans (localBranches j)⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
