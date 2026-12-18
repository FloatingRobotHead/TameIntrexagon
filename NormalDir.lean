module
public import EdgeView

/-!
# Compactness of the normalized link and projection to transverse rays

Joining the normalized point to both ends of the edge with equal
weights gives a closed membership test. A homogeneous injection on
the cone is injective after radial normalization on this compact link.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Function Topology Frontier
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

open scoped Classical in
def edgeThird (i w : A.V) (p : A.V → ℝ) (j : A.V) : ℝ :=
  p j / 3 + (if j = i then 1 / 3 else 0) + (if j = w then 1 / 3 else 0)

theorem edgeThird_cont (i w : A.V) : Continuous (A.edgeThird i w) := by
  refine continuous_pi fun j => ?_
  unfold edgeThird
  fun_prop

variable {i w : A.V} {p : A.V → ℝ}

theorem edgeThird_support (hp : p ∈ A.K.points) : showsFace i w p (A.edgeThird i w p) := by
  classical
  intro j
  have pos := A.K.nonneg _ hp j
  by_cases hi : j = i
  · subst j
    simp [edgeThird]
    split <;> linarith
  by_cases hw : j = w
  · subst j
    simp [edgeThird,hi]
    linarith
  simp [edgeThird,hi,hw]

theorem normalized_mem (hp : p ∈ Frontier.normalized A.K i w) : p ∈ A.K.points := by
  obtain ⟨y,hy⟩ := hp.1.2.2.2
  exact A.K.face _ y.property _ hp.1.2.2.1 hp.2 (fun j h => ((hy j).mp h).2.2)

theorem edgeThird_mem (hp : p ∈ Frontier.normalized A.K i w) : A.edgeThird i w p ∈ A.K.points := by
  classical
  obtain ⟨y,hy⟩ := hp.1.2.2.2
  apply A.K.face _ y.property
  · intro j
    have pos := hp.1.2.2.1 j
    unfold edgeThird
    split <;> split <;> linarith
  · simp [edgeThird,Finset.sum_add_distrib,div_eq_mul_inv,← Finset.sum_mul,hp.2]
    norm_num
  · exact fun j hj => (A.edgeThird_support (A.normalized_mem hp) j).mpr ((hy j).mp hj)

theorem normalized_iff :
    p ∈ Frontier.normalized A.K i w ↔ p ∈ A.K.points ∧ p i = 0 ∧ p w = 0 ∧ A.edgeThird i w p ∈ A.K.points := by
  constructor
  · exact fun h => ⟨A.normalized_mem h,h.1.1,h.1.2.1,A.edgeThird_mem h⟩
  rintro ⟨hp,hi,hw,h⟩
  exact ⟨⟨hi,hw,A.K.nonneg _ hp,⟨_,h⟩,A.edgeThird_support hp⟩,A.K.total _ hp⟩

theorem normalized_compact : IsCompact (Frontier.normalized A.K i w) := by
  have eq : Frontier.normalized A.K i w = A.K.points ∩
      ({p | p i = 0} ∩ ({p | p w = 0} ∩ A.edgeThird i w ⁻¹' A.K.points)) :=
    Set.ext fun _ => A.normalized_iff
  rw [eq]
  exact A.K.compact.inter_right ((isClosed_eq (continuous_apply i) continuous_const).inter
    ((isClosed_eq (continuous_apply w) continuous_const).inter
      (A.K.compact.isClosed.preimage (A.edgeThird_cont i w))))

def ray (i : A.V) (q : R3 →ₗ[ℝ] Plane) (p : A.V → ℝ) : Plane :=
  ‖A.dir i q p‖⁻¹ • A.dir i q p

theorem dir_scale (i : A.V) (q : R3 →ₗ[ℝ] Plane) (c : ℝ) (p : A.V → ℝ) :
    A.dir i q (c • p) = c • A.dir i q p := by
  simp only [dir,point,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_smul,
    ← Finset.smul_sum,← smul_sub,map_smul]

theorem dir_cont (i : A.V) (q : R3 →ₗ[ℝ] Plane) : Continuous (A.dir i q) :=
  q.continuous_of_finiteDimensional.comp
    (A.point_continuous.sub ((continuous_finsetSum _ (fun j _ => continuous_apply j)).smul
      continuous_const))

variable {q : R3 →ₗ[ℝ] Plane} (ne : i ≠ w) (h : (cone A.K i w).Nonempty)
    (inj : Set.InjOn (A.dir i q) (cone A.K i w))
include ne h inj

theorem dir_norm_pos (hp : p ∈ Frontier.normalized A.K i w) : 0 < ‖A.dir i q p‖ := by
  apply norm_pos_iff.mpr
  intro eq
  have z : A.dir i q (0 : A.V → ℝ) = 0 := by simp [dir,point]
  have e := inj hp.1 (cone_zero ne h) (eq.trans z.symm)
  have total := hp.2
  simp [e] at total

theorem ray_norm (hp : p ∈ Frontier.normalized A.K i w) : ‖A.ray i q p‖ = 1 := by
  have pos := A.dir_norm_pos ne h inj hp
  rw [ray,norm_smul_of_nonneg (inv_pos.mpr pos).le,inv_mul_cancel₀ pos.ne']

theorem ray_inj : Set.InjOn (A.ray i q) (Frontier.normalized A.K i w) := by
  intro p hp r hr eq
  have pp := A.dir_norm_pos ne h inj hp
  have pr := A.dir_norm_pos ne h inj hr
  have scaled : ‖A.dir i q p‖⁻¹ • p = ‖A.dir i q r‖⁻¹ • r := by
    apply inj (cone_smul p hp.1 _ (inv_pos.mpr pp)) (cone_smul r hr.1 _ (inv_pos.mpr pr))
    rw [A.dir_scale,A.dir_scale]
    exact eq
  have e : ‖A.dir i q p‖⁻¹ = ‖A.dir i q r‖⁻¹ := by
    have sum := congrArg (fun u : A.V → ℝ => ∑ j, u j) scaled
    simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hp.2,hr.2,mul_one] using sum
  rw [← e] at scaled
  exact smul_right_injective (A.V → ℝ) (inv_pos.mpr pp).ne' scaled

theorem ray_emb :
    IsClosedEmbedding (fun p : ↥(Frontier.normalized A.K i w) => A.ray i q p.val) := by
  letI : CompactSpace ↥(Frontier.normalized A.K i w) := isCompact_iff_compactSpace.mp A.normalized_compact
  have cd : Continuous (fun p : ↥(Frontier.normalized A.K i w) => A.dir i q p.val) :=
    (A.dir_cont i q).comp continuous_subtype_val
  exact ((cd.norm.inv₀ (fun p => (A.dir_norm_pos ne h inj p.property).ne')).smul cd).isClosedEmbedding
    (fun p r e => Subtype.ext (A.ray_inj ne h inj p.property r.property e))

def ray_homeo : ↥(Frontier.normalized A.K i w) ≃ₜ
    ↥(range (fun p : ↥(Frontier.normalized A.K i w) => A.ray i q p.val)) :=
  (A.ray_emb ne h inj).isEmbedding.toHomeomorph

end
end WeakSakuma.Arrangement
end
