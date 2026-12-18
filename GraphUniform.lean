module

public import Tame.KnotRay
public import Tame.Stability

@[expose] public section

/-!
# Uniform local projection and separation

A different linear functional may witness monotonicity near every point.
On a compact period the projection radius can be chosen uniformly.
The inverse embedding is uniformly continuous in the circular parameter.
-/
namespace Tame
open Set

def LocallyProjected (K : Knot) : Prop :=
  ∀ x : ℝ, ∃ (L : Space →L[ℝ] ℝ) (δ : ℝ), 0 < δ ∧
    StrictMonoOn (L ∘ K.curve) (Icc (x-δ) (x+δ))

theorem LocallyProjected.uniform {K : Knot} (h : LocallyProjected K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (0:ℝ) 1, ∃ L : Space →L[ℝ] ℝ,
      StrictMonoOn (L ∘ K.curve) (Icc (x-δ) (x+δ)) := by
  choose L r pos mono using h
  let U (x : ℝ) := Ioo (x-r x) (x+r x)
  have cover : Icc (0:ℝ) 1 ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,sub_lt_self _ (pos x),lt_add_of_pos_right _ (pos x)⟩
  obtain ⟨δ,hd,balls⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => isOpen_Ioo) cover
  refine ⟨δ/2,half_pos hd,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := balls x hx
  have sub : Icc (x-δ/2) (x+δ/2) ⊆ Icc (t-r t) (t+r t) := by
    intro y hy
    apply Ioo_subset_Icc_self
    apply ht
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  exact ⟨L t, fun _ hy _ hz yz => mono t (sub hy) (sub hz) yz⟩

theorem knot_uniform_sep (K : Knot) {δ : ℝ} (pos : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      dist (K.curve x) (K.curve y) < ε → ∃ z : ℤ, |y + z - x| < δ := by
  let far := ⋂ z : ℤ, {p : ℝ × ℝ | δ ≤ |p.2 + z - p.1|}
  let F := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ far
  have hc : IsClosed far := isClosed_iInter fun z => isClosed_le continuous_const
    ((continuous_snd.add continuous_const).sub continuous_fst).abs
  have cp : IsCompact F := (isCompact_Icc.prod isCompact_Icc).inter_right hc
  let f (p : ℝ × ℝ) := dist (K.curve p.1) (K.curve p.2)
  have cf : Continuous f :=
    (K.continuous.comp continuous_fst).dist (K.continuous.comp continuous_snd)
  have lower : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ F, ε ≤ f p := by
    by_cases h : F.Nonempty
    · obtain ⟨p,hp,mn⟩ := cp.exists_isMinOn h cf.continuousOn
      refine ⟨f p,dist_pos.mpr ?_,fun _ hq => mn hq⟩
      intro eq
      have same : Int.fract p.1 = Int.fract p.2 :=
        K.embedded ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          ((Ray.knot_fract K _).trans (eq.trans (Ray.knot_fract K _).symm))
      have sep : δ ≤ |p.2 + ↑(⌊p.1⌋ - ⌊p.2⌋) - p.1| :=
        mem_iInter.mp hp.2 (⌊p.1⌋ - ⌊p.2⌋)
      rw [Int.cast_sub,show p.2 + (↑⌊p.1⌋ - ↑⌊p.2⌋) - p.1 = 0 by
        unfold Int.fract at same
        linarith,abs_zero] at sep
      exact pos.not_ge sep
    exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨ε,he,le⟩ := lower
  refine ⟨ε,he,?_⟩
  intro x hx y hy near
  by_contra! miss
  exact near.not_ge (le (x,y) ⟨⟨hx,hy⟩,mem_iInter.mpr miss⟩)

end Tame
