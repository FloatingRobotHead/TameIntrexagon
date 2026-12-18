module

public import Tame.Statement
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Countability of planes with three noncollinear one-sided contacts

No convex hull is needed. Take two nearby records with matching choices
of side. Scale their affine equations to agree on a transverse direction.
Their difference vanishes between each pair of corresponding contacts by
the intermediate value theorem. The three new points still span with the
transverse direction, so the equations coincide. Thus the plane is locally
constant on a second countable space of records.
-/
namespace Tame.Support
open Filter Topology Set
noncomputable section
abbrev Times := Fin 3 → ℝ
abbrev Form := Space →L[ℝ] ℝ

variable (K : Knot)

def frame (n : Space) (t : Times) : Fin 3 → Space :=
  ![K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n]

lemma frame_range (n : Space) (t : Times) :
    range (frame K n t) =
      {K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n} := by
  ext x
  simp [frame, Matrix.range_cons, or_comm, or_left_comm]

def Spans (n : Space) (t : Times) : Prop :=
  Submodule.span ℝ (range (frame K n t)) = ⊤

lemma stable {n : Space} {t : Times} (h : Spans K n t) :
    ∀ᶠ u in 𝓝 t, Spans K n u := by
  have card : Fintype.card (Fin 3) = Module.finrank ℝ Space := by
    simp [Space, finrank_euclideanSpace]
  have ind := linearIndependent_of_top_le_span_of_card_eq_finrank
    (show ⊤ ≤ Submodule.span ℝ (range (frame K n t)) from le_of_eq h.symm) card
  have c : Continuous (frame K n) := by
    apply continuous_pi
    intro i
    have ct := K.continuous
    fin_cases i <;> simp [frame] <;> fun_prop
  exact ((c.tendsto t).eventually ind.eventually).mono fun _ e =>
    e.span_eq_top_of_card_eq_finrank card

lemma unique {n : Space} {t : Times} (h : Spans K n t)
    (G : Form) (b : ℝ) (hn : G n = 0)
    (eq : ∀ i, G (K.curve (t i)) = b) (x : Space) : G x = b := by
  have htop : ⊤ ≤ LinearMap.ker G.toLinearMap := by
    unfold Spans at h
    rw [← h,frame_range]
    apply Submodule.span_le.mpr
    intro y hy
    change G y = 0
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl <;> simp [eq,hn]
  have hz (y : Space) : G y = 0 := htop (Submodule.mem_top (x := y))
  exact (hz x).trans ((hz _).symm.trans (eq 0))

abbrev Data := Times × Form × ℝ × ℝ
def plane (x : Data) := {z : Space | x.2.1 z = x.2.2.1}

structure Good (σ : Fin 3 → Bool) (x : Data) : Prop where
  pos : 0 < x.2.2.2
  at_time : ∀ i, x.2.1 (K.curve (x.1 i)) = x.2.2.1
  side : ∀ i u, dist u (x.1 i) < x.2.2.2 →
    if σ i then x.2.2.1 ≤ x.2.1 (K.curve u) else x.2.1 (K.curve u) ≤ x.2.2.1
  transverse : ∃ n, x.2.1 n = 1 ∧ Spans K n x.1

variable {K} {σ : Fin 3 → Bool}
lemma compare {x y : Data} (hx : Good K σ x) (hy : Good K σ y)
    {n : Space} (hn : x.2.1 n = 1) (hp : 0 < y.2.1 n)
    {δ : ℝ} (hd : 0 < δ) (hs : ∀ u, dist u x.1 < δ → Spans K n u)
    (near : ∀ i, dist (y.1 i) (x.1 i) < min δ (min x.2.2.2 y.2.2.2)) :
    plane y = plane x := by
  let G : Form := (y.2.1 n) • x.2.1 - y.2.1
  let b := y.2.1 n * x.2.2.1 - y.2.2.1
  have hit (i : Fin 3) : ∃ u, dist u (x.1 i) < δ ∧ G (K.curve u) = b := by
    obtain ⟨d,dx,dy⟩ := (show dist (y.1 i) (x.1 i) < δ ∧
        dist (y.1 i) (x.1 i) < x.2.2.2 ∧ dist (y.1 i) (x.1 i) < y.2.2.2 by
      simpa only [lt_min_iff] using near i)
    have sx := hx.side i _ dx
    have sy := hy.side i (x.1 i) (by rwa [dist_comm])
    have mid : b ∈ uIcc (G (K.curve (x.1 i))) (G (K.curve (y.1 i))) := by
      rw [mem_uIcc]
      simp only [G,b,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,hx.at_time,hy.at_time]
      cases h : σ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at sx sy
      · exact Or.inr ⟨sub_le_sub_right (mul_le_mul_of_nonneg_left sx hp.le) _, sub_le_sub_left sy _⟩
      · exact Or.inl ⟨sub_le_sub_left sy _,sub_le_sub_right (mul_le_mul_of_nonneg_left sx hp.le) _⟩
    obtain ⟨u,hu,eq⟩ := intermediate_value_uIcc
      (a := x.1 i) (b := y.1 i) (G.continuous.comp K.continuous).continuousOn mid
    refine ⟨u,?_,eq⟩
    rw [Real.dist_eq,abs_lt] at d ⊢
    rcases mem_uIcc.mp hu with h|h <;> constructor <;> linarith
  choose u du hu using hit
  have eq := unique K (hs u ((dist_pi_lt_iff hd).mpr du)) G b (by simp [G,hn]) hu
  ext z
  have e := eq z
  simp only [G,b,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at e
  change y.2.1 z = y.2.2.1 ↔ x.2.1 z = x.2.2.1
  constructor
  · intro h
    exact mul_left_cancel₀ hp.ne' (by linarith)
  · intro h
    rw [h] at e
    linarith
abbrev Witness (K : Knot) (σ : Fin 3 → Bool) := {x : Data // Good K σ x}

lemma locally (x : Witness K σ) :
    ∀ᶠ y : Witness K σ in 𝓝 x, plane y.val = plane x.val := by
  obtain ⟨n, hn, hs⟩ := x.property.transverse
  obtain ⟨δ, hd, span⟩ := Metric.eventually_nhds_iff.mp (stable K hs)
  have pos : ∀ᶠ y : Witness K σ in 𝓝 x, 0 < y.val.2.1 n := by
    have c : Continuous (fun y : Witness K σ => y.val.2.1 n) :=
      (ContinuousLinearMap.apply ℝ ℝ n).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    exact (c.tendsto x).eventually (lt_mem_nhds (hn.symm ▸ zero_lt_one : 0 < x.val.2.1 n))
  have near : ∀ᶠ y : Witness K σ in 𝓝 x, ∀ i, dist (y.val.1 i) (x.val.1 i) <
      min δ (min x.val.2.2.2 y.val.2.2.2) := by
    rw [eventually_all]
    intro i
    have op : IsOpen {y : Witness K σ | dist (y.val.1 i) (x.val.1 i) <
        min δ (min x.val.2.2.2 y.val.2.2.2)} := isOpen_lt (by fun_prop) (by fun_prop)
    exact op.mem_nhds (by simp [hd, x.property.pos])
  filter_upwards [pos,near] with y hy hn'
  exact compare x.property y.property hn hy hd (fun _ h => span h) hn'

lemma countable_pattern (K : Knot) (σ : Fin 3 → Bool) :
    (range (fun x : Witness K σ => plane x.val)).Countable := by
  obtain ⟨s, hc, hs⟩ := TopologicalSpace.exists_countable_dense (Witness K σ)
  apply (hc.image (fun x => plane x.val)).mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,e⟩ := hs.inter_nhds_nonempty (locally x)
  exact ⟨y,hy,e⟩

def planes (K : Knot) : Set (Set Space) :=
    {P : Set Space | ∃ (H : Space →L[ℝ] ℝ) (a : ℝ) (t : Fin 3 → ℝ) (n : Space),
      P = {x | H x = a} ∧ H n = 1 ∧
      Submodule.span ℝ {K.curve (t 1) - K.curve (t 0), K.curve (t 2) - K.curve (t 0), n} = ⊤ ∧
      (∀ i, H (K.curve (t i)) = a) ∧ ∀ i, (∀ᶠ u in 𝓝 (t i), a ≤ H (K.curve u)) ∨
        (∀ᶠ u in 𝓝 (t i), H (K.curve u) ≤ a)}

theorem countable_planes (K : Knot) : (planes K).Countable := by
  apply (countable_iUnion (countable_pattern K)).mono
  rintro _ ⟨H,a,t,n,rfl,hn,span,eq,sign⟩
  have choice (i : Fin 3) : ∃ s : Bool, ∀ᶠ u in 𝓝 (t i),
      if s then a ≤ H (K.curve u) else H (K.curve u) ≤ a := by
    rcases sign i with h|h
    · exact ⟨true,by simpa using h⟩
    · exact ⟨false,by simpa using h⟩
  choose σ hσ using choice
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i u, dist u (t i) < r →
      if σ i then a ≤ H (K.curve u) else H (K.curve u) ≤ a := by
    rw [eventually_all]
    intro i
    obtain ⟨ε, he, h⟩ := Metric.eventually_nhds_iff.mp (hσ i)
    filter_upwards [eventually_lt_nhds he |>.filter_mono nhdsWithin_le_nhds] with r hr u hu
    exact h (hu.trans hr)
  have positive : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,side⟩ := (positive.and small).exists
  have g : Good K σ (t,H,a,r) := by
    refine ⟨hr,eq,side,n,hn,?_⟩
    unfold Spans
    rw [frame_range]
    exact span
  exact mem_iUnion.mpr ⟨σ,⟨⟨(t,H,a,r),g⟩,rfl⟩⟩
end
end Tame.Support
