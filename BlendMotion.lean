module
public import ClipBlend
public import FrameMotion

/-!
# Moving the source strips by clipped affine formulas

On the segment from x to y we distribute the requested displacement r
between the endpoints. The amount allocated to y is r clipped at ±t.
The two parts have absolute values at most 1−t and t, respectively,
so the shifted point remains a convex combination in the same face.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
noncomputable section

theorem cut_bounds {t r : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (-1:ℝ) 1) :
    |r - cut t r| ≤ 1 - t ∧ |cut t r| ≤ t := by
  obtain ⟨tl,th⟩ := ht
  obtain ⟨rl,rh⟩ := hr
  simp only [cut,abs_le,max_def,min_def]
  split_ifs <;> constructor <;> constructor <;> linarith

private theorem factor_width {a u : ℝ} (h : |u| ≤ a) :
    ∃ z : ℝ, |z| ≤ 1 ∧ a * z = u := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with e|p
  · rw [← e] at h
    exact ⟨0,by norm_num,by rw [abs_nonpos_iff.mp h,mul_zero]⟩
  exact ⟨u/a,by rw [abs_div,abs_of_pos p]; exact (div_le_one p).mpr h,mul_div_cancel₀ _ p.ne'⟩

private theorem uniform_motion {P : ℝ → Prop} (h : ∀ᶠ r : ℝ in 𝓝 0, P r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z : ℝ, |z| ≤ 1 → P (δ*z) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hd z hz
  apply he
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hd.1]
  exact (mul_le_of_le_one_right hd.1.le hz).trans_lt hd.2

variable {V : Type} [Fintype V] {K : Tower.Complex V} {S : Finset V}
    {W : Set V} {v : V → R3} {u : Orientation V} {Z : Set (Coords V)}

theorem blend_motion {x y A B : V → ℝ} (p : present K S)
    (hx : x ∈ K.core S) (hy : y ∈ K.core S) (a : Tangent x A) (b : Tangent y B) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (-1:ℝ) 1,
      (1-t) • x + t • y + δ • blend t r A B ∈ K.points := by
  filter_upwards [uniform_motion (a.motion hx),uniform_motion (b.motion hy)] with δ ha hb t ht r hr
  obtain ⟨l,k⟩ := cut_bounds ht hr
  obtain ⟨z,hz,ez⟩ := factor_width l
  obtain ⟨w,hw,ew⟩ := factor_width k
  have eq : (1-t) • x + t • y + δ • blend t r A B =
      (1-t) • (x + (δ*z) • A) + t • (y + (δ*w) • B) := by
    unfold blend
    rw [← ez,← ew]
    module
  rw [eq]
  exact (core_convex p (ha z hz) (hb w hw) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)).1

namespace Decomposition
variable {D : Decomposition K v W Z} {G : Coords V → Coords V}

/-- The formula on segment i with its chosen ordering. -/
def Blended (D : Decomposition K v W Z) (G : Coords V → Coords V)
    (L : Coords V × ℝ → Coords V) : Prop :=
  ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ r ∈ Icc (-1:ℝ) 1,
    L ((1-t) • D.a i + t • D.b i,r) = blend t r (G (D.a i)) (G (D.b i))

theorem Field.shift (h : D.Field u G) {L : Coords V × ℝ → Coords V}
    (law : D.Blended G L) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ Z, ∀ r ∈ Icc (-1:ℝ) 1,
    x.1 + δ • (L (x,r)).1 ∈ K.points ∧ x.2 + δ • (L (x,r)).2 ∈ K.points := by
  have one (i : Pieces K Z) : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ x ∈ segment ℝ (D.a i) (D.b i), ∀ r ∈ Icc (-1:ℝ) 1,
      x.1 + δ • (L (x,r)).1 ∈ K.points ∧ x.2 + δ • (L (x,r)).2 ∈ K.points := by
    obtain ⟨ok,_⟩ := D.data.info i
    have a := h.2.1 i _ (left_mem_segment ..)
    have b := h.2.1 i _ (right_mem_segment ..)
    filter_upwards [blend_motion ok.1 (D.left i).1 (D.right i).1 a.1 b.1,
      blend_motion ok.2.1 (D.left i).2.1 (D.right i).2.1 a.2.1 b.2.1] with δ la lb
    rintro _ ⟨s,t,hs,ht,st,rfl⟩ r hr
    have mt : t ∈ Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
    rw [show s = 1-t by linarith,law i t mt r hr]
    exact ⟨la t mt r hr,lb t mt r hr⟩
  filter_upwards [eventually_all.mpr one] with δ st x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover ▸ hx : x ∈ ⋃ j, segment ℝ (D.a j) (D.b j))
  exact st i x hi

end Decomposition
end
end WeakSakuma.Position
end
