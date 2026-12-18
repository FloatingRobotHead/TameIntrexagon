module
public import Tangent

/-!
# Barycentric motion in a continuous family of transverse directions

There is a common interval of admissible motions at all endpoints of
the double segments. Linear interpolation keeps the moving points
in their respective faces for the whole of that same interval.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Tower Filter
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {v : V → R3} {u : Orientation V} {Z : Set (Coords V)} {S T : Finset V}

theorem mix_combine (v : V → R3) (a b : ℝ) (x y : V → ℝ) :
    combine v (a • x + b • y) = a • combine v x + b • combine v y := by
  simp only [combine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem motion_combine (v : V → R3) (x y : V → ℝ) (r : ℝ) :
    combine v (x + r • y) = combine v x + r • combine v y := by
  simpa only [one_smul] using mix_combine v 1 r x y

theorem Tangent.motion {x A : V → ℝ} (h : Tangent x A) (hx : x ∈ K.core S) :
    ∀ᶠ r : ℝ in 𝓝 0, x + r • A ∈ K.core S := by
  have pos : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + r * A i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun r => by simp only [hi,h.2 i hi,mul_zero,add_zero,le_refl]
    have p : 0 < x i := lt_of_le_of_ne (K.nonneg _ hx.1 i) (Ne.symm hi)
    have c : Continuous (fun r : ℝ => x i + r * A i) := by fun_prop
    exact (c.continuousAt.eventually (lt_mem_nhds (by simpa using p))).mono fun _ hr => le_of_lt hr
  filter_upwards [pos] with r hr
  have supp (i) (hi : x i = 0) : (x + r • A) i = 0 := by simp [hi,h.2 i hi]
  refine ⟨K.face x hx.1 _ hr ?_ supp,fun i hi => supp i (hx.2 i hi)⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,K.total _ hx.1,h.1,mul_zero,add_zero]

theorem Tangent.mix {x y A B : V → ℝ} (h : Tangent x A) (g : Tangent y B)
    (hx : x ∈ K.points) (hy : y ∈ K.points) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tangent (a • x + b • y) (a • A + b • B) := by
  constructor
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,h.1,g.1,mul_zero,add_zero]
  intro i hi
  have z := (add_eq_zero_iff_of_nonneg (mul_nonneg ha (K.nonneg x hx i))
    (mul_nonneg hb (K.nonneg y hy i))).mp hi
  have zero {a p q : ℝ} (eq : a * p = 0) (imp : p = 0 → q = 0) : a * q = 0 :=
    mul_eq_zero.mpr ((mul_eq_zero.mp eq).imp_right imp)
  exact (congrArg₂ (· + ·) (zero z.1 (h.2 i)) (zero z.2 (g.2 i))).trans (add_zero _)

theorem Positive.mix {A B : V → ℝ} (h : Positive u v S A) (g : Positive u v S B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) : Positive u v S (a • A + b • B) := by
  unfold Positive at *
  rw [mix_combine]
  have lin (n x y : R3) : dot n (a • x + b • y) = a * dot n x + b * dot n y := by
    simp [dot]
    ring
  rw [lin]
  rcases ha.eq_or_lt with e|e
  · rw [← e,zero_add] at ab
    simpa [← e,ab] using g
  exact add_pos_of_pos_of_nonneg (mul_pos e h) (mul_nonneg hb g.le)

theorem Frame.mix {x y F G : Coords V} (h : Frame u v S T x F) (g : Frame u v S T y G)
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) :
    Frame u v S T (a • x + b • y) (a • F + b • G) :=
  ⟨h.1.mix g.1 hx.1.1 hy.1.1 ha hb,h.2.1.mix g.2.1 hx.2.1.1 hy.2.1.1 ha hb,
    h.2.2.1.mix g.2.2.1 ha hb ab,h.2.2.2.mix g.2.2.2 ha hb ab⟩

namespace Decomposition
variable (D : Decomposition K v W Z)

def Field (u : Orientation V) (G : Coords V → Coords V) : Prop :=
  ContinuousOn G Z ∧ (∀ i, ∀ x ∈ segment ℝ (D.a i) (D.b i),
    Frame u v i.val.1 i.val.2 x (G x)) ∧
  ∀ i (s t : ℝ), 0 ≤ s → 0 ≤ t → s+t=1 →
    G (s • D.a i + t • D.b i) = s • G (D.a i) + t • G (D.b i)

variable {D} {G : Coords V → Coords V}

theorem Field.motion (h : D.Field u G) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ Z, x.1 + r • (G x).1 ∈ K.points ∧
      x.2 + r • (G x).2 ∈ K.points := by
  have one (i : Pieces K Z) : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ segment ℝ (D.a i) (D.b i),
      x.1 + r • (G x).1 ∈ K.points ∧ x.2 + r • (G x).2 ∈ K.points := by
    have l := h.2.1 i _ (left_mem_segment ..)
    have m := h.2.1 i _ (right_mem_segment ..)
    obtain ⟨ok,_⟩ := D.data.info i
    filter_upwards [l.1.motion (D.left i).1,l.2.1.motion (D.left i).2.1,
      m.1.motion (D.right i).1,m.2.1.motion (D.right i).2.1] with r la lb ma mb
    rintro _ ⟨s,t,hs,ht,st,rfl⟩
    rw [h.2.2 i s t hs ht st]
    have line (x y A B : V → ℝ) : (s • x + t • y) + r • (s • A + t • B) =
        s • (x + r • A) + t • (y + r • B) := by module
    have fst (a : ℝ) (z : Coords V) : (a • z).1 = a • z.1 := rfl
    have snd (a : ℝ) (z : Coords V) : (a • z).2 = a • z.2 := rfl
    simp only [Prod.fst_add,fst,Prod.snd_add,snd,line]
    exact ⟨(core_convex ok.1 la ma hs ht st).1,(core_convex ok.2.1 lb mb hs ht st).1⟩
  filter_upwards [eventually_all.mpr one] with r hr x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover ▸ hx : x ∈ ⋃ j, segment ℝ (D.a j) (D.b j))
  exact hr i x hi

end Decomposition
end
end WeakSakuma.Position
end
