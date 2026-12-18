module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collar absorption for two interleaved cylinders

Replacing one embedded collar by another that agrees on its attaching
face gives a bijection, continuous on the union. Applying the construction
at opposite ends of a shell moves both faces by exactly one period.
-/
namespace Tame.Cylinder
open Set Topology
noncomputable section

section
variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
  [Nonempty S] [CompactSpace S] [T2Space Z]

theorem replace_collar {K : Set Z} (closed : IsClosed K)
    {f g : S → Z} (cf : Continuous f) (cg : Continuous g)
    (if' : Function.Injective f) (ig : Function.Injective g)
    (attach : ∀ x, f x ∈ K ↔ g x ∈ K) (fix : ∀ x, f x ∈ K → f x = g x) :
    ∃ F : Z → Z, ContinuousOn F (K ∪ range f) ∧ BijOn F (K ∪ range f) (K ∪ range g) ∧
      EqOn F id K ∧ ∀ x, F (f x) = g x := by
  classical
  let F : Z → Z := fun z => if z ∈ K then z else g (Function.invFun f z)
  have fixed : ∀ z ∈ K, F z = z := by
    intro z hz
    exact if_pos hz
  have move : ∀ x, F (f x) = g x := by
    intro x
    by_cases h : f x ∈ K
    · exact (fixed _ h).trans (fix x h)
    · simp only [F, if_neg h, Function.leftInverse_invFun if' x]
  refine ⟨F, ?_, ⟨?_, ?_, ?_⟩, fun _ h => fixed _ h, move⟩
  · have emb := cf.isClosedEmbedding if'
    have cinv : ContinuousOn (Function.invFun f) (range f) :=
      emb.isEmbedding.continuousOn_iff.mpr
        (continuousOn_id.congr (fun _ h => Function.invFun_eq h))
    refine ContinuousOn.union_of_isClosed (continuousOn_id.congr (fun _ h => fixed _ h))
      ((cg.comp_continuousOn cinv).congr ?_) closed emb.isClosed_range
    rintro _ ⟨x, rfl⟩
    rw [move, Function.comp_apply, Function.leftInverse_invFun if' x]
  · rintro z (hz | ⟨x, rfl⟩)
    · rw [fixed _ hz]
      exact Or.inl hz
    · rw [move]
      exact Or.inr (mem_range_self x)
  · rintro z (hz | ⟨x, rfl⟩) w (hw | ⟨y, rfl⟩) h
    · rwa [fixed _ hz, fixed _ hw] at h
    · rw [fixed _ hz, move] at h
      exact h.trans (fix y ((attach y).mpr (h ▸ hz))).symm
    · rw [move, fixed _ hw] at h
      exact (fix x ((attach x).mpr (h.symm ▸ hw))).trans h
    · rw [move, move] at h
      exact congrArg f (ig h)
  · rintro z (hz | ⟨x, rfl⟩)
    · exact ⟨z, Or.inl hz, fixed z hz⟩
    · exact ⟨f x, Or.inr (mem_range_self _), move x⟩

end

section
variable {S : Type*}
/-- A closed slab in a product cylinder. -/
def band (S : Type*) (a b : ℝ) : Set (S × ℝ) := {p | p.2 ∈ Icc a b}

/-- A linear reparametrization of a closed slab. -/
def scaleBand (a b : ℝ) (p : S × unitInterval) : S × ℝ :=
  (p.1, a + p.2.val * (b - a))

theorem scaleBand_mem {a b : ℝ} (h : a < b) (p : S × unitInterval) :
    scaleBand a b p ∈ band S a b := by
  change a ≤ a + p.2.val * (b - a) ∧ a + p.2.val * (b - a) ≤ b
  obtain ⟨h₀,h₁⟩ := p.2.property
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg h₀ (sub_nonneg.mpr h.le))
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr h.le) h₁]

theorem scaleBand_range {a b : ℝ} (h : a < b) :
    range (scaleBand (S := S) a b) = band S a b := by
  ext ⟨x,u⟩
  constructor
  · rintro ⟨p, hp⟩
    exact hp ▸ scaleBand_mem h p
  · rintro ⟨ha,hb⟩
    change a ≤ u at ha
    change u ≤ b at hb
    have pos := sub_pos.mpr h
    have ht : (u-a)/(b-a) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.mpr ha) pos.le, (div_le_one pos).mpr (by linarith)⟩
    refine ⟨(x,⟨_,ht⟩),Prod.ext rfl ?_⟩
    change a + (u-a)/(b-a) * (b-a) = u
    rw [div_mul_cancel₀ _ pos.ne',add_sub_cancel]

theorem scaleBand_injective {a b : ℝ} (h : a < b) :
    Function.Injective (scaleBand (S := S) a b) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ he
  simp only [scaleBand,Prod.mk.injEq,add_right_inj] at he
  exact Prod.ext he.1 (Subtype.ext (mul_right_cancel₀ (sub_pos.mpr h).ne' he.2))

theorem continuous_scaleBand [TopologicalSpace S] (a b : ℝ) : Continuous (scaleBand (S := S) a b) :=
  continuous_fst.prodMk (continuous_const.add
    (continuous_snd.subtype_val.mul continuous_const))

@[simp] theorem scaleBand_start (a b : ℝ) (x : S) :
    scaleBand a b (x,0) = (x,a) := by simp [scaleBand]

@[simp] theorem scaleBand_end (a b : ℝ) (x : S) :
    scaleBand a b (x,1) = (x,b) := by simp [scaleBand]

end

variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
  [Nonempty S] [CompactSpace S] [T2Space Z]

/-- A terminal collar occupies the part of the shell U between heights a
and 1, attached to a fixed closed set K along height a. The smaller
region A extends only up to height 0. -/
def TerminalCollar (A U : Set Z) (fixed lo hi : S → Z) : Prop :=
  ∃ (K : Set Z) (e : S × ℝ → Z) (a : ℝ), a < 0 ∧ IsClosed K ∧
    ContinuousOn e (band S a 1) ∧ InjOn e (band S a 1) ∧
    (∀ p ∈ band S a 1, e p ∈ K ↔ p.2 = a) ∧
    A = K ∪ e '' band S a 0 ∧ U = K ∪ e '' band S a 1 ∧
    (∀ x, fixed x ∈ K) ∧ (∀ x, e (x,0) = lo x) ∧ (∀ x, e (x,1) = hi x)

omit [Nonempty S] [CompactSpace S] [T2Space Z] in
private theorem collar_slice {e : S × ℝ → Z} {K : Set Z} {a b : ℝ}
    (ce : ContinuousOn e (band S a 1)) (ie : InjOn e (band S a 1))
    (face : ∀ p ∈ band S a 1, e p ∈ K ↔ p.2 = a) (h : a < b) (hb : b ≤ 1) :
    Continuous (e ∘ scaleBand a b) ∧ Function.Injective (e ∘ scaleBand a b) ∧
      range (e ∘ scaleBand a b) = e '' band S a b ∧
      (∀ p, e (scaleBand a b p) ∈ K ↔ p.2 = 0) := by
  have mem : ∀ p : S × unitInterval, scaleBand a b p ∈ band S a 1 := by
    intro p
    exact ⟨(scaleBand_mem h p).1, (scaleBand_mem h p).2.trans hb⟩
  refine ⟨ce.comp_continuous (continuous_scaleBand _ _) mem, ?_, ?_, ?_⟩
  · exact fun x y eq => scaleBand_injective h (ie (mem x) (mem y) eq)
  · rw [range_comp,scaleBand_range h]
  · intro p
    rw [face _ (mem p)]
    change a + p.2.val * (b-a) = a ↔ p.2 = 0
    rw [add_eq_left, mul_eq_zero, or_iff_left (sub_pos.mpr h).ne']
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem TerminalCollar.exchange {A U : Set Z} {fixed lo hi : S → Z}
    (h : TerminalCollar A U fixed lo hi) :
    (∃ F : Z → Z, ContinuousOn F A ∧ BijOn F A U ∧
      (∀ x, F (fixed x) = fixed x) ∧ ∀ x, F (lo x) = hi x) ∧
    (∃ G : Z → Z, ContinuousOn G U ∧ BijOn G U A ∧
      (∀ x, G (fixed x) = fixed x) ∧ ∀ x, G (hi x) = lo x) := by
  obtain ⟨K,e,a,ha,closed,ce,ie,face,hA,hU,hfixed,hlo,hhi⟩ := h
  obtain ⟨cf,if',rf,ff⟩ := collar_slice ce ie face ha zero_le_one
  obtain ⟨cg,ig,rg,fg⟩ := collar_slice ce ie face (ha.trans zero_lt_one) le_rfl
  rw [hA,hU,← rf,← rg]
  have agree : ∀ p : S × unitInterval, p.2 = 0 →
      (e ∘ scaleBand a 0) p = (e ∘ scaleBand a 1) p := by
    rintro ⟨x,t⟩ (ht : t = 0)
    simp [ht]
  constructor
  · obtain ⟨F,cF,bF,kF,mF⟩ := replace_collar closed cf cg if' ig
      (fun p => (ff p).trans (fg p).symm) (fun p hp => agree p ((ff p).mp hp))
    refine ⟨F,cF,bF,fun x => kF (hfixed x),?_⟩
    intro x
    simpa [hlo,hhi] using mF (x,1)
  · obtain ⟨F,cF,bF,kF,mF⟩ := replace_collar closed cg cf ig if'
      (fun p => (fg p).trans (ff p).symm) (fun p hp => (agree p ((fg p).mp hp)).symm)
    refine ⟨F,cF,bF,fun x => kF (hfixed x),?_⟩
    intro x
    simpa [hlo,hhi] using mF (x,1)

/-- Absorb the upper cylinder, then remove the lower cylinder. The two
endpoint maps use exactly the given boundary parametrizations. -/
theorem interleave (s t : S × unitInterval → Z) (C₀ C₁ U : Set Z)
    (upper : TerminalCollar C₀ U (fun x => s (x,0)) (fun x => t (x,0)) (fun x => t (x,1)))
    (lower : TerminalCollar C₁ U (fun x => t (x,1)) (fun x => s (x,1)) (fun x => s (x,0))) :
    ∃ F : Z → Z, ContinuousOn F C₀ ∧ BijOn F C₀ C₁ ∧
      (∀ x, F (s (x,0)) = s (x,1)) ∧ (∀ x, F (t (x,0)) = t (x,1)) := by
  obtain ⟨A,cA,bA,sA,tA⟩ := upper.exchange.1
  obtain ⟨B,cB,bB,tB,sB⟩ := lower.exchange.2
  exact ⟨B ∘ A,cB.comp cA bA.mapsTo,bB.comp bA,
    fun x => (congrArg B (sA x)).trans (sB x),fun x => (congrArg B (tA x)).trans (tB x)⟩

end
end Tame.Cylinder
