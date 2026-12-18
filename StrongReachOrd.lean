module

public import StrongReachDef

@[expose] public section

/-!
# Ordinary cone tests among the vanishing displacement tests

A fixed physical field is bounded on actual frames at admissible
stations. Scaling by a common positive factor preserves its cone test.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem field_size (F : Field) (cf : ∀ i, Continuous (F i)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, ∀ v ∈ observedFrames K, ∀ r ∈ Icc 0 (lastStation K),
      ‖F i (v,r)‖ ≤ M := by
  have comp : IsCompact (observedFrames K) := isCompact_pi_infinite fun _ => knot_compact K
  have full := comp.prod (isCompact_Icc (a := 0) (b := lastStation K))
  choose c bound using fun i => full.exists_bound_of_continuousOn (cf i).continuousOn
  refine ⟨max 1 (max (c false) (c true)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro i v hv r hr
  apply (bound i _ (show (v,r) ∈ _ from ⟨hv,hr⟩)).trans
  exact le_max_of_le_right (by cases i; exact le_max_left _ _; exact le_max_right _ _)

theorem survives_works (reg : D.Regular) (A : D.Planes) {b : D.B} (h : D.survives b) :
    D.Works (D.accepts A) b := by
  apply (D.works_iff_global _ b).mpr
  intro g cg
  obtain ⟨F,cf,agree⟩ := D.realize_field A g cg
  obtain ⟨M,pos,bound⟩ := field_size (K := K) F cf
  let e j := tolerance j / M
  have he j : 0 < e j := div_pos (tolerance_pos j) pos
  let G : ℕ → Field := fun j i z => e j • F i z
  have size (j i v) (hv : v ∈ observedFrames K) (r) (hr : r ∈ Icc 0 (lastStation K)) :
      ‖G j i (v,r)‖ ≤ tolerance j := by
    unfold G
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (he j)]
    exact (mul_le_mul_of_nonneg_left (bound i v hv r hr) (he j).le).trans_eq
      (div_mul_cancel₀ _ pos.ne')
  let C := {x : D.S | D.accepts A x (D.seen g x)}
  have keep : ∀ (x : D.S) (φ : ℕ → ℕ) (z : ℕ → TestPoint D.τ),
      StrictMono φ → Tendsto z atTop (𝓝 x.val) →
      (∀ j, z j ∈ D.shifted (G (φ j)) 1) → x ∈ C := by
    intro x φ z _ tz hit
    change D.accepts A x (D.seen g x)
    rw [← agree]
    apply D.cone_of_shifted F cf (A.eqn (D.base x)) (reg.real _ x.property)
      (reg.interior _ x.property) (A.on x) (A.sparse x) (fun j => he (φ j)) tz
    intro j
    simpa only [shifted,mem_setOf_eq,moved,G,one_smul] using hit j
  exact h ⟨C,D.accepts_closed reg A g cg,G,
    fun j i => by
      have hh := (cf i).const_smul (e j)
      exact hh,size,keep⟩

def strongWinners (_ : D.Planes) : Set FourPoints :=
  Subtype.val '' {b : D.B | D.survives b}

theorem strongWinners_closed (_ : D.Regular) (A : D.Planes) : IsClosed (D.strongWinners A) := by
  letI : CompactSpace D.B := isCompact_iff_compactSpace.mp D.bcompact
  exact (D.survives_closed.isCompact.image continuous_subtype_val).isClosed

theorem strongWinners_sub (reg : D.Regular) (A : D.Planes) :
    D.strongWinners A ⊆ Subtype.val '' {b : D.B | D.Works (D.accepts A) b ∧ ¬ D.Blocked b} := by
  rintro _ ⟨b,h,rfl⟩
  exact ⟨b,⟨D.survives_works reg A h,D.survives_unblocked h⟩,rfl⟩

end
end Tame.Ray.Box.ConeTest
