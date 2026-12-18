module

public import MixedArm

@[expose] public section

/-! Passage from the actual arm to the one-dimensional sign problem.
Endpoint contacts have planar neighborhoods on the exterior sides,
so a strict sign admitted on the whole curve occurs within the gap. -/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology
noncomputable section

structure Gap (h : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous h
  lt : a < b
  left : ∀ᶠ x in 𝓝 a, x ≤ a → h x = 0
  right : ∀ᶠ x in 𝓝 b, b ≤ x → h x = 0
  negative : ∃ᶠ x in 𝓝 a, x ∈ Ioo a b ∧ h x < 0
  positive : ∃ᶠ x in 𝓝 b, x ∈ Ioo a b ∧ 0 < h x

namespace Gap
variable {a b : ℝ} {h : ℝ → ℝ} {N P : Set ℝ} (g : Gap h a b)
include g

theorem relative {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᶠ s in 𝓝 t, h s ≠ 0 → s ∈ Ioo a b := by
  have left : ∀ᶠ s in 𝓝 t, h s ≠ 0 → a < s := by
    rcases ht.1.eq_or_lt with e|lt
    · subst t
      exact g.left.mono fun _ zero non => lt_of_not_ge fun le => non (zero le)
    exact (lt_mem_nhds lt).mono fun _ x _ => x
  have right : ∀ᶠ s in 𝓝 t, h s ≠ 0 → s < b := by
    rcases ht.2.eq_or_lt with e|lt
    · subst t
      exact g.right.mono fun _ zero non => lt_of_not_ge fun le => non (zero le)
    exact (gt_mem_nhds lt).mono fun _ x _ => x
  exact (left.and right).mono fun _ f ne => ⟨f.1 ne,f.2 ne⟩

theorem requests (cn : IsCompact N) (cp : IsCompact P)
    (neg : ∀ n ∈ N, n ∈ contacts h a b ∧ (∃ᶠ u in 𝓝 n, h u < 0) ∧
      ∀ u ∈ Ioo a n, h u ≤ 0)
    (pos : ∀ p ∈ P, p ∈ contacts h a b ∧ (∃ᶠ u in 𝓝 p, 0 < h u) ∧
      ∀ u ∈ Ioo p b, 0 ≤ h u) : Requests h a b N P := by
  refine ⟨g.cont,cn,cp,?_,?_⟩
  · intro n hn
    obtain ⟨hit,freq,bound⟩ := neg _ hn
    refine ⟨hit,(freq.and_eventually (g.relative hit.1)).mono (fun _ ht =>
      ⟨Ioo_subset_Icc_self (ht.2 ht.1.ne),ht.1⟩),?_⟩
    intro u hu
    rcases hu.1.eq_or_lt with eq|lt
    · subst u; exact (g.left.self_of_nhds le_rfl).le
    rcases hu.2.eq_or_lt with eq|lt'
    · subst u; exact hit.2.le
    exact bound _ ⟨lt,lt'⟩
  intro p hp
  obtain ⟨hit,freq,bound⟩ := pos _ hp
  refine ⟨hit,(freq.and_eventually (g.relative hit.1)).mono (fun _ ht =>
    ⟨Ioo_subset_Icc_self (ht.2 ht.1.ne'),ht.1⟩),?_⟩
  intro u hu
  rcases hu.1.eq_or_lt with eq|lt
  · subst u; exact hit.2.ge
  rcases hu.2.eq_or_lt with eq|lt'
  · subst u; exact (g.right.self_of_nhds le_rfl).ge
  exact bound _ ⟨lt,lt'⟩

/-- Outside a local cut, all globally admitted signs agree with its
value on the contact set. -/
theorem matches_cut {p s t} (loc : Localized h a b N P p s) (ht : t ∈ contacts h a b)
    (away : t ∉ Icc p s) :
    ((∃ᶠ u in 𝓝 t, h u < 0) → cut s t = -1) ∧
    ((∃ᶠ u in 𝓝 t, 0 < h u) → cut s t = 1) := by
  obtain ⟨_,_,_,_,_,low,high⟩ := loc
  refine ⟨fun neg => low _ ht ?_,fun pos => by_contra fun bad => away (high _ ht ?_ bad)⟩
  · exact (neg.and_eventually (g.relative ht.1)).mono (fun _ z =>
      ⟨Ioo_subset_Icc_self (z.2 z.1.ne),z.1⟩)
  exact (pos.and_eventually (g.relative ht.1)).mono (fun _ z =>
    ⟨Ioo_subset_Icc_self (z.2 z.1.ne'),z.1⟩)
end Gap

variable {K : Knot} {P I J : Set Space} {x y : ℝ}

theorem gap_of_markers (hp : IsClosed P) (E : PlaneEquation P)
    (si : SectionInterval K P I) (sj : SectionInterval K P J)
    {a b : ℝ} (lt : a < b) (ha : K.curve a ∈ I) (hb : K.curve b ∈ J)
    (neg : ∃ᶠ t in 𝓝 a, t ∈ Ioo a b ∧ E.H (K.curve t) < E.d)
    (pos : ∃ᶠ t in 𝓝 b, t ∈ Ioo a b ∧ E.d < E.H (K.curve t)) :
    Gap (fun t => E.H (K.curve t) - E.d) a b := by
  have flat {L : Set Space} (s : SectionInterval K P L) {t} (ht : K.curve t ∈ L) :
      E.H (K.curve t) = E.d := by
    have on := s.on_plane ht
    rw [E.plane] at on
    exact on
  refine ⟨(E.H.continuous_of_finiteDimensional.comp K.continuous).sub continuous_const,
    lt,?_,?_,neg.mono (fun _ u => ⟨u.1,sub_neg.mpr u.2⟩),
    pos.mono (fun _ u => ⟨u.1,sub_pos.mpr u.2⟩)⟩
  · rcases si.one_flat_side hp ha with low|high
    · exact low.mono fun _ h le => sub_eq_zero.mpr (flat si (h le))
    obtain ⟨t,⟨ht,below⟩,inside⟩ := (neg.and_eventually high).exists
    exact (below.ne (flat si (inside ht.1.le))).elim
  rcases sj.one_flat_side hp hb with low|high
  · obtain ⟨t,⟨ht,above⟩,inside⟩ := (pos.and_eventually low).exists
    exact (above.ne' (flat sj (inside ht.2.le))).elim
  exact high.mono fun _ h le => sub_eq_zero.mpr (flat sj (h le))

end
end Tame.Ray.Box.Mixed
