module

public import PlaneSeparator
public import SeparatorCount
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-!
# Two complementary domains at generic levels

Only countably many levels of any function can contain a compact
connected set with three complementary domains. At any other level
between the endpoint values, a minimal separator has exactly two.
-/
namespace Tame
open Set TopologicalSpace

/-- Levels containing a continuum whose complement has at least three
path components. -/
def branching_levels {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Set ℝ :=
  {t | ∃ C ⊆ {x | f x = t}, IsCompact C ∧ IsConnected C ∧
    ∃ x y z, x ∉ C ∧ y ∉ C ∧ z ∉ C ∧
      ¬JoinedIn Cᶜ x y ∧ ¬JoinedIn Cᶜ x z ∧ ¬JoinedIn Cᶜ y z}

theorem branching_levels_countable {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyPathConnectedSpace X] [PreconnectedSpace X] [SeparableSpace X] (f : X → ℝ) :
    (branching_levels f).Countable := by
  have pick (t : ℝ) (ht : t ∈ branching_levels f) := ht
  unfold branching_levels at pick
  simp only [mem_setOf_eq] at pick
  choose! A hA using pick
  refine separator_countable A (fun t ht => (hA t ht).2.1) (fun t ht => (hA t ht).2.2.1)
    ?_ (fun t ht => (hA t ht).2.2.2)
  intro s hs t ht ne
  exact disjoint_left.mpr fun x h k => ne (((hA s hs).1 h).symm.trans ((hA t ht).1 k))

theorem plane_level_separator (f : ℝ × ℝ → ℝ) (cf : Continuous f) (a b : ℝ × ℝ)
    {t : ℝ} (ht : t ∈ Ioo (f a) (f b)) (cp : IsCompact {x | f x = t})
    (good : t ∉ branching_levels f) :
    ∃ C ⊆ {x | f x = t}, IsCompact C ∧ IsConnected C ∧ ¬JoinedIn Cᶜ a b ∧
      (∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ a b) ∧
      ∀ z ∉ C, JoinedIn Cᶜ a z ∨ JoinedIn Cᶜ b z := by
  have sep : ¬JoinedIn {x | f x = t}ᶜ a b := by
    rintro ⟨p,hp⟩
    obtain ⟨s,hs⟩ := intermediate_value_univ 0 1 (cf.comp p.continuous)
      (show t ∈ Icc (f (p 0)) (f (p 1)) from by
        rw [p.source,p.target]
        exact ⟨ht.1.le,ht.2.le⟩)
    exact hp s hs
  obtain ⟨C,hC,c,k,d,m⟩ := plane_separator cp ht.1.ne ht.2.ne' sep
  refine ⟨C,hC,c,k,d,m,?_⟩
  intro z hz
  by_contra q
  exact good ⟨C,hC,c,k,a,b,z,fun h => ht.1.ne (hC h),fun h => ht.2.ne' (hC h),
    hz,d,fun h => q (.inl h),fun h => q (.inr h)⟩

theorem plane_generic_separator (f : ℝ × ℝ → ℝ) (cf : Continuous f) (a b : ℝ × ℝ)
    (ab : f a < f b) (cp : ∀ t ∈ Ioo (f a) (f b), IsCompact {x | f x = t}) :
    ∃ t ∈ Ioo (f a) (f b), ∃ C ⊆ {x | f x = t},
      IsCompact C ∧ IsConnected C ∧ ¬JoinedIn Cᶜ a b ∧
      (∀ D ⊂ C, IsClosed D → JoinedIn Dᶜ a b) ∧
      ∀ z ∉ C, JoinedIn Cᶜ a z ∨ JoinedIn Cᶜ b z := by
  letI : Countable (branching_levels f) := countable_coe_iff.mpr (branching_levels_countable f)
  have dense : Dense (⋂ i : branching_levels f, {i.val}ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) (fun i => dense_compl_singleton i.val)
  obtain ⟨t,good,ht⟩ := dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr ab)
  exact ⟨t,ht,plane_level_separator f cf a b ht (cp t ht)
    (fun h => mem_iInter.mp good ⟨t,h⟩ rfl)⟩

end Tame
