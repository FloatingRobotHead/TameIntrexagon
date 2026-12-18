module

public import CylinderCollar

@[expose] public section

/-!
# Extracting the short collar from an open cylinder chart

The common face is in the interior of the entire shell and misses the
opposite face. Compactness gives a uniform short extension past that
face. The remaining part of the smaller shell is closed because the
cylinder chart is open.
-/
namespace Tame.Cylinder
open Set Topology
noncomputable section

variable {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
  [CompactSpace S] [T2Space Z]

omit [T2Space Z] in
theorem short_band {V : Set Z} (vo : IsOpen V) {e : S × ℝ → Z} (ce : Continuous e)
    (h : ∀ x, e (x,0) ∈ V) :
    ∃ a : ℝ, a < 0 ∧ ∀ p ∈ band S a 0, e p ∈ V := by
  have sub : (univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ e ⁻¹' V := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    exact ht.symm ▸ h x
  obtain ⟨u,v,_,ov,us,vs,r⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (vo.preimage ce) sub
  obtain ⟨l,r',⟨hl,hr⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ov.mem_nhds (vs (mem_singleton _)))
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  refine ⟨a,ha',?_⟩
  rintro ⟨x,t⟩ ⟨ht,ht'⟩
  exact r ⟨us (mem_univ x),s ⟨ha.trans_le ht,lt_of_le_of_lt ht' hr⟩⟩

theorem TerminalCollar.of_open_chart {A U : Set Z} {fixed : S → Z}
    (e : S × ℝ → Z) (he : IsOpenEmbedding e) (cl : IsClosed A)
    (all : U = A ∪ e '' band S 0 1)
    (edge : A ∩ e '' band S 0 1 = range (fun x => e (x,0)))
    (inside : ∀ x, e (x,0) ∈ interior U) (cf : Continuous fixed)
    (hf : ∀ x, fixed x ∈ A) (away : ∀ x y, e (x,0) ≠ fixed y) :
    TerminalCollar A U fixed (fun x => e (x,0)) (fun x => e (x,1)) := by
  have ie := he.isEmbedding.injective
  have vo : IsOpen (interior U \ range fixed) :=
    isOpen_interior.sdiff (isCompact_range cf).isClosed
  obtain ⟨a,ha,strip⟩ := short_band vo he.continuous
    (fun x => ⟨inside x,fun ⟨y,h⟩ => away x y h.symm⟩)
  have small : ∀ p ∈ band S a 0, e p ∈ A := by
    intro p hp
    have hu := interior_subset (strip p hp).1
    rw [all] at hu
    rcases hu with h | ⟨q,hq,eq⟩
    · exact h
    · obtain rfl := ie eq
      have hh : q.2 = 0 := le_antisymm hp.2 hq.1
      have hh' : e q ∈ range (fun x => e (x,0)) :=
        ⟨q.1,congrArg e (Prod.ext rfl hh.symm)⟩
      rw [← edge] at hh'
      exact hh'.1
  have bound : ∀ p ∈ band S a 1, e p ∈ A → p.2 ≤ 0 := by
    intro p hp h
    by_cases h0 : 0 ≤ p.2
    · have he' : e p ∈ A ∩ e '' band S 0 1 := ⟨h,p,⟨h0,hp.2⟩,rfl⟩
      rw [edge] at he'
      obtain ⟨x,eq⟩ := he'
      exact le_of_eq (congrArg Prod.snd (ie eq)).symm
    · exact le_of_not_ge h0
  let W := {p : S × ℝ | a < p.2 ∧ p.2 < 1}
  have op : IsOpen W :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  let K := A \ e '' W
  refine ⟨K,e,a,ha,cl.sdiff (he.isOpenMap W op),he.continuous.continuousOn,
    ie.injOn,?_,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro p hp
    constructor
    · intro h
      refine le_antisymm (le_of_not_gt ?_) hp.1
      intro gt
      exact h.2 ⟨p,⟨gt,lt_of_le_of_lt (bound p hp h.1) zero_lt_one⟩,rfl⟩
    · intro eq
      refine ⟨small p ⟨hp.1,eq.le.trans ha.le⟩,?_⟩
      rintro ⟨q,hq,eq'⟩
      have h := ie eq'
      exact (ne_of_lt hq.1) ((congrArg Prod.snd h).trans eq).symm
  · ext z
    constructor
    · intro hz
      by_cases h : z ∈ e '' W
      · obtain ⟨p,hp,rfl⟩ := h
        exact Or.inr ⟨p,⟨hp.1.le,bound p ⟨hp.1.le,hp.2.le⟩ hz⟩,rfl⟩
      · exact Or.inl ⟨hz,h⟩
    · rintro (h | ⟨p,hp,rfl⟩)
      · exact h.1
      · exact small p hp
  · rw [all]
    ext z
    constructor
    · rintro (hz | ⟨p,hp,rfl⟩)
      · by_cases h : z ∈ e '' W
        · obtain ⟨p,hp,rfl⟩ := h
          exact Or.inr ⟨p,⟨hp.1.le,hp.2.le⟩,rfl⟩
        · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨p,⟨ha.le.trans hp.1,hp.2⟩,rfl⟩
    · rintro (hz | ⟨p,hp,rfl⟩)
      · exact Or.inl hz.1
      · rcases le_total p.2 0 with h | h
        · exact Or.inl (small p ⟨hp.1,h⟩)
        · exact Or.inr ⟨p,⟨h,hp.2⟩,rfl⟩
  · intro x
    refine ⟨hf x,?_⟩
    rintro ⟨p,hp,eq⟩
    have h0 := bound p ⟨hp.1.le,hp.2.le⟩ (eq.symm ▸ hf x)
    exact (strip p ⟨hp.1.le,h0⟩).2 ⟨x,eq.symm⟩

end
end Tame.Cylinder
