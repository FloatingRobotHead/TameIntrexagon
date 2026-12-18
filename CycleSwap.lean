module
public import Foundations
public import CycleReverse

/-!
# An order-reversing swap cannot preserve a component

The oriented segments have one incoming edge and one outgoing edge at
each vertex. Coordinate swap reverses orientation. An invariant vertex
or reversed edge gives a diagonal point. Excluding both, the two
components are separated by a finite closed partition.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
open scoped Classical
noncomputable section

theorem no_pair_swap {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite J]
    (a b : J → E × E) (ia : Injective a) (ib : Injective b)
    (join : ∀ i, ∃ j, b i = a j)
    (rev : ∀ i, ∃ j, (a i).swap = b j ∧ (b i).swap = a j)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (off : ∀ x ∈ ⋃ i, segment ℝ (a i) (b i), x.1 ≠ x.2)
    {C : Set (E × E)} (conn : IsPreconnected C)
    (sub : C ⊆ ⋃ i, segment ℝ (a i) (b i)) {x} (hx : x ∈ C) : x.swap ∉ C := by
  have va (i) : (a i).swap ≠ a i := by
    intro h
    exact off _ (mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩) (congrArg Prod.snd h)
  have vb (i) : (a i).swap ≠ b i := by
    intro h
    let y := (1/2:ℝ) • a i + (1/2:ℝ) • b i
    have m : y ∈ segment ℝ (a i) (b i) :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    apply off y (mem_iUnion.mpr ⟨i,m⟩)
    unfold y
    rw [← h]
    exact add_comm _ _
  obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
  obtain ⟨S,si,stable,avoid⟩ := no_reverse_path a b Prod.swap ia ib join rev va vb i
  obtain ⟨j,ri,ti⟩ := rev i
  have sj : j ∉ S := by
    intro h
    obtain ⟨k,ek⟩ := join j
    exact avoid k (stable _ h _ (.inr (.inr (.inl ek)))) (ri.trans ek)
  have hj : x.swap ∈ segment ℝ (a j) (b j) := by
    obtain ⟨u,v,hu,hv,sum,e⟩ := hi
    rw [segment_symm,← ri,← ti,← e]
    exact ⟨u,v,hu,hv,sum,rfl⟩
  let P (D : Set J) := ⋃ j : D, segment ℝ (a j.val) (b j.val)
  have closed (D : Set J) : IsClosed (P D) := by
    apply isClosed_iUnion_of_finite
    intro j
    rw [segment_eq_image']
    exact (isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))).isClosed
  have cover : C ⊆ P S ∪ P Sᶜ := by
    intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp (sub hy)
    by_cases r : k ∈ S
    · exact .inl (mem_iUnion.mpr ⟨⟨k,r⟩,hk⟩)
    exact .inr (mem_iUnion.mpr ⟨⟨k,r⟩,hk⟩)
  intro bad
  obtain ⟨y,_,h,k⟩ := isPreconnected_closed_iff.mp conn _ _ (closed S) (closed Sᶜ) cover
    ⟨_,hx,mem_iUnion.mpr ⟨⟨i,si⟩,hi⟩⟩ ⟨_,bad,mem_iUnion.mpr ⟨⟨j,sj⟩,hj⟩⟩
  obtain ⟨r,hr⟩ := mem_iUnion.mp h
  obtain ⟨t,ht⟩ := mem_iUnion.mp k
  have d : r.val ≠ t.val := fun eq => t.property (eq ▸ r.property)
  apply t.property
  apply stable _ r.property
  rcases meet _ _ d y hr ht with ar|br <;> rcases meet _ _ d.symm y ht hr with at'|bt
  · exact .inl (ar.symm.trans at')
  · exact .inr (.inl (ar.symm.trans bt))
  · exact .inr (.inr (.inl (br.symm.trans at')))
  exact .inr (.inr (.inr (br.symm.trans bt)))

end
end WeakSakuma
end
