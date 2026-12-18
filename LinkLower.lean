module
public import SakumaIII

/-!
# Euler bounds for a link from exactness of its cover

Discarding the empty sets preserves the overlaps and their incidences.
The rank estimate uses constant vertex cochains. When each edge has
two incident triangles, the sum of all triangles is a further nonzero
cycle. Neither estimate requires an assumption of connectedness.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function Module
noncomputable section

namespace LinkLower
variable {I X : Type} (W : I → Set X)

abbrev Label := {i : I // (W i).Nonempty}

def cover (i : Label W) := W i.val

theorem exact_cover (ex : CoversExact W) (ne : ∃ i, (W i).Nonempty) :
    CoversExact (cover W) := by
  classical
  obtain ⟨o,ho⟩ := ne
  let r (i : I) : Label W := if h : (W i).Nonempty then ⟨i,h⟩ else ⟨o,ho⟩
  have eq (i : I) (h : (W i).Nonempty) : cover W (r i) = W i := by
    simp [r,cover,h]
  intro k diag cycle
  have step (i j l) (h : (W i ∩ W j ∩ W l).Nonempty) :
      k (r i) (r j) + k (r j) (r l) = k (r i) (r l) := by
    apply cycle
    obtain ⟨x,⟨hi,hj⟩,hl⟩ := h
    rw [eq i ⟨x,hi⟩,eq j ⟨x,hj⟩,eq l ⟨x,hl⟩]
    exact ⟨x,⟨hi,hj⟩,hl⟩
  obtain ⟨b,hb⟩ := ex (fun i j => k (r i) (r j)) (fun _ => diag _) step
  refine ⟨fun i => b i.val,fun i j meet => ?_⟩
  simpa [r,i.property,j.property] using hb i.val j.val meet

/-- Forget the proof that each label is nonempty. -/
def forget (n : ℕ) : Overlap (cover W) n ≃ Overlap W n := by
  classical
  let f := Embedding.subtype (fun i => (W i).Nonempty)
  let g : Overlap (cover W) n → Overlap W n := fun s =>
    ⟨s.val.map f,by rw [Finset.card_map,s.property.1],by
      obtain ⟨x,h⟩ := s.property.2
      refine ⟨x,?_⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact h j hj⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b e
    exact Subtype.ext (Finset.map_injective f (congrArg Subtype.val e))
  intro s
  obtain ⟨x,hx⟩ := s.property.2
  let u := s.val.subtype (fun i => (W i).Nonempty)
  have eq : u.map f = s.val := Finset.subtype_map_of_mem (fun i hi => ⟨x,hx i hi⟩)
  have size : u.card = n := by rw [← Finset.card_map f,eq,s.property.1]
  exact ⟨⟨u,size,x,fun i hi => hx i.val (Finset.mem_subtype.mp hi)⟩,Subtype.ext eq⟩

theorem forget_subset {m n : ℕ} (a : Overlap (cover W) m) (b : Overlap (cover W) n) :
    (forget W m a).val ⊆ (forget W n b).val ↔ a.val ⊆ b.val :=
  Finset.map_subset_map (f := Embedding.subtype (fun i => (W i).Nonempty))

def single : Label W ≃ Overlap W 1 := by
  let g : Label W → Overlap W 1 := fun i =>
    ⟨{i.val},Finset.card_singleton _,by
      obtain ⟨x,hx⟩ := i.property
      exact ⟨x,by simpa using hx⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro i j e
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val e))
  intro a
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp a.property.1
  obtain ⟨x,hx⟩ := a.property.2
  exact ⟨⟨i,x,hx i (by simp [hi])⟩,Subtype.ext hi.symm⟩

/-- The two-skeleton counts the original overlap types, including
when some cover sets are empty. -/
theorem model [Fintype I] (ex : CoversExact W) (ne : ∃ i, (W i).Nonempty) :
    ∃ (S : Skeleton), S.AllExact ∧ S.Distinct ∧ Nonempty (Fin S.v) ∧
      (Nat.card (Overlap W 1) : ℤ) - Nat.card (Overlap W 2) + Nat.card (Overlap W 3) = S.chi ∧
      ∃ (E : Fin S.e ≃ Overlap W 2) (T : Fin S.f ≃ Overlap W 3),
        ∀ i t, i ∈ S.sidesOf t ↔ (E i).val ⊆ (T t).val := by
  classical
  obtain ⟨S,v,h,_,d,e,t,_,s⟩ := cover_skeleton (cover W) (fun i => i.property)
  have exactness := h.exact_of_equiv v (exact_cover W ex ne)
  let E := e.trans (forget W 2)
  let T := t.trans (forget W 3)
  obtain ⟨i,hi⟩ := ne
  refine ⟨S,exactness,d,⟨v.symm ⟨i,hi⟩⟩,?_,E,T,fun a b => ?_⟩
  · rw [← Nat.card_congr (v.trans (single W)),← Nat.card_congr E,← Nat.card_congr T,
      Nat.card_fin,Nat.card_fin,Nat.card_fin]
    rfl
  exact (s a b).trans (forget_subset W _ _).symm

/-- Bound the Euler count below by one plus the dimension of the
space of triangle cycles. -/
theorem rank (S : Skeleton) (ex : S.AllExact) (v : Nonempty (Fin S.v)) :
    1 + (finrank Bit (LinearMap.ker S.d₁.dualMap) : ℤ) ≤ S.chi := by
  obtain ⟨v⟩ := v
  have dim := S.d₁.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,
    finrank_pi,Fintype.card_fin] at dim
  have bound := Submodule.finrank_mono (S.allExact_iff.mp ex)
  have ker := S.vertex_lower v
  have edge := S.edgeRank
  have vert := S.vertexRank
  unfold Skeleton.chi
  omega

/-- The sum of all triangles is a nonzero cycle when the triangles
are nonempty and every edge has two incident triangles. -/
theorem top (S : Skeleton) (d : S.Distinct)
    (E : Fin S.e ≃ Overlap W 2) (T : Fin S.f ≃ Overlap W 3)
    (s : ∀ i t, i ∈ S.sidesOf t ↔ (E i).val ⊆ (T t).val)
    (tri : Nonempty (Overlap W 3))
    (pair : ∀ e : Overlap W 2, {t : Overlap W 3 | e.val ⊆ t.val}.ncard = 2) :
    0 < finrank Bit (LinearMap.ker S.d₁.dualMap) := by
  let z := ∑ t : Fin S.f, readBit t
  have nz : z ≠ 0 := by
    obtain ⟨r⟩ := tri
    intro e
    have val : z (atom (T.symm r)) = 1 := by
      unfold z
      rw [LinearMap.sum_apply]
      change ∑ t, atom (T.symm r) t = 1
      simp [atom,Pi.basisFun_apply,Pi.single_apply]
    rw [e] at val
    exact zero_ne_one val
  have cycle : S.d₁.dualMap z = 0 := by
    apply (Pi.basisFun Bit (Fin S.e)).ext
    intro a
    obtain ⟨u,v,ne,eq⟩ := Set.ncard_eq_two.mp (pair (E a))
    have two : Finset.univ.filter (fun t => a ∈ S.sidesOf t) = {T.symm u,T.symm v} := by
      ext t
      have m : (E a).val ⊆ (T t).val ↔ T t ∈ ({u,v} : Set (Overlap W 3)) := by
        rw [← eq]
        rfl
      simp [s,m,Equiv.eq_symm_apply]
    unfold z
    rw [LinearMap.dualMap_apply,LinearMap.sum_apply]
    change (∑ t, S.d₁ (atom a) t) = 0
    simp only [Skeleton.side_bit d,Finset.sum_boole,two,
      Finset.card_pair (T.symm.injective.ne ne)]
    decide
  apply (Module.finrank_pos_iff_exists_ne_zero (R := Bit) (M := LinearMap.ker S.d₁.dualMap)).mpr
  exact ⟨⟨z,LinearMap.mem_ker.mpr cycle⟩,fun eq => nz (congrArg Subtype.val eq)⟩

end LinkLower

variable {I X : Type} [Fintype I] (W : I → Set X)

/-- A nonempty cover exact in degree one has Euler count at least one
on its two-skeleton. -/
theorem link_lower (ex : CoversExact W) (ne : ∃ i, (W i).Nonempty) :
    1 ≤ (Nat.card (Overlap W 1) : ℤ) - Nat.card (Overlap W 2) + Nat.card (Overlap W 3) := by
  obtain ⟨S,h,_,v,eq,_⟩ := LinkLower.model W ex ne
  rw [eq]
  have bound := LinkLower.rank S h v
  omega

/-- With two triangles per edge and at least one triangle, the lower
bound improves to two. -/
theorem link_lower_closed (ex : CoversExact W) (ne : ∃ i, (W i).Nonempty)
    (tri : Nonempty (Overlap W 3))
    (pair : ∀ e : Overlap W 2, {t : Overlap W 3 | e.val ⊆ t.val}.ncard = 2) :
    2 ≤ (Nat.card (Overlap W 1) : ℤ) - Nat.card (Overlap W 2) + Nat.card (Overlap W 3) := by
  obtain ⟨S,h,d,v,eq,E,T,s⟩ := LinkLower.model W ex ne
  rw [eq]
  have bound := LinkLower.rank S h v
  have pos := LinkLower.top W S d E T s tri pair
  omega

end
end WeakSakuma.Terminal
end
