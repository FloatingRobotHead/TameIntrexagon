module

public import Tame.Assembly
public import Tame.Exchange

@[expose] public section

/-!
# Embeddedness throughout the model family

For any four labels, an affine functional can distinguish a prescribed
one from the other three. The two spare columns supply the correction.
This detects the starting vertex of each half-open edge and then its
parameter. No knot-type recognition is used to prove injectivity.
-/
namespace Tame.Lift
open Model
noncomputable section

theorem distinguish {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) (i j k l : Fin 6) :
    ∃ a : Space →ᵃ[ℝ] ℝ, a (modelSpaceVertex p v w i) ≠ 0 ∧
      ∀ r ∈ ({j,k,l} : Set (Fin 6)), r ≠ i → a (modelSpaceVertex p v w r) = 0 := by
  have card : 1 < ({i,j,k,l} : Finset (Fin 6))ᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have h : ({i,j,k,l} : Finset (Fin 6)).card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨u,hu,y,hy,uy⟩ := Finset.one_lt_card.mp card
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hu hy
  obtain ⟨_,_,dep⟩ := choose_signs sec (Ne.symm hu.1) (Ne.symm hy.1) uy (fun _ => 0)
  let D := Classical.choice dep
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd D.kernel
  refine ⟨a,by rw [ha]; exact D.ne_u,?_⟩
  intro r hr ne
  rw [ha]
  apply D.support _ ne
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl
    · exact (Ne.symm hu.2.1)
    · exact (Ne.symm hu.2.2.1)
    · exact (Ne.symm hu.2.2.2)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl
    · exact (Ne.symm hy.2.1)
    · exact (Ne.symm hy.2.2.1)
    · exact (Ne.symm hy.2.2.2)

theorem scalar_edge (a : Space →ᵃ[ℝ] ℝ) (x y : Space) (t : ℝ) :
    a (edge x y t) = (1 - t) * a x + t * a y := by
  rw [a.decomp]
  simp only [Pi.add_apply,edge,map_add,map_smul,smul_eq_mul]
  ring

def Separates (Q : Fin 6 → Space) : Prop :=
  ∀ i j k l, ∃ a : Space →ᵃ[ℝ] ℝ, a (Q i) ≠ 0 ∧
    ∀ r ∈ ({j,k,l} : Set (Fin 6)), r ≠ i → a (Q r) = 0

private theorem move (i : Fin 6) : i + 1 ≠ i := by revert i; decide

theorem edge_starts {Q : Fin 6 → Space} (sep : Separates Q)
    {i j : Fin 6} {s t : EdgeTime}
    (eq : polygonMap Q (i,s) = polygonMap Q (j,t)) : i = j ∨ i = j + 1 := by
  by_contra bad
  obtain ⟨a,ne,h⟩ := sep i (i+1) j (j+1)
  have ev := congrArg a eq
  simp only [polygonMap,scalar_edge,h (i+1) (by simp) (move i),
    h j (by simp) (fun e => bad (.inl e.symm)),h (j+1) (by simp) (fun e => bad (.inr e.symm)),
    mul_zero,add_zero] at ev
  exact mul_ne_zero (sub_pos.mpr s.property.2).ne' ne ev

theorem Separates.embedded {Q : Fin 6 → Space} (sep : Separates Q) :
    Function.Injective (polygonMap Q) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have rev : ∀ a b : Fin 6, (a = b ∨ a = b+1) → (b = a ∨ b = a+1) → a = b := by decide
  have e := rev i j (edge_starts sep eq) (edge_starts sep eq.symm)
  subst j
  obtain ⟨a,ne,h⟩ := sep i (i+1) (i+1) (i+1)
  have ev := congrArg a eq
  simp only [polygonMap,scalar_edge,h (i+1) (by simp) (move i),mul_zero,add_zero] at ev
  have st : s = t := Subtype.ext (sub_right_inj.mp (mul_right_cancel₀ ne ev))
  rw [st]

theorem model_embedded {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w)) :
    Function.Injective (polygonMap (fun i => modelSpaceVertex p v w (cyclicIndex i))) := by
  apply Separates.embedded
  intro i j k l
  obtain ⟨a,ne,h⟩ := distinguish hb hd sec (cyclicIndex i) (cyclicIndex j)
    (cyclicIndex k) (cyclicIndex l)
  refine ⟨a,ne,fun r hr hi => h _ ?_ (fun he => hi (cyclicIndex_bijective.1 he))⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl <;> simp

end
end Tame.Lift
