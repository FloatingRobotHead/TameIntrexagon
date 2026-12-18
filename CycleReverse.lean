module
public import CycleGraph

/-!
# Endpoint reversal separates oriented components

A shortest directed walk from a vertex to its reversed image could be
shortened by deleting its first and last edges. Length zero would give
a fixed vertex and length one an edge with interchanged endpoints.
Finiteness makes a forward orbit closed under backward steps as well.
-/
@[expose] public section
namespace WeakSakuma
open Set Function

theorem no_reverse_path {J X : Type} [Finite J] (a b : J → X) (R : X → X)
    (ia : Injective a) (ib : Injective b) (join : ∀ i, ∃ j, b i = a j)
    (rev : ∀ i, ∃ j, R (a i) = b j ∧ R (b i) = a j)
    (va : ∀ i, R (a i) ≠ a i) (vb : ∀ i, R (a i) ≠ b i) (i : J) :
    ∃ S : Set J, i ∈ S ∧
      (∀ j ∈ S, ∀ k, (a j = a k ∨ a j = b k ∨ b j = a k ∨ b j = b k) → k ∈ S) ∧
      (∀ j ∈ S, R (a i) ≠ a j) := by
  choose σ step using join
  have inj : Injective σ := fun {u v} h =>
    ib ((step u).trans ((congrArg a h).trans (step v).symm))
  have separate (n : ℕ) (u : J) : R (a u) ≠ a (σ^[n] u) := by
    induction n using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      match n with
      | 0 => exact va u
      | 1 => exact fun bad => vb u (bad.trans (step u).symm)
      | k+2 =>
        intro bad
        obtain ⟨v,hv,rv⟩ := rev u
        rw [iterate_succ_apply',iterate_succ_apply,← step] at bad
        have eq := ib (hv.symm.trans bad)
        exact ih k (by omega) (σ u) (by rw [← step,rv,eq])
  let S : Set J := range (fun n : ℕ => σ^[n] i)
  have up {u : J} (hu : u ∈ S) : σ u ∈ S := by
    obtain ⟨n,rfl⟩ := hu
    exact ⟨n+1,iterate_succ_apply' σ n i⟩
  have down {u : J} (hu : σ u ∈ S) : u ∈ S := by
    let f : ↥S → ↥S := fun v => ⟨σ v.val,up v.property⟩
    have one : Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    obtain ⟨v,hv⟩ := Finite.surjective_of_injective one ⟨σ u,hu⟩
    have eq : v.val = u := inj (congrArg Subtype.val hv)
    exact eq ▸ v.property
  refine ⟨S,⟨0,rfl⟩,?_,?_⟩
  · rintro j hj k (e|e|e|e)
    · exact ia e ▸ hj
    · exact down (ia (e.trans (step k)) ▸ hj)
    · exact ia ((step j).symm.trans e) ▸ up hj
    · exact ib e ▸ hj
  · rintro _ ⟨n,rfl⟩
    exact separate n i

end WeakSakuma
end
