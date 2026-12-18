module

public import Tame.Lift
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Four vertices determine the affine span after projection -/

namespace Tame.Lift
open Model
noncomputable section

private theorem affine_form (g : Space →ᵃ[ℝ] ℝ) (q : Point) :
    form (g 0) (g.linear (toSpace (1,0,0))) (g.linear (toSpace (0,1,0)))
      (g.linear (toSpace (0,0,1))) q = g (toSpace q) := by
  have ex : toSpace q =
      q.1 • toSpace (1,0,0) + q.2.1 • toSpace (0,1,0) + q.2.2 • toSpace (0,0,1) := by
    ext i
    fin_cases i <;> simp [toSpace]
  have eq : g (toSpace q) = g.linear (toSpace q) + g 0 := by
    simpa only [vadd_eq_add, add_zero] using g.map_vadd 0 (toSpace q)
  rw [eq, ex, map_add, map_add, map_smul, map_smul, map_smul]
  unfold form
  simp only [smul_eq_mul]
  ring

theorem affine_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (g : Space →ᵃ[ℝ] ℝ) :
    kernel (changed p b d v w) (fun r => g (modelSpaceVertex p v w r)) :=
  (kernel_iff_affine p b d hb hd v w _).mpr ⟨_,_,_,_,fun _ => affine_form g _⟩

/-- Under any affine projection, membership of four vertices in an affine
subspace forces the two remaining vertices to belong to the same subspace. -/
theorem image_span {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w))
    (f : Space →ᵃ[ℝ] Space) {P : Fin 6 → Space}
    (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    {i j : Fin 6} (hij : i < j) (A : Space) (M : Submodule ℝ Space)
    (four : ∀ k, k ≠ i → k ≠ j → P k - A ∈ M) :
    ∀ k, P k - A ∈ M := by
  intro k
  apply (Submodule.Quotient.mk_eq_zero M).mp
  change M.mkQ (P k - A) = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  let L := φ.comp M.mkQ
  let g := L.toAffineMap.comp (f - AffineMap.const ℝ Space A)
  have eq (r) : g (modelSpaceVertex p v w r) = φ (M.mkQ (P r - A)) := by
    change φ (M.mkQ (f (modelSpaceVertex p v w r) - A)) = _
    rw [proj]
  rw [← eq]
  apply sec.kernel_pair (affine_kernel hb hd g) hij _ k
  intro r ri rj
  rw [eq]
  have hr : M.mkQ (P r - A) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (four r ri rj)
  rw [hr, map_zero]

/-- If the fixed triple is collinear, exchanging any one vertex for a
different label yields a triple spanning the image plane. -/
theorem exchange_transverse {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    (sec : Sectors (changed p b d v w))
    (f : Space →ᵃ[ℝ] Space) {P : Fin 6 → Space}
    (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    (inj : Function.Injective P) {H : Space →ₗ[ℝ] ℝ} {n : Space} (hn : H n = 1)
    {a : ℝ} (hp : ∀ i, H (P i) = a) (someSpan : ∃ x y z, Transverse P n x y z)
    {i j k l : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k)
    (jl : j ≠ l) (kl : k ≠ l) (fail : ¬ Transverse P n i j k) :
    Transverse P n i j l := by
  let M := Submodule.span ℝ {P j - P i, n}
  have mj : P j - P i ∈ M := Submodule.subset_span (by simp)
  have mn : n ∈ M := Submodule.subset_span (by simp)
  have dim : 1 < Module.finrank ℝ M := by
    have nj : P j - P i ≠ 0 := sub_ne_zero.mpr (inj.ne ij.symm)
    rw [← finrank_span_singleton (K := ℝ) nj]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro eq
    rw [← eq] at mn
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mn
    apply_fun H at hc
    simp [hn,hp] at hc
  have small (r : Fin 6) (hr : ¬ Transverse P n i j r) : P r - P i ∈ M ∧ M ≠ ⊤ := by
    let F := Submodule.span ℝ {P j - P i, P r - P i, n}
    change F ≠ ⊤ at hr
    have le : M ≤ F := by
      apply Submodule.span_mono
      simp [Set.insert_subset_iff]
    have strict := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hr)
    rw [finrank_top, finrank_euclideanSpace_fin] at strict
    have bound := Submodule.finrank_mono le
    have eq : M = F := Submodule.eq_of_le_of_finrank_eq le (by omega)
    rw [eq]
    exact ⟨Submodule.subset_span (by simp),hr⟩
  by_contra fail'
  obtain ⟨mk,nt⟩ := small k fail
  obtain ⟨ml,_⟩ := small l fail'
  let S : Finset (Fin 6) := {i,j,k,l}
  have card : Sᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    simp [S,ij,ik,il,jk,jl,kl]
  obtain ⟨r,s,rs,comp⟩ := Finset.card_eq_two.mp card
  have four (x : Fin 6) (xr : x ≠ r) (xs : x ≠ s) : P x - P i ∈ M := by
    have hx : x ∈ S := by
      by_contra h
      have he := Finset.mem_compl.mpr h
      rw [comp] at he
      simp [xr,xs] at he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [sub_self]
      exact M.zero_mem
    · exact mj
    · exact mk
    · exact ml
  have all (x) : P x - P i ∈ M := by
    rcases rs.lt_or_gt with lt|gt
    · exact image_span hb hd sec f proj lt (P i) M four x
    · exact image_span hb hd sec f proj gt (P i) M (fun t ht hs => four t hs ht) x
  obtain ⟨x,y,z,span⟩ := someSpan
  have sub (u) : P u - P x ∈ M := by simpa using M.sub_mem (all u) (all x)
  apply nt
  apply top_unique
  unfold Transverse at span
  rw [← span]
  apply Submodule.span_le.mpr
  exact Set.insert_subset_iff.mpr ⟨sub y,Set.insert_subset_iff.mpr
    ⟨sub z,Set.singleton_subset_iff.mpr mn⟩⟩

end
end Tame.Lift
