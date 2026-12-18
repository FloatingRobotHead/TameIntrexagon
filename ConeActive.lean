module

public import IntervalReduction

@[expose] public section

/-!
# Active coefficients of a planar six-contact record

A side available to the displacement cone gives an active point of the
actual curve. Sparsity therefore bounds the support of the cone after
any injective relabeling of the contacts.
-/
namespace Tame.Ray.Box
open Set
noncomputable section

/-- A plane equation with a choice of transverse vector of unit height. -/
structure PlaneEquation (P : Set Space) where
  H : Space →ₗ[ℝ] ℝ
  d : ℝ
  n : Space
  normalized : H n = 1
  plane : P = {y | H y = d}

theorem plane_equation {K : Knot} (P : Support.planes K) :
    Nonempty (PlaneEquation P.val) := by
  obtain ⟨H,d,_,n,hp,hn,_⟩ := P.property
  exact ⟨⟨H.toLinearMap,d,n,hn,hp⟩⟩

theorem cone_two_active {K : Knot} {t : Fin 6 → ℝ} {P : Set Space}
    {H : Space →ₗ[ℝ] ℝ} {d : ℝ} (hp : P = {y | H y = d})
    (on : ∀ i, K.curve (t i) ∈ P) (sparse : SparseSix K t P)
    (m : Fin 6 → Fin 6) (inj : Function.Injective m) :
    Displacement.TwoActive
      (fun k => Displacement.upAt (fun s => H (K.curve s) - d) (t (m k)))
      (fun k => Displacement.downAt (fun s => H (K.curve s) - d) (t (m k))) := by
  let A (k : Fin 6) := K.curve (t (m k)) ∈ K.activeImage P
  have pair : ∃ i j, i ≠ j ∧ ∀ k, A k → k = i ∨ k = j := by
    by_cases hi : ∃ i, A i
    · obtain ⟨i,hi⟩ := hi
      by_cases hj : ∃ j, i ≠ j ∧ A j
      · obtain ⟨j,ij,hj⟩ := hj
        refine ⟨i,j,ij,?_⟩
        intro k hk
        by_contra! h
        exact sparse _ _ _ (inj.ne ij) (inj.ne h.1.symm) (inj.ne h.2.symm) hi hj hk
      obtain ⟨j,ji⟩ := exists_ne i
      exact ⟨i,j,ji.symm,fun k hk => Or.inl (by
        by_contra ki
        exact hj ⟨k,Ne.symm ki,hk⟩)⟩
    exact ⟨0,1,by decide,fun k hk => (hi ⟨k,hk⟩).elim⟩
  obtain ⟨i,j,ne,cover⟩ := pair
  refine ⟨i,j,ne,?_⟩
  intro k side
  apply cover k
  have zero : P = {y | H y - d = 0} := by simp only [hp, sub_eq_zero]
  have hz : H (K.curve (t (m k))) - d = 0 := by
    simpa only [zero, mem_setOf_eq] using on (m k)
  change K.curve (t (m k)) ∈ K.activeImage P
  rw [zero]
  exact (K.curve_mem_activeImage_zero_iff (h := fun y => H y - d) hz).mpr side

end
end Tame.Ray.Box
