module
public import TetraParity

/-!
# Even incidence on the boundary

Summing the mod-two identities for all tetrahedra cancels the internal
triangles in pairs. The remaining sum on the boundary vanishes on each
edge coordinate, so every boundary edge has even incidence.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

theorem boundary_column_sum (S B : Skeleton) (s : I → Finset (Fin S.f))
    (par : ∀ i (x : Vec S.e), ∑ t ∈ s i, S.d₁ x t = 0)
    (b : Fin B.f ↪ Fin S.f)
    (pair : ∀ t : Fin S.f, {i : I | t ∈ s i}.ncard = if t ∈ Set.range b then 1 else 2)
    (x : Vec S.e) : ∑ t, S.d₁ x (b t) = 0 := by
  have count (t : Fin S.f) :
      (Finset.univ.filter (fun i => t ∈ s i)).card = if t ∈ Set.range b then 1 else 2 := by
    rw [← pair,← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  have row (i : I) : (∑ t, if t ∈ s i then S.d₁ x t else 0) = 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,par]
  have col (t : Fin S.f) : (∑ i : I, if t ∈ s i then S.d₁ x t else 0) =
      if t ∈ Set.range b then S.d₁ x t else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,count]
    split
    · rw [one_smul]
    rw [two_smul,ZModModule.add_self]
  have total := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_comm] at total
  simp_rw [col] at total
  have eq : Finset.univ.filter (fun t => t ∈ Set.range b) = Finset.univ.map b := by
    ext t
    simp [Set.mem_range]
  rw [← Finset.sum_filter,eq,Finset.sum_map] at total
  exact total

theorem boundary_even_incidence (S B : Skeleton) (s : I → Finset (Fin S.f))
    (par : ∀ i (x : Vec S.e), ∑ t ∈ s i, S.d₁ x t = 0)
    (b : Fin B.f ↪ Fin S.f) (e : Fin B.e ↪ Fin S.e)
    (pair : ∀ t : Fin S.f, {i : I | t ∈ s i}.ncard = if t ∈ Set.range b then 1 else 2)
    (chain : ∀ x : Vec S.e, S.d₁ x ∘ b = B.d₁ (x ∘ e)) (dis : B.Distinct) :
    ∀ i, Even (Finset.univ.filter (fun t => i ∈ B.sidesOf t)).card := by
  intro i
  have atom_eq : atom (e i) ∘ e = atom i := by
    funext j
    simp [atom,Pi.basisFun_apply,Pi.single_apply]
  have h := boundary_column_sum S B s par b pair (atom (e i))
  change ∑ t, (S.d₁ (atom (e i)) ∘ b) t = 0 at h
  rw [chain,atom_eq] at h
  simp only [Skeleton.side_bit dis,Finset.sum_boole] at h
  rw [Nat.even_iff,← ZMod.val_natCast,h,ZMod.val_zero]

end
end WeakSakuma.Terminal
end
