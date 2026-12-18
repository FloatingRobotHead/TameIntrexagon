module
public import BoundaryRank

/-!
# The terminal cycle space and the boundary cycle space

Send a choice of tetrahedra and a boundary cycle to their sum as
triangle chains. On the kernel the tetrahedron coefficients agree
across adjacent tetrahedra. There is at most one dimension of relations.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Function Set Module
noncomputable section
variable {I : Type} [Fintype I] {S B : Skeleton}

structure RelativeRows (S B : Skeleton) (I : Type) [Fintype I] where
  rows : Vec S.f →ₗ[Bit] Bits I
  bd : Vec S.f →ₗ[Bit] Vec B.f
  onto : Surjective bd
  cycles : ∀ x, rows (S.d₁ x) = 0
  chain : ∀ x, ∃ y, bd (S.d₁ x) = B.d₁ y
  constant : ∀ w : I → Bit, (∀ i j, (∃ t : Fin S.f, rows (atom t) = atom i + atom j ∧
    bd (atom t) = 0) → w i = w j) → ∀ i j, w i = w j

namespace RelativeRows
variable (A : RelativeRows S B I)
abbrev Chains (B : Skeleton) (I : Type) := Dual Bit (Bits I) × LinearMap.ker B.d₁.dualMap

def combine : Chains B I →ₗ[Bit] Dual Bit (Vec S.f) :=
  A.rows.dualMap.coprod (A.bd.dualMap.comp (LinearMap.ker B.d₁.dualMap).subtype)

theorem image : LinearMap.range A.combine ≤ LinearMap.ker S.d₁.dualMap := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  change u (A.rows (S.d₁ x)) + v.val (A.bd (S.d₁ x)) = 0
  obtain ⟨y,eq⟩ := A.chain x
  rw [A.cycles,eq,map_zero,zero_add]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp v.property) y

theorem common (a : LinearMap.ker A.combine) (i j : I) :
    a.val.1 (atom i) = a.val.1 (atom j) := by
  refine A.constant (fun i => a.val.1 (atom i)) ?_ i j
  rintro k l ⟨t,eq,no⟩
  have h : a.val.1 (A.rows (atom t)) + a.val.2.val (A.bd (atom t)) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp a.property) _
  rw [eq,no,map_zero,add_zero,map_add] at h
  exact cancel_bit h

theorem kernel [Nonempty I] : finrank Bit (LinearMap.ker A.combine) ≤ 1 := by
  let i := Classical.arbitrary I
  let ev : LinearMap.ker A.combine →ₗ[Bit] Bit :=
    { toFun := fun a => a.val.1 (atom i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Injective ev := by
    intro a b e
    have first : a.val.1 = b.val.1 := by
      apply (Pi.basisFun Bit I).ext
      exact fun j => (A.common a j i).trans (e.trans (A.common b i j))
    apply Subtype.ext
    refine Prod.ext first (Subtype.ext ?_)
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := A.onto x
    have ha : a.val.1 (A.rows y) + a.val.2.val (A.bd y) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp a.property) y
    have hb : b.val.1 (A.rows y) + b.val.2.val (A.bd y) = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp b.property) y
    rw [first] at ha
    exact add_left_cancel (ha.trans hb.symm)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

include A in
theorem lower [Nonempty I] (ex : S.AllExact) (ne : Nonempty (Fin S.v)) :
    (B.b₂ : ℤ) ≤ S.chi - Nat.card I := by
  obtain ⟨i⟩ := ne
  have rank := LinearMap.finrank_range_add_finrank_ker (K := Bit) (V := Chains B I) (V₂ := Dual Bit (Vec S.f)) A.combine
  change _ + _ = finrank Bit (Dual Bit (Bits I) × LinearMap.ker B.d₁.dualMap) at rank
  letI : Module.Free Bit (LinearMap.ker B.d₁.dualMap) := Module.Free.of_divisionRing Bit (LinearMap.ker B.d₁.dualMap)
  rw [Module.finrank_prod (R := Bit) (M := Dual Bit (Bits I)) (M' := LinearMap.ker B.d₁.dualMap),Subspace.dual_finrank_eq,finrank_pi] at rank
  have le : finrank Bit (LinearMap.range A.combine) ≤ S.b₂ := Submodule.finrank_mono A.image
  have one := A.kernel
  have e := S.chi_defect
  have ex' := Submodule.finrank_mono (S.allExact_iff.mp ex)
  have v := S.vertex_lower i
  rw [Nat.card_eq_fintype_card]
  change _ + _ = _ + B.b₂ at rank
  omega

end RelativeRows
end
end WeakSakuma.Terminal
end
