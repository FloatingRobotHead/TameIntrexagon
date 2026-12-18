module
public import Piece

/-!
# A lower bound for the Euler characteristic of a piece

On the used vertices and edges take the ordinary mod-two coboundary.
Its rank is at most the number of used vertices minus one because it
annihilates the constants. If every edge cycle bounds inside the given
faces, the kernel of the dual map has dimension at most the face count.
-/

@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Set Function Module
noncomputable section

variable (S : Skeleton) (A : Finset (Fin S.f))

/-- Extend a coordinate vector by zero outside a finite set. -/
def extendBits {n : ℕ} (D : Finset (Fin n)) : Bits ↥D →ₗ[Bit] Vec n :=
  LinearMap.pi fun i => if h : i ∈ D then readBit (⟨i,h⟩ : ↥D) else 0

private theorem extendBits_in {n : ℕ} {D : Finset (Fin n)} (x : Bits ↥D)
    (i : Fin n) (hi : i ∈ D) : extendBits D x i = x ⟨i,hi⟩ := by
  simp [extendBits,hi,readBit]

/-- Read only the coordinates indexed by the given set. -/
def restrictBits {n : ℕ} (D : Finset (Fin n)) : Vec n →ₗ[Bit] Bits ↥D :=
  LinearMap.pi fun i => readBit i.val

private theorem restrict_extend {n : ℕ} (D : Finset (Fin n)) (x : Bits ↥D) :
    restrictBits D (extendBits D x) = x := by
  funext i
  exact extendBits_in x i.val i.property

private theorem restrict_atom_off {n : ℕ} {D : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ D) : restrictBits D (atom i) = 0 := by
  funext j
  change atom i j.val = 0
  have ne : j.val ≠ i := fun e => hi (e ▸ j.property)
  simp [atom,Pi.basisFun_apply,ne]

/-- Dual vectors on the used coordinates can be evaluated as sums over
subsets of those coordinates, even on ambient inputs. -/
private theorem piece_support {n : ℕ} (D : Finset (Fin n)) (φ : Dual Bit (Bits ↥D)) :
    ∃ C ⊆ D, ∀ x : Vec n, φ (restrictBits D x) = ∑ i ∈ C, x i := by
  obtain ⟨C,eq⟩ := dual_support (φ.comp (restrictBits D))
  have ev (x : Vec n) : φ (restrictBits D x) = ∑ i ∈ C, x i := by
    have h := DFunLike.congr_fun eq x
    rw [LinearMap.comp_apply,LinearMap.sum_apply] at h
    exact h
  refine ⟨C,?_,ev⟩
  intro i hi
  by_contra bad
  have h := ev (atom i)
  rw [restrict_atom_off bad,map_zero] at h
  simp [atom,Pi.basisFun_apply,Pi.single_apply,hi] at h

/-- The restrictions of the two coboundaries to a piece. -/
def pieceδ₀ : Bits ↥(S.usedVertices A) →ₗ[Bit] Bits ↥(S.usedEdges A) :=
  (restrictBits (S.usedEdges A)).comp (S.d₀.comp (extendBits (S.usedVertices A)))

def pieceδ₁ : Bits ↥(S.usedEdges A) →ₗ[Bit] Bits ↥A :=
  (restrictBits A).comp (S.d₁.comp (extendBits (S.usedEdges A)))

private theorem ends_used (i : ↥(S.usedEdges A)) :
    S.left i.val ∈ S.usedVertices A ∧ S.right i.val ∈ S.usedVertices A :=
  ⟨Finset.mem_biUnion.mpr ⟨i.val,i.property,by simp⟩,
   Finset.mem_biUnion.mpr ⟨i.val,i.property,by simp⟩⟩

private theorem pieceδ₀_eval (x : Bits ↥(S.usedVertices A)) (i : ↥(S.usedEdges A)) :
    S.pieceδ₀ A x i =
      x ⟨S.left i.val,(S.ends_used A i).1⟩ + x ⟨S.right i.val,(S.ends_used A i).2⟩ := by
  change extendBits _ x (S.left i.val) + extendBits _ x (S.right i.val) = _
  rw [extendBits_in x _ (S.ends_used A i).1,extendBits_in x _ (S.ends_used A i).2]

private theorem pieceδ₀_restrict (x : Vec S.v) :
    S.pieceδ₀ A (restrictBits (S.usedVertices A) x) = restrictBits (S.usedEdges A) (S.d₀ x) := by
  funext i
  rw [pieceδ₀_eval]
  rfl

theorem piece_constant (ne : A.Nonempty) : 1 ≤ finrank Bit (LinearMap.ker (S.pieceδ₀ A)) := by
  obtain ⟨t,ht⟩ := ne
  have he : S.i t ∈ S.usedEdges A :=
    Finset.mem_biUnion.mpr ⟨t,ht,by simp [sidesOf]⟩
  let w : ↥(S.usedVertices A) := ⟨_,(S.ends_used A ⟨_,he⟩).1⟩
  let const : Bit →ₗ[Bit] Bits ↥(S.usedVertices A) := LinearMap.pi fun _ => LinearMap.id
  have into (x : Bit) : const x ∈ LinearMap.ker (S.pieceδ₀ A) := by
    apply LinearMap.mem_ker.mpr
    funext i
    rw [pieceδ₀_eval]
    exact ZModModule.add_self x
  have inj : Injective (const.codRestrict _ into) :=
    fun _ _ h => congrFun (congrArg Subtype.val h) w
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

theorem piece_filling_image
    (fill : ∀ C ⊆ S.usedEdges A, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∃ Y ⊆ A, ∀ x : Vec S.e, ∑ t ∈ Y, S.d₁ x t = ∑ i ∈ C, x i) :
    LinearMap.ker (S.pieceδ₀ A).dualMap ≤ LinearMap.range (S.pieceδ₁ A).dualMap := by
  intro φ hφ
  obtain ⟨C,sub,ev⟩ := piece_support _ φ
  have cycle (z : Vec S.v) : ∑ i ∈ C, S.d₀ z i = 0 := by
    rw [← ev,← S.pieceδ₀_restrict]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hφ) _
  obtain ⟨Y,small,eq⟩ := fill C sub cycle
  let ψ := (∑ t ∈ Y, readBit t).comp (extendBits A)
  refine ⟨ψ,?_⟩
  apply LinearMap.ext
  intro u
  let x := extendBits (S.usedEdges A) u
  have eu : φ u = ∑ i ∈ C, x i := by
    simpa only [x,restrict_extend] using ev x
  change (∑ t ∈ Y, readBit t) (extendBits A (S.pieceδ₁ A u)) = φ u
  rw [LinearMap.sum_apply,eu,← eq]
  apply Finset.sum_congr rfl
  intro t ht
  exact extendBits_in (S.pieceδ₁ A u) t (small ht)

theorem piece_lower_of_fill (ne : A.Nonempty)
    (fill : ∀ C ⊆ S.usedEdges A, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∃ Y ⊆ A, ∀ x : Vec S.e, ∑ t ∈ Y, S.d₁ x t = ∑ i ∈ C, x i) :
    1 ≤ S.euler A := by
  have verts := (S.pieceδ₀ A).finrank_range_add_finrank_ker
  have edges := (S.pieceδ₀ A).dualMap.finrank_range_add_finrank_ker
  have faces := (S.pieceδ₁ A).dualMap.finrank_range_le
  have constant := S.piece_constant A ne
  have le := Submodule.finrank_mono (S.piece_filling_image A fill)
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq] at edges
  rw [Subspace.dual_finrank_eq] at faces
  simp only [Bits,finrank_pi,Fintype.card_coe] at verts edges faces constant le
  unfold euler
  omega

theorem piece_lower (_tri : S.Triangles) (_dis : S.Distinct) (ne : A.Nonempty)
    (fill : ∀ C ⊆ S.usedEdges A, (∀ z : Vec S.v, ∑ i ∈ C, S.d₀ z i = 0) →
      ∃ Y ⊆ A, ∀ x : Vec S.e, ∑ t ∈ Y, S.d₁ x t = ∑ i ∈ C, x i) :
    1 ≤ S.euler A := S.piece_lower_of_fill A ne fill

end
end WeakSakuma.Terminal.Skeleton
end
