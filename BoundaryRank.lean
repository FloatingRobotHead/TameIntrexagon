module
public import SakumaIII

/-!
# Boundary ranks without a choice of connected components

A vertex cocycle is constant on every triangle. Give each triangle that
constant as coefficient. Even incidence at each edge makes the resulting
chain a cycle. When the triangles cover the vertices the map is injective,
so the Euler count is at most twice the dimension of the cycle space.
-/
@[expose] public section
namespace WeakSakuma.Terminal.Skeleton
open Module
noncomputable section
variable (S : Skeleton)

/-- Dimension of the space of triangle cycles in the two-skeleton. -/
def b₂ := finrank Bit (LinearMap.ker S.d₁.dualMap)

/-- Assign each triangle the input value at a chosen vertex. -/
def vertexChain : Vec S.v →ₗ[Bit] Dual Bit (Vec S.f) :=
  ∑ t, (readBit (S.left (S.i t))).smulRight (readBit t)

theorem vertexChain_eval (x : Vec S.v) (y : Vec S.f) :
    S.vertexChain x y = ∑ t, x (S.left (S.i t)) * y t := by
  rw [vertexChain,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem vertexChain_atom (x : Vec S.v) (t : Fin S.f) :
    S.vertexChain x (atom t) = x (S.left (S.i t)) := by
  rw [vertexChain_eval]
  simp [atom,Pi.basisFun_apply,Pi.single_apply]

theorem vertex_constant {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀) (a : Fin S.e) :
    x (S.left a) = x (S.right a) := by
  have h0 : x (S.left a) + x (S.right a) = 0 := congrFun (LinearMap.mem_ker.mp h) a
  exact (eq_neg_of_add_eq_zero_left h0).trans (ZMod.neg_eq_self_mod_two _)

theorem triangle_constant (tri : S.Triangles) {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀)
    {t : Fin S.f} {a : Fin S.e} (ha : a ∈ S.sidesOf t) :
    x (S.left (S.i t)) = x (S.left a) := by
  have ends {i u v} (e : S.Ends i u v) : x (S.left i) = x u ∧ x (S.left i) = x v := by
    have eq := S.vertex_constant h i
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,eq⟩
    exact ⟨eq,rfl⟩
  obtain ⟨u,v,w,e,f,g⟩ := tri t
  simp only [sidesOf,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rfl
  · exact (ends e).2.trans (ends f).1.symm
  exact (ends e).1.trans (ends g).2.symm

/-- At each edge all nonzero summands agree, and the number of
incident triangles is even. -/
theorem vertexChain_cycle (tri : S.Triangles) (dis : S.Distinct)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
    {x : Vec S.v} (h : x ∈ LinearMap.ker S.d₀) :
    S.vertexChain x ∈ LinearMap.ker S.d₁.dualMap := by
  apply LinearMap.mem_ker.mpr
  apply (Pi.basisFun Bit (Fin S.e)).ext
  intro a
  change S.vertexChain x (S.d₁ (atom a)) = 0
  rw [vertexChain_eval]
  have inc (t : Fin S.f) : x (S.left (S.i t)) * S.d₁ (atom a) t =
      if a ∈ S.sidesOf t then x (S.left a) else 0 := by
    rw [side_bit dis]
    split
    · rename_i ha
      rw [mul_one,S.triangle_constant tri h ha]
    rw [mul_zero]
  simp only [inc,← Finset.sum_filter,Finset.sum_const]
  obtain ⟨k,eq⟩ := even a
  rw [eq,add_smul,ZModModule.add_self]

/-- The triangle chain determines the original cocycle if every
vertex belongs to an edge and every edge lies on a triangle. -/
theorem vertexChain_inj (tri : S.Triangles)
    (cover : ∀ v, ∃ i, v = S.left i ∨ v = S.right i)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t) :
    Set.InjOn S.vertexChain (LinearMap.ker S.d₀ : Set (Vec S.v)) := by
  intro x hx y hy eq
  funext v
  obtain ⟨i,hv⟩ := cover v
  obtain ⟨t,ht⟩ := faces i
  have e := DFunLike.congr_fun eq (atom t)
  rw [vertexChain_atom,vertexChain_atom,S.triangle_constant tri hx ht,
    S.triangle_constant tri hy ht] at e
  rcases hv with rfl|rfl
  · exact e
  rw [← S.vertex_constant hx i,← S.vertex_constant hy i,e]

/-- Euler's formula with the defect of exactness displayed explicitly. -/
theorem chi_defect :
    S.chi + (finrank Bit (LinearMap.ker S.d₁) : ℤ) =
      (finrank Bit (LinearMap.ker S.d₀) : ℤ) + S.b₂ + finrank Bit (LinearMap.range S.d₀) := by
  have dim := S.d₁.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,Subspace.dual_finrank_eq,
    finrank_pi,Fintype.card_fin] at dim
  have edge := S.edgeRank
  have vert := S.vertexRank
  unfold chi b₂
  omega

variable (tri : S.Triangles) (dis : S.Distinct)
    (cover : ∀ v, ∃ i, v = S.left i ∨ v = S.right i)
    (faces : ∀ i, ∃ t, i ∈ S.sidesOf t)
    (even : ∀ i, Even (Finset.univ.filter (fun t => i ∈ S.sidesOf t)).card)
include tri dis cover faces even

theorem boundary_vertex_rank : finrank Bit (LinearMap.ker S.d₀) ≤ S.b₂ := by
  let f := (S.vertexChain.domRestrict (LinearMap.ker S.d₀)).codRestrict
    (LinearMap.ker S.d₁.dualMap) (fun x => S.vertexChain_cycle tri dis even x.property)
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (S.vertexChain_inj tri cover faces x.property y.property (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective inj

/-- No connectivity or exactness assumption is required. -/
theorem boundary_bound : S.chi ≤ 2 * (S.b₂ : ℤ) := by
  have le := S.boundary_vertex_rank tri dis cover faces even
  have eq := S.chi_defect
  have sub := Submodule.finrank_mono (S.complex tri)
  omega

/-- Equality forces exactness in degree one and equality of the
vertex and triangle kernel dimensions. -/
theorem boundary_exact (lower : 2 * (S.b₂ : ℤ) ≤ S.chi) :
    S.AllExact ∧ finrank Bit (LinearMap.ker S.d₀) = S.b₂ := by
  have le := S.boundary_vertex_rank tri dis cover faces even
  have eq := S.chi_defect
  have sub := Submodule.finrank_mono (S.complex tri)
  have dim : finrank Bit (LinearMap.range S.d₀) = finrank Bit (LinearMap.ker S.d₁) := by omega
  exact ⟨S.allExact_iff.mpr (Submodule.eq_of_le_of_finrank_eq (S.complex tri) dim).ge,by omega⟩

end
end WeakSakuma.Terminal.Skeleton
end
