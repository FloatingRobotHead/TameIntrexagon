module
public import ArrBox
public import Polygonal

/-!
# Preserving marked polygons under passage to subfaces

Weak sign tests suffice to encode any closed segment. Choose a
parameter functional of increment one along the segment and test that
its transverse projection is constant. A zero functional suffices in
the degenerate case. The construction is stable under finite unions.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Radial
noncomputable section

def PlaneMarked (U : Set R3) : Prop :=
  ∃ S : Set PlaneTest, S.Finite ∧ ∀ x ∈ U, ∀ y : R3,
    (∀ p ∈ S, 0 ≤ p.eval x → 0 ≤ p.eval y) →
    (∀ p ∈ S, p.eval x ≤ 0 → p.eval y ≤ 0) → y ∈ U

namespace PlaneMarked
variable {U V : Set R3}
theorem inter (u : PlaneMarked U) (v : PlaneMarked V) : PlaneMarked (U ∩ V) := by
  obtain ⟨S,s,h⟩ := u
  obtain ⟨T,t,g⟩ := v
  refine ⟨S ∪ T,s.union t,fun x hx y a b => ?_⟩
  exact ⟨h x hx.1 y (fun p m => a p (Or.inl m)) (fun p m => b p (Or.inl m)),
    g x hx.2 y (fun p m => a p (Or.inr m)) (fun p m => b p (Or.inr m))⟩

theorem iUnion {ι : Type} [Finite ι] {R : ι → Set R3} (h : ∀ i, PlaneMarked (R i)) :
    PlaneMarked (⋃ i,R i) := by
  choose S fin all using h
  refine ⟨⋃ i,S i,finite_iUnion fin,fun x hx y a b => ?_⟩
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i,all i x hx y (fun p m => a p (mem_iUnion.mpr ⟨i,m⟩))
    (fun p m => b p (mem_iUnion.mpr ⟨i,m⟩))⟩

theorem le (L : R3 →ₗ[ℝ] ℝ) (c : ℝ) : PlaneMarked {x | L x ≤ c} := by
  by_cases h : L = 0
  · subst L
    exact ⟨∅,finite_empty,fun _ hx _ _ _ => hx⟩
  let p : PlaneTest := ⟨L,h,c⟩
  exact ⟨{p},finite_singleton _,fun x hx y _ b => sub_nonpos.mp (b p rfl (sub_nonpos.mpr hx))⟩

theorem ge (L : R3 →ₗ[ℝ] ℝ) (c : ℝ) : PlaneMarked {x | c ≤ L x} := by
  by_cases h : L = 0
  · subst L
    exact ⟨∅,finite_empty,fun _ hx _ _ _ => hx⟩
  let p : PlaneTest := ⟨L,h,c⟩
  exact ⟨{p},finite_singleton _,fun x hx y a _ => sub_nonneg.mp (a p rfl (sub_nonneg.mpr hx))⟩

theorem level (L : R3 →ₗ[ℝ] ℝ) (c : ℝ) : PlaneMarked {x | L x = c} := by
  have eq : {x | L x = c} = {x | L x ≤ c} ∩ {x | c ≤ L x} := by
    ext x; exact le_antisymm_iff
  rw [eq]
  exact (le L _).inter (ge L _)

theorem fiber (P : R3 →ₗ[ℝ] R3) (c : R3) : PlaneMarked {x | P x = c} := by
  have eq : {x | P x = c} = {x | (Ambient.p₁.comp P) x = c.1} ∩
      ({x | (Ambient.p₂.comp P) x = c.2.1} ∩ {x | (Ambient.p₃.comp P) x = c.2.2}) := by
    ext x
    change P x = c ↔ (P x).1 = c.1 ∧ (P x).2.1 = c.2.1 ∧ (P x).2.2 = c.2.2
    exact ⟨fun h => by rw [h]; simp,fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
  rw [eq]
  exact (level _ _).inter ((level _ _).inter (level _ _))

theorem parameter (v : R3) :
    ∃ q : R3 →ₗ[ℝ] ℝ, q v ∈ Icc (0:ℝ) 1 ∧ q v • v = v := by
  by_cases zero : v = 0
  · exact ⟨0,by simp,by simp [zero]⟩
  obtain ⟨f,_,n⟩ := Ambient.pivot₁ zero
  let q : R3 →ₗ[ℝ] ℝ := (f v)⁻¹ • f
  have e : q v = 1 := inv_mul_cancel₀ n
  exact ⟨q,by simp [e],by rw [e,one_smul]⟩

theorem segment (a b : R3) : PlaneMarked (_root_.segment ℝ a b) := by
  let v := b-a
  obtain ⟨q,hq,e⟩ := parameter v
  let P : R3 →ₗ[ℝ] R3 := LinearMap.id - q.smulRight v
  have eq : _root_.segment ℝ a b =
      {x | q a ≤ q x} ∩ ({x | q x ≤ q a + 1} ∩ {x | P x = P a}) := by
    rw [segment_eq_image']
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      change q a ≤ q (a + t • v) ∧ q (a + t • v) ≤ q a + 1 ∧ P (a + t • v) = P a
      have p : P v = 0 := sub_eq_zero.mpr e.symm
      rw [map_add,map_smul,smul_eq_mul,map_add,map_smul,p,smul_zero,add_zero]
      exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hq.1),
        add_le_add_right (mul_le_one₀ ht.2 hq.1 hq.2) _,rfl⟩
    rintro ⟨hl,hh,h⟩
    change q a ≤ q x at hl
    change q x ≤ q a + 1 at hh
    change x - q x • v = a - q a • v at h
    refine ⟨q x - q a,⟨sub_nonneg.mpr hl,by linarith⟩,?_⟩
    change a + (q x - q a) • v = x
    rw [sub_smul,← add_sub_assoc,add_comm a,add_sub_assoc,← h]
    abel
  rw [eq]
  exact (ge _ _).inter ((le _ _).inter (fiber _ _))

theorem polygon {U : Set R3} (h : Polygonal U) : PlaneMarked U := by
  obtain ⟨ι,fi,a,b,rfl⟩ := h
  exact iUnion (fun i => segment (a i) (b i))

end PlaneMarked

theorem polygon_arrangement {F : Domain → R3} (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F) (R : ℝ)
    {M : Set R3} (poly : Polygonal M) :
    ∃ (J : Type) (_ : Fintype J) (A : Arrangement J), A.region = exterior F R ∧
      (∀ x ∈ A.region, x ∉ inside F R → ∀ y, A.label x ⊆ A.label y → y ∉ inside F R) ∧
      ∀ x ∈ M, ∀ y, A.label x ⊆ A.label y → y ∈ M := by
  obtain ⟨S,fin,h⟩ := PlaneMarked.polygon poly
  obtain ⟨J,fj,A,e,tests,b⟩ := exterior_arrangement_extra cf hi ho pl R fin
  refine ⟨J,fj,A,e,b,fun x hx y m => h x hx y ?_ ?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := tests hp
    exact (A.sub_iff.mp m).1 i
  intro p hp
  obtain ⟨i,rfl⟩ := tests hp
  exact (A.sub_iff.mp m).2 i

end
end WeakSakuma
end
