module

public import PLRegions
public import CorePL

/-!
# A common polyhedral cover for a square filling in three-space

Each of the three coordinates may use its own list of affine formulas.
The common refinement on the closed square consists of compact convex
intersections of closed affine halfplanes in the plane.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology Radial
noncomputable section

namespace PolyhedralOn

variable {S R Q : Set Plane}

theorem inter (h : PolyhedralOn S R) (k : PolyhedralOn S Q) :
    PolyhedralOn S (R ∩ Q) := by
  obtain ⟨ι,hι,c,a,b,rfl⟩ := h
  obtain ⟨κ,hκ,d,e,f,rfl⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c d,Sum.elim a e,Sum.elim b f,?_⟩
  ext x
  simp only [mem_inter_iff,mem_setOf_eq,Sum.forall,Sum.elim_inl,Sum.elim_inr]
  tauto

theorem trans (h : PolyhedralOn S R) (k : PolyhedralOn R Q) :
    PolyhedralOn S Q := by
  obtain ⟨ι,hι,c,a,b,rfl⟩ := h
  obtain ⟨κ,hκ,d,e,f,rfl⟩ := k
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c d,Sum.elim a e,Sum.elim b f,?_⟩
  ext x
  simp only [mem_setOf_eq,Sum.forall,Sum.elim_inl,Sum.elim_inr,and_assoc]

theorem square : PolyhedralOn univ slab := by
  refine ⟨Bool × Bool,inferInstance,fun _ => -1,
    fun i => if i.1 then (if i.2 then 1 else -1) else 0,
    fun i => if i.1 then 0 else (if i.2 then 1 else -1),?_⟩
  ext x
  simp [slab,Prod.norm_def,Real.norm_eq_abs,abs_le,Prod.forall,Bool.forall_bool]
  grind

theorem square_compact (h : PolyhedralOn slab R) : IsCompact R := by
  have he : slab = Metric.closedBall (0 : Plane) 1 := by
    ext x
    simp [slab,Metric.mem_closedBall]
  have hs : IsCompact slab := by rw [he]; exact isCompact_closedBall _ _
  exact hs.of_isClosed_subset (h.closed_of_closed hs.isClosed) h.subset

end PolyhedralOn

/-- A single cover of the square giving a simultaneous affine formula
for all three coordinates on each compact polyhedral region. -/
def PolyhedralMap (d : Plane → R3) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (R : ι → Set Plane) (c a b : ι → R3),
    (∀ x ∈ slab, ∃ i, x ∈ R i) ∧
    ∀ i, R i ⊆ slab ∧ PolyhedralOn univ (R i) ∧ Convex ℝ (R i) ∧ IsCompact (R i) ∧
      ∀ x ∈ R i, d x = c i + x.1 • a i + x.2 • b i

theorem PiecewiseAffine.three {d : Plane → R3}
    (h₁ : PiecewiseAffine slab (fun x => (d x).1))
    (h₂ : PiecewiseAffine slab (fun x => (d x).2.1))
    (h₃ : PiecewiseAffine slab (fun x => (d x).2.2)) : PolyhedralMap d := by
  obtain ⟨I,hI,R,c₁,a₁,b₁,p₁,f₁⟩ := h₁
  obtain ⟨J,hJ,S,c₂,a₂,b₂,p₂,f₂⟩ := h₂
  obtain ⟨K,hK,T,c₃,a₃,b₃,p₃,f₃⟩ := h₃
  refine ⟨I × J × K,inferInstance,fun i => R i.1 ∩ (S i.2.1 ∩ T i.2.2),
    fun i => (c₁ i.1,c₂ i.2.1,c₃ i.2.2),fun i => (a₁ i.1,a₂ i.2.1,a₃ i.2.2),
    fun i => (b₁ i.1,b₂ i.2.1,b₃ i.2.2),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := p₁ x hx
    obtain ⟨j,hj⟩ := p₂ x hx
    obtain ⟨k,hk⟩ := p₃ x hx
    exact ⟨(i,j,k),hi,hj,hk⟩
  rintro ⟨i,j,k⟩
  have poly := (f₁ i).1.inter ((f₂ j).1.inter (f₃ k).1)
  refine ⟨poly.subset,PolyhedralOn.square.trans poly,
    poly.convex (PolyhedralOn.square.convex convex_univ),poly.square_compact,?_⟩
  intro x hx
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (d x).1 = c₁ i + x.1 * a₁ i + x.2 * b₁ i
    rw [mul_comm x.1,mul_comm x.2]
    exact (f₁ i).2.2.2 x hx.1
  · change (d x).2.1 = c₂ j + x.1 * a₂ j + x.2 * b₂ j
    rw [mul_comm x.1,mul_comm x.2]
    exact (f₂ j).2.2.2 x hx.2.1
  · change (d x).2.2 = c₃ k + x.1 * a₃ k + x.2 * b₃ k
    rw [mul_comm x.1,mul_comm x.2]
    exact (f₃ k).2.2.2 x hx.2.2

theorem Formulas.polyhedral {d : Plane → R3} (h : Formulas slab d) (hd : ContinuousOn d slab) :
    PolyhedralMap d := by
  have hs := PolyhedralOn.square.convex convex_univ
  exact PiecewiseAffine.three (d := d) (h.1.piecewise hd.fst hs)
    (h.2.1.piecewise hd.snd.fst hs) (h.2.2.piecewise hd.snd.snd hs)

theorem SquareFilling.polyhedral {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    PolyhedralMap D.d := D.form.polyhedral D.cont

end
end WeakSakuma
