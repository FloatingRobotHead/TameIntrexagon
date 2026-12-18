module
public import SquarePL

/-!
# Convex polyhedral regions for continuous finite affine selections

Record the weak ordering of the candidate values at a point.
A segment from that point to any point satisfying the same weak
inequalities keeps the strict inequalities until its far endpoint.
The chosen formula thus stays valid up to and including the endpoint.
-/

@[expose] public section
namespace WeakSakuma
open Set Topology
noncomputable section
open unitInterval

/-- Relative intersections with finitely many closed affine halfplanes. -/
def PolyhedralOn (S R : Set (ℝ × ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c a b : ι → ℝ),
    R = {x ∈ S | ∀ i, c i + a i * x.1 + b i * x.2 ≤ 0}

/-- A finite convex polyhedral cover, with one affine formula per region. -/
def PiecewiseAffine (S : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (R : ι → Set (ℝ × ℝ)) (c a b : ι → ℝ),
    (∀ x ∈ S, ∃ i, x ∈ R i) ∧ ∀ i, PolyhedralOn S (R i) ∧ Convex ℝ (R i) ∧
      IsClosed ((Subtype.val : ↥S → _) ⁻¹' R i) ∧ (∀ x ∈ R i, f x = c i + a i * x.1 + b i * x.2)

variable {S R : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}

theorem PolyhedralOn.subset (h : PolyhedralOn S R) : R ⊆ S := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact fun _ hx => hx.1

theorem PolyhedralOn.closed (h : PolyhedralOn S R) :
    IsClosed ((Subtype.val : ↥S → _) ⁻¹' R) := by
  obtain ⟨ι,_,c,a,b,rfl⟩ := h
  have he : ((Subtype.val : ↥S → _) ⁻¹' {x ∈ S | ∀ i, c i + a i * x.1 + b i * x.2 ≤ 0}) =
      ⋂ i, {x : ↥S | c i + a i * x.val.1 + b i * x.val.2 ≤ 0} := by
    ext x
    simp
  rw [he]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem PolyhedralOn.closed_of_closed (h : PolyhedralOn S R) (hs : IsClosed S) :
    IsClosed R := by
  have e := hs.isClosedMap_subtype_val _ h.closed
  rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h.subset)] at e

theorem affine_blend (c a b : ℝ) (x y : ℝ × ℝ) (u v : ℝ) (h : u + v = 1) :
    c + a * (u • x + v • y).1 + b * (u • x + v • y).2 =
    u * (c + a * x.1 + b * x.2) + v * (c + a * y.1 + b * y.2) := by
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -c * h

theorem PolyhedralOn.convex (h : PolyhedralOn S R) (hs : Convex ℝ S) : Convex ℝ R := by
  obtain ⟨ι,_,c,a,b,rfl⟩ := h
  intro x hx y hy u v hu hv uv
  refine ⟨hs hx.1 hy.1 hu hv uv,?_⟩
  intro i
  rw [affine_blend _ _ _ _ _ _ _ uv]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu (hx.2 i))
    (mul_nonpos_of_nonneg_of_nonpos hv (hy.2 i))

namespace FiniteAffine

variable {ι : Type} [Finite ι]

/-- On a half-open interval where coincidences with one candidate are
unchanged, that candidate cannot be left by a continuous selection.
Closedness of its equality set supplies the missing endpoint. -/
theorem stay {F : I → ℝ} (g : ι → I → ℝ) (cf : Continuous F) (cg : ∀ j, Continuous (g j))
    (hits : ∀ t, ∃ j, F t = g j t) (i : ι) (start : F 0 = g i 0)
    (fixed : ∀ j, ∀ t ∈ Ico (0 : I) 1, g i t = g j t ↔ g i 0 = g j 0) :
    F 1 = g i 1 := by
  let A (j : ι) := {t | F t = g j t}
  have closed (j) : IsClosed (A j) := isClosed_eq cf (cg j)
  let J := {j | g i 0 ≠ g j 0}
  let B := ⋃ j : ↥J, A j.val
  have cb : IsClosed B := isClosed_iUnion_of_finite fun j => closed j.val
  have cover : Ico (0 : I) 1 ⊆ A i ∪ B := by
    intro t ht
    obtain ⟨j,hj⟩ := hits t
    by_cases e : g i 0 = g j 0
    · exact Or.inl (hj.trans ((fixed j t ht).mpr e).symm)
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  have all : Ico (0 : I) 1 ⊆ A i := by
    intro t ht
    by_contra no
    have tb : t ∈ B := (cover ht).resolve_left no
    obtain ⟨s,hs,hi,hb⟩ := isPreconnected_closed_iff.mp isPreconnected_Ico (A i) B
      (closed i) cb cover ⟨0,⟨le_rfl,zero_lt_one⟩,start⟩ ⟨t,ht,tb⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact j.property ((fixed j.val s hs).mp ((show F s = g i s from hi).symm.trans hj))
  have cl := closure_minimal all (closed i)
  rw [closure_Ico zero_ne_one] at cl
  exact cl ⟨zero_le_one,le_rfl⟩

end FiniteAffine


namespace FiniteAffine

variable {ι : Type} [Finite ι]

theorem same_eq {u v x y t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hu : u ≤ v → x ≤ y) (hv : v ≤ u → y ≤ x) :
    (1 - t) * u + t * x = (1 - t) * v + t * y ↔ u = v := by
  constructor
  · intro e
    rcases lt_trichotomy u v with h|h|h
    · exact False.elim ((add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left h (sub_pos.mpr ht'))
        (mul_le_mul_of_nonneg_left (hu h.le) ht)).ne e)
    · exact h
    · exact False.elim ((add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left h (sub_pos.mpr ht'))
        (mul_le_mul_of_nonneg_left (hv h.le) ht)).ne e.symm)
  · intro e
    rw [le_antisymm (hu e.le) (hv e.ge),e]

def candidate (c a b : ι → ℝ) (i : ι) (x : ℝ × ℝ) :=
  c i + a i * x.1 + b i * x.2

def ordering (g : ι → (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : Set (ι × ι) :=
  {ij | g ij.1 x ≤ g ij.2 x}

def cell (S : Set (ℝ × ℝ)) (g : ι → (ℝ × ℝ) → ℝ) (r : Set (ι × ι)) :=
  {y ∈ S | r ⊆ ordering g y}

theorem polyhedral_cell (S : Set (ℝ × ℝ)) (c a b : ι → ℝ) (r : Set (ι × ι)) :
    PolyhedralOn S (cell S (candidate c a b) r) := by
  refine ⟨↥r,inferInstance,fun p => c p.val.1 - c p.val.2,fun p => a p.val.1 - a p.val.2,
    fun p => b p.val.1 - b p.val.2,?_⟩
  ext y
  change y ∈ S ∧ r ⊆ ordering (candidate c a b) y ↔ y ∈ S ∧ _
  apply and_congr_right
  intro _
  constructor
  · intro h p
    have hi : candidate c a b p.val.1 y ≤ candidate c a b p.val.2 y := h p.property
    unfold candidate at hi
    linarith
  intro h p hp
  have hi := h ⟨p,hp⟩
  change candidate c a b p.1 y ≤ candidate c a b p.2 y
  unfold candidate
  dsimp at hi
  linarith

theorem on_cell (c a b : ι → ℝ) (cf : ContinuousOn f S) (hs : Convex ℝ S)
    (hits : ∀ x ∈ S, ∃ j, f x = candidate c a b j x)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (le : ordering (candidate c a b) x ⊆ ordering (candidate c a b) y)
    (i : ι) (hi : f x = candidate c a b i x) : f y = candidate c a b i y := by
  let g := candidate c a b
  let p (t : I) := (1 - t.val) • x + t.val • y
  have cp : Continuous p := by unfold p; fun_prop
  have hx' : p 0 = x := by simp [p]
  have hy' : p 1 = y := by simp [p]
  have mem (t : I) : p t ∈ S :=
    hs hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have cg (j) : Continuous (g j) := by unfold g candidate; fun_prop
  have blend (j) (t : I) : g j (p t) = (1 - t.val) * g j x + t.val * g j y :=
    affine_blend _ _ _ _ _ _ _ (sub_add_cancel _ _)
  have along : f (p 1) = g i (p 1) := by
    refine stay (F := f ∘ p) (fun j => g j ∘ p) (cf.comp_continuous cp mem)
      (fun j => (cg j).comp cp) (fun t => hits _ (mem t)) i ?_ ?_
    · simpa only [Function.comp_apply,hx'] using hi
    intro j t ht
    simp only [Function.comp_apply,hx',blend]
    exact same_eq t.property.1 (show t.val < 1 from ht.2)
      (fun h => le (a := (i,j)) h) (fun h => le (a := (j,i)) h)
  simpa only [hy'] using along

/-- Continuous selection from a finite set of affine formulas gives a
cover by closed convex regions cut out by the pairwise comparisons. -/
theorem piecewise (hf : FiniteAffine S f) (cf : ContinuousOn f S) (hs : Convex ℝ S) :
    PiecewiseAffine S f := by
  classical
  obtain ⟨J,hJ,c,a,b,hits⟩ := hf
  let g := candidate c a b
  let ord (x : ↥S) := ordering g x.val
  let P := range ord
  choose x hx using fun p : ↥P => (show ∃ z, ord z = p.val from p.property)
  choose i hi using fun p : ↥P => hits _ (x p).property
  refine ⟨↥P,inferInstance,fun p => cell S g p.val,fun p => c (i p),fun p => a (i p),
    fun p => b (i p),?_,?_⟩
  · intro z hz
    exact ⟨⟨ord ⟨z,hz⟩,mem_range_self _⟩,hz,Subset.rfl⟩
  intro p
  have poly := polyhedral_cell S c a b p.val
  refine ⟨poly,poly.convex hs,poly.closed,?_⟩
  intro y hy
  have le : ord (x p) ⊆ ordering g y := by rw [hx]; exact hy.2
  exact on_cell c a b cf hs hits (x p).property hy.1 le (i p) (hi p)

end FiniteAffine

end
end WeakSakuma
