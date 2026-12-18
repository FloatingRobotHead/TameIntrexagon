module

public import Tame.Statement
public import Tame.Model
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Lifting a planar record

The first case of the signed-column lemma. The frame is allowed to be
singular. The height vector annihilates both relations on the six vertices.
If a triple with zero heights spans the image plane and another height is
nonzero, the new affine map is an equivalence.
-/

namespace Tame.Lift
open Model
noncomputable section

/-- Send indices in traversal order (A,U,V,W,Z,D) to their column indices
(V,U,Z,W,A,D). -/
def cyclicIndex : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 1
  | 2 => 0
  | 3 => 3
  | 4 => 2
  | 5 => 5

theorem cyclicIndex_bijective : Function.Bijective cyclicIndex := by
  let inv : Fin 6 → Fin 6 := ![2,1,4,3,0,5]
  have left : Function.LeftInverse inv cyclicIndex := by intro i; fin_cases i <;> rfl
  have right : Function.RightInverse inv cyclicIndex := by intro i; fin_cases i <;> rfl
  exact ⟨left.injective, right.surjective⟩

def toSpace (q : Point) : Space := !₂[q.1,q.2.1,q.2.2]

/-- Model vertices in column order. Compose with cyclicIndex for polygon edges. -/
def modelSpaceVertex (p : ℝ) (v w : Point) (r : Fin 6) : Space :=
  toSpace (vertex p v w r)

def scalar (c s x y : ℝ) : Space →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Space c +
  (s • EuclideanSpace.projₗ 0 + x • EuclideanSpace.projₗ 1 +
    y • EuclideanSpace.projₗ 2 : Space →ₗ[ℝ] ℝ).toAffineMap

theorem scalar_eval (c s x y : ℝ) (q : Point) :
    scalar c s x y (toSpace q) = form c s x y q := by
  change c + (s*q.1 + x*q.2.1 + y*q.2.2) = _
  unfold form
  ring

/-- Realize every height in the two-row kernel by an actual affine functional. -/
theorem scalar_of_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    {h : Fin 6 → ℝ} (ker : kernel (changed p b d v w) h) :
    ∃ a : Space →ᵃ[ℝ] ℝ, ∀ r, a (modelSpaceVertex p v w r) = h r := by
  obtain ⟨c,s,x,y,eq⟩ := (kernel_iff_affine p b d hb hd v w h).mp ker
  exact ⟨scalar c s x y,fun r => (scalar_eval _ _ _ _ _).trans (eq r)⟩

/-- The codomain of the original projection and of its lift is the same
ambient space. The two fixed differences span the plane and n is transverse. -/
def Transverse (P : Fin 6 → Space) (n : Space) (i j k : Fin 6) : Prop :=
  Submodule.span ℝ {P j - P i, P k - P i, n} = ⊤

def InPlane (P : Fin 6 → Space) (i j k l : Fin 6) : Prop :=
  P l - P i ∈ Submodule.span ℝ {P j - P i, P k - P i}

theorem invertible_lift {Q P : Fin 6 → Space} {n : Space} {h : Fin 6 → ℝ}
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse P n i j k) (plane : InPlane P i j k l)
    (g : Space →ᵃ[ℝ] Space) (eq : ∀ r, g (Q r) = P r + h r • n) :
    Function.Bijective g := by
  let R := LinearMap.range g.linear
  have mem (r : Fin 6) : P r + h r • n - P i ∈ R := by
    refine ⟨Q r - Q i, ?_⟩
    have he := g.linearMap_vsub (Q r) (Q i)
    rwa [vsub_eq_sub, vsub_eq_sub, eq r, eq i, hi, zero_smul, add_zero] at he
  have mj : P j - P i ∈ R := by simpa only [hj,zero_smul,add_zero] using mem j
  have mk : P k - P i ∈ R := by simpa only [hk,zero_smul,add_zero] using mem k
  have ml : P l - P i ∈ R := by
    obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp plane
    exact e ▸ R.add_mem (R.smul_mem a mj) (R.smul_mem b mk)
  have mn : n ∈ R := by
    apply (R.smul_mem_iff hl).mp
    have e : P l + h l • n - P i - (P l - P i) = h l • n := by abel
    exact e ▸ R.sub_mem (mem l) ml
  have full : R = ⊤ := by
    apply top_unique
    unfold Transverse at span
    rw [← span]
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨mj,Set.insert_subset_iff.mpr ⟨mk,Set.singleton_subset_iff.mpr mn⟩⟩
  have sur : Function.Surjective g.linear := LinearMap.range_eq_top.mp full
  exact g.linear_bijective_iff.mp ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩

/-- A noncollinear fixed triple allows the singular frame map to be lifted
to an affine equivalence without moving any of its zero-height vertices. -/
theorem of_kernel {p b d : ℝ} {v w : Point} (hb : b ≠ 0) (hd : d ≠ 0)
    {h : Fin 6 → ℝ} (ker : kernel (changed p b d v w) h)
    (f : Space →ᵃ[ℝ] Space) (n : Space)
    {P : Fin 6 → Space} (proj : ∀ r, f (modelSpaceVertex p v w r) = P r)
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse P n i j k) (plane : InPlane P i j k l) :
    ∃ e : Space ≃ᵃ[ℝ] Space, ∀ r, e (modelSpaceVertex p v w r) = P r + h r • n := by
  obtain ⟨a,ha⟩ := scalar_of_kernel hb hd ker
  let L := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight n
  let g := f + L.toAffineMap.comp a
  have eq (r) : g (modelSpaceVertex p v w r) = P r + h r • n := by
    change f (modelSpaceVertex p v w r) + a (modelSpaceVertex p v w r) • n = _
    rw [proj,ha]
  exact ⟨AffineEquiv.ofBijective (invertible_lift hi hj hk hl span plane g eq),eq⟩


/-- The actual signed columns, with positive coefficients at distinct labels.
Signs are represented by nonzero reals. Only the half-line matters. -/
structure Dependence (f : Fin 6 → ℝ × ℝ) (sg : Fin 6 → ℝ) (u v w : Fin 6) where
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  a : ℝ
  b : ℝ
  c : ℝ
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  su : sg u ≠ 0
  sv : sg v ≠ 0
  sw : sg w ≠ 0
  relation : (a * sg u) • (orient u • f u) +
    (b * sg v) • (orient v • f v) + (c * sg w) • (orient w • f w) = 0

namespace Dependence
variable {f : Fin 6 → ℝ × ℝ} {sg : Fin 6 → ℝ} {u v w : Fin 6}
    (d : Dependence f sg u v w)

def height (i : Fin 6) :=
  if i = u then d.a * sg i else if i = v then d.b * sg i else if i = w then d.c * sg i else 0

theorem support (i : Fin 6) (hu : i ≠ u) (hv : i ≠ v) (hw : i ≠ w) : d.height i = 0 := by
  simp [height,hu,hv,hw]

theorem at_u : d.height u = d.a * sg u := by simp [height]
theorem at_v : d.height v = d.b * sg v := by simp [height,d.uv.symm]
theorem at_w : d.height w = d.c * sg w := by simp [height,d.uw.symm,d.vw.symm]

theorem ne_u : d.height u ≠ 0 := by rw [d.at_u]; exact mul_ne_zero d.pa.ne' d.su
theorem ne_v : d.height v ≠ 0 := by rw [d.at_v]; exact mul_ne_zero d.pb.ne' d.sv
theorem ne_w : d.height w ≠ 0 := by rw [d.at_w]; exact mul_ne_zero d.pc.ne' d.sw

theorem same_sign (i : Fin 6) (h : d.height i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ d.height i = r * sg i := by
  by_cases hu : i = u
  · subst i; exact ⟨_, d.pa, d.at_u⟩
  by_cases hv : i = v
  · subst i; exact ⟨_, d.pb, d.at_v⟩
  by_cases hw : i = w
  · subst i; exact ⟨_, d.pc, d.at_w⟩
  exact (h (d.support i hu hv hw)).elim

private theorem row_three (r : Fin 6 → ℝ) :
    row r d.height = d.a * sg u * (orient u * r u) +
      d.b * sg v * (orient v * r v) + d.c * sg w * (orient w * r w) := by
  rw [row_sum, ← Finset.sum_subset (Finset.subset_univ ({u,v,w} : Finset (Fin 6)))]
  · rw [Finset.sum_insert (by simp [d.uv, d.uw]), Finset.sum_pair d.vw,
        d.at_u, d.at_v, d.at_w, add_assoc]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [d.support i hi.1 hi.2.1 hi.2.2, zero_mul]

theorem kernel : Model.kernel f d.height := by
  rw [Model.kernel, d.row_three, d.row_three]
  exact ⟨congrArg Prod.fst d.relation, congrArg Prod.snd d.relation⟩

end Dependence

end
end Tame.Lift
