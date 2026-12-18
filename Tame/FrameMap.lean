module

public import Tame.Reduction

@[expose] public section

/-!
# The spatial frame at split endpoints

Section 2 of the manuscript assigns a spatial position to each of the four
frame vertices. The corresponding affine map is defined even for dependent
endpoints. The two additional points can be moved independently in model
coordinates. Only the unperturbed ray formulas use nonzero stations.
-/

namespace Tame.Lift
open Model
noncomputable section

variable (A U W Z : Space) (p : ℝ)

/-- The affine map from the model frame to the four assigned endpoints. -/
def frameMap : Space →ᵃ[ℝ] Space :=
  let O := (1/2 : ℝ) • (A + U)
  let B := (1-p) • W + p • Z
  AffineMap.const ℝ Space O +
    ((EuclideanSpace.projₗ 0).smulRight (B-O) +
     (EuclideanSpace.projₗ 1).smulRight (Z-W) +
     (EuclideanSpace.projₗ 2).smulRight ((1/2 : ℝ) • (A-U)) :
        Space →ₗ[ℝ] Space).toAffineMap

theorem frameMap_apply (q : Point) :
    frameMap A U W Z p (toSpace q) =
      (1/2 : ℝ) • (A + U) +
      (q.1 • ((1-p) • W + p • Z - (1/2 : ℝ) • (A + U)) +
       q.2.1 • (Z-W) + q.2.2 • ((1/2 : ℝ) • (A-U))) := by
  rfl

/-- The split endpoints and the two changed hits, in column order. -/
def framePoints (v w : Point) : Fin 6 → Space :=
  ![frameMap A U W Z p (toSpace v), U, Z, W, A, frameMap A U W Z p (toSpace w)]

theorem frameMap_projection (v w : Point) (r : Fin 6) :
    frameMap A U W Z p (modelSpaceVertex p v w r) = framePoints A U W Z p v w r := by
  fin_cases r <;> first | rfl | (simp [modelSpaceVertex, vertex, framePoints, frameMap_apply]; module)

/-- Red ray using the starting point nearest U when κ is small. -/
def redRay (μ κ b : ℝ) : Space :=
  (1-b) • (κ • A + (1-κ) • U) + b • ((1-p-X μ b) • W + (p+X μ b) • Z)

/-- Blue ray using the starting point nearest A when κ is small. -/
def blueRay (μ κ d : ℝ) : Space :=
  (1-d) • ((1-κ) • A + κ • U) + d • ((1-p+X μ d) • W + (p-X μ d) • Z)

theorem frameMap_red (μ κ : ℝ) {b : ℝ} (hb : b ≠ 0) :
    frameMap A U W Z p (toSpace (V μ κ b)) = redRay A U W Z p μ κ b := by
  have e : ξ μ b = b * X μ b := (mul_div_cancel₀ _ hb).symm
  rw [frameMap_apply]
  simp only [V, redRay, e]
  module

theorem frameMap_blue (μ κ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    frameMap A U W Z p (toSpace (D μ κ d)) = blueRay A U W Z p μ κ d := by
  have e : ξ μ d = d * X μ d := (mul_div_cancel₀ _ hd).symm
  rw [frameMap_apply]
  simp only [D, blueRay, e]
  module

/-- The linear part has exactly the direction space of the assigned frame.
The equality also covers the coplanar and collinear cases. -/
theorem frameMap_range :
    LinearMap.range (frameMap A U W Z p).linear =
      Submodule.span ℝ {U-A, W-A, Z-A} := by
  let M := Submodule.span ℝ {U-A, W-A, Z-A}
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hu : U-A ∈ M := Submodule.subset_span (by simp)
    have hw : W-A ∈ M := Submodule.subset_span (by simp)
    have hz : Z-A ∈ M := Submodule.subset_span (by simp)
    have eq : (frameMap A U W Z p).linear x =
        (-(x 0 + x 2)/2) • (U-A) + ((1-p)*x 0 - x 1) • (W-A) +
        (p*x 0 + x 1) • (Z-A) := by
      change 0 + (x 0 • ((1-p) • W + p • Z - (1/2 : ℝ) • (A+U)) +
        x 1 • (Z-W) + x 2 • ((1/2 : ℝ) • (A-U))) = _
      module
    rw [eq]
    exact M.add_mem (M.add_mem (M.smul_mem _ hu) (M.smul_mem _ hw)) (M.smul_mem _ hz)
  · let Q := modelSpaceVertex p (0,0,0) (0,0,0)
    have mem (r : Fin 6) : framePoints A U W Z p (0,0,0) (0,0,0) r - A ∈
        LinearMap.range (frameMap A U W Z p).linear := by
      refine ⟨Q r - Q 4, ?_⟩
      have h := (frameMap A U W Z p).linearMap_vsub (Q r) (Q 4)
      rw [vsub_eq_sub, vsub_eq_sub] at h
      simp only [Q, frameMap_projection] at h
      exact h
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨mem 1, Set.insert_subset_iff.mpr
      ⟨mem 3, Set.singleton_subset_iff.mpr (mem 2)⟩⟩

theorem frameMap_bijective_iff :
    Function.Bijective (frameMap A U W Z p) ↔
      Submodule.span ℝ {U-A, W-A, Z-A} = ⊤ := by
  rw [← frameMap_range, LinearMap.range_eq_top, ← AffineMap.linear_bijective_iff]
  exact ⟨fun h => h.2, fun h => ⟨LinearMap.injective_iff_surjective.mpr h, h⟩⟩

/-- Coplanarity only has to be checked at the four endpoints. -/
theorem frameMap_plane {H : Space →ₗ[ℝ] ℝ} {a : ℝ}
    (hA : H A = a) (hU : H U = a) (hW : H W = a) (hZ : H Z = a) (q : Point) :
    H (frameMap A U W Z p (toSpace q)) = a := by
  rw [frameMap_apply]
  simp only [map_add, map_sub, map_smul, hA, hU, hW, hZ, smul_eq_mul]
  ring

section Inscribed
variable (K : Knot) (t : Fin 6 → ℝ)

local notation "A₀" => K.curve (t 0)
local notation "U₀" => K.curve (t 1)
local notation "W₀" => K.curve (t 3)
local notation "Z₀" => K.curve (t 4)

/-- Take the four endpoints from the prescribed traversal of the source. -/
def knotFrame (p : ℝ) : Space →ᵃ[ℝ] Space := frameMap A₀ U₀ W₀ Z₀ p

variable {p : ℝ} {v w : Point}

theorem frame_at_time
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) (i : Fin 6) :
    framePoints A₀ U₀ W₀ Z₀ p v w (cyclicIndex i) = K.curve (t i) := by
  fin_cases i <;> first | rfl | exact red | exact blue

/-- For arbitrary changed triples, two hit equations suffice when the
split endpoints span space. The model trefoil is an explicit input. -/
theorem of_spanning_frame (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (span : Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀} = ⊤)
    (model : ModelTrefoil p v w)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    HasTrefoilHexagon K := by
  have bij := (frameMap_bijective_iff A₀ U₀ W₀ Z₀ p).mpr span
  apply of_invertible_image K model t ord width (AffineEquiv.ofBijective bij)
  intro i
  exact (frameMap_projection A₀ U₀ W₀ Z₀ p v w _).trans (frame_at_time K t red blue i)

/-- The same conclusion for the two unperturbed rays. The stations may
coincide and there is no comparison between them. -/
theorem of_spanning_nominal_frame {μ κ b d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (span : Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀} = ⊤)
    (model : ModelTrefoil p (V μ κ b) (D μ κ d))
    (red : redRay A₀ U₀ W₀ Z₀ p μ κ b = K.curve (t 2))
    (blue : blueRay A₀ U₀ W₀ Z₀ p μ κ d = K.curve (t 5)) :
    HasTrefoilHexagon K :=
  of_spanning_frame K t ord width span model
    ((frameMap_red A₀ U₀ W₀ Z₀ p μ κ hb).trans red)
    ((frameMap_blue A₀ U₀ W₀ Z₀ p μ κ hd).trans blue)

/-- For the planar branch, build the projection record from the same two hit
equations, a plane containing the four endpoints and a transverse direction. -/
def recordOfFrame (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5))
    {H : Space →ₗ[ℝ] ℝ} {a : ℝ} {n : Space} (unit : H n = 1)
    (hA : H A₀ = a) (hU : H U₀ = a) (hW : H W₀ = a) (hZ : H Z₀ = a) :
    Record K p v w where
  t := t
  ord := ord
  width := width
  P := framePoints A₀ U₀ W₀ Z₀ p v w
  at_time := frame_at_time K t red blue
  f := knotFrame K t p
  projection := frameMap_projection A₀ U₀ W₀ Z₀ p v w
  H := H
  a := a
  n := n
  unit := unit
  plane r := by
    rw [← frameMap_projection]
    exact frameMap_plane A₀ U₀ W₀ Z₀ p hA hU hW hZ _

/-- Any two ordered hits in a model trefoil frame give the conclusion or
a planar record with the original parameters and projection. No plane or
normal needs to be supplied. The latter case includes collinear records. -/
theorem hexagon_or_frame_record (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (model : ModelTrefoil p v w)
    (red : knotFrame K t p (toSpace v) = K.curve (t 2))
    (blue : knotFrame K t p (toSpace w) = K.curve (t 5)) :
    HasTrefoilHexagon K ∨
      ∃ R : Record K p v w, R.t = t ∧ R.f = knotFrame K t p ∧
        R.P = framePoints A₀ U₀ W₀ Z₀ p v w := by
  let M := Submodule.span ℝ {U₀-A₀, W₀-A₀, Z₀-A₀}
  by_cases span : M = ⊤
  · exact Or.inl (of_spanning_frame K t ord width span model red blue)
  right
  obtain ⟨n,hn⟩ : ∃ n : Space, n ∉ M := by
    by_contra! h
    exact span (top_unique (fun x _ => h x))
  have hn' : M.mkQ n ≠ 0 := fun h => hn ((Submodule.Quotient.mk_eq_zero M).mp h)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hn'
  let H := φ.comp M.mkQ
  have eq (x : Space) (hx : x-A₀ ∈ M) : H x = H A₀ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    have h : M.mkQ (x-A₀) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hx
    change φ (M.mkQ (x-A₀)) = 0
    rw [h, map_zero]
  exact ⟨recordOfFrame K t ord width red blue (H := H) (n := n) hφ rfl
    (eq U₀ (Submodule.subset_span (by simp))) (eq W₀ (Submodule.subset_span (by simp)))
    (eq Z₀ (Submodule.subset_span (by simp))), rfl, rfl, rfl⟩

end Inscribed
end
end Tame.Lift
