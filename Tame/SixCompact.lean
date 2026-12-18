module

public import Tame.Continuum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Tame.LineList

@[expose] public section

/-!
# A compact exhaustion of the geometric six-secant lines

The six contacts can occur anywhere on the knot. For each fixed positive
lower bound on their mutual distances, the incidence conditions are closed
on the product of six copies of the knot and the unit sphere.
-/

namespace Tame
open Set Metric Ray Ray.Box
open scoped RealInnerProductSpace
noncomputable section

/-- All lines through six distinct points, including lines carrying
a straight subarc. No order or separation of components is imposed. -/
def allSixLines (K : Knot) : Set (Set Space) :=
  {L | ∃ (t : Fin 6 → Space), Function.Injective t ∧
    (∀ i, t i ∈ range K.curve) ∧ (∀ i, t i ∈ L) ∧
    L = axisLine (t 0) (t 1 - t 0)}

namespace SixContacts

abbrev Data (K : Knot) := (Fin 6 → range K.curve) × sphere (0 : Space) 1

variable {K : Knot}

def pt (x : Data K) (i : Fin 6) : Space := (x.1 i).val

def line (x : Data K) := axisLine (pt x 0) x.2.val

theorem cpt (i : Fin 6) : Continuous (fun x : Data K => pt x i) :=
  ((continuous_apply i).comp (show Continuous (fun x : Data K => x.1) from continuous_fst)).subtype_val

theorem cdist {f : Data K → Space} (hf : Continuous f) :
    Continuous (fun x => infDist (f x) (line x)) := by
  have h (x : Data K) : ‖x.2.val‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using x.2.property
  have eq (x : Data K) : infDist (f x) (line x) =
      ‖f x - pt x 0 - ⟪f x - pt x 0,x.2.val⟫ • x.2.val‖ :=
    axis_distance _ _ _ (h x)
  simp_rw [eq]
  have c := hf.sub (cpt (K := K) 0)
  have d : Continuous (fun x : Data K => x.2.val) := continuous_snd.subtype_val
  have hh := (c.sub ((c.inner (𝕜 := ℝ) d).smul d)).norm
  convert hh using 1

def codes (x : Data K) : Space → ℝ := lineCode (line x)

theorem ccodes (K : Knot) : Continuous (codes (K := K)) := by
  apply continuous_pi
  intro y
  exact cdist (f := fun _ : Data K => y) continuous_const

def tuples (K : Knot) (n : ℕ) : Set (Data K) :=
  {x | ∀ i j : Fin 6, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (pt x i) (pt x j)} ∩
  {x | ∀ i : Fin 6, pt x i ∈ line x}

theorem compact_tuples (K : Knot) (n : ℕ) : IsCompact (tuples K n) := by
  letI : CompactSpace (range K.curve) := isCompact_iff_compactSpace.mp (knot_compact K)
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have inc (x : Data K) (i : Fin 6) : pt x i ∈ line x ↔ infDist (pt x i) (line x) = 0 :=
    (axisLine_closed (pt x 0) x.2.val).mem_iff_infDist_zero (axisLine_nonempty _ _)
  apply IsClosed.isCompact
  unfold tuples
  refine IsClosed.inter ?_ ?_
  · simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((cpt (K := K) i).dist (cpt (K := K) j))
  · simp only [inc,setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (cdist (cpt (K := K) i)) continuous_const

open Filter Topology in
theorem bounds {t : Fin 6 → Space} (inj : Function.Injective t) :
    ∃ n : ℕ, ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (t i) (t j) := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (t i) (t j) from
    h.exists
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ne : i = j
  · exact Eventually.of_forall fun _ h => False.elim (h ne)
  have pos : 0 < dist (t i) (t j) := dist_pos.mpr (inj.ne ne)
  exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds pos)).mono (fun _ h _ => h.le)

theorem from_tuple {n : ℕ} {x : Data K} (hx : x ∈ tuples K n) :
    line x ∈ allSixLines K := by
  have inj : Function.Injective (pt x) := by
    intro i j he
    by_contra ne
    have h := hx.1 i j ne
    rw [he,dist_self] at h
    exact (not_lt.mpr h) (by positivity)
  refine ⟨pt x,inj,fun i => (x.1 i).property,hx.2,?_⟩
  exact (chord_line (A := pt x 0) (V := x.2.val) (hx.2 0) (hx.2 1)
    (inj.ne (show (0 : Fin 6) ≠ 1 by decide))).symm

theorem to_tuple {L : Set Space} (h : L ∈ allSixLines K) :
    ∃ n : ℕ, ∃ x ∈ tuples K n, line x = L := by
  obtain ⟨t,inj,onK,onL,eq⟩ := h
  obtain ⟨n,hn⟩ := bounds inj
  let v := t 1 - t 0
  have nv : v ≠ 0 := sub_ne_zero.mpr (inj.ne (show (1 : Fin 6) ≠ 0 by decide))
  let u : sphere (0 : Space) 1 := ⟨‖v‖⁻¹ • v,by
    rw [mem_sphere,dist_zero_right,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nv)]⟩
  let x : Data K := ((fun i => ⟨t i,onK i⟩),u)
  have el : line x = L := by
    rw [eq]
    change axisLine (t 0) (‖v‖⁻¹ • v) = axisLine (t 0) v
    unfold axisLine
    rw [Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr nv)).isUnit]
  refine ⟨n,x,⟨hn,?_⟩,el⟩
  intro i
  rw [el]
  exact onL i

end SixContacts

open SixContacts in
theorem six_line_cover (K : Knot) :
    ∃ S : ℕ → Set (Space → ℝ), (∀ i, IsCompact (S i)) ∧
      (⋃ i, S i) = lineCode '' allSixLines K := by
  refine ⟨fun i => (codes (K := K)) '' tuples K i,fun i => (compact_tuples K i).image (ccodes K),?_⟩
  apply Subset.antisymm
  · intro f hf
    obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hf
    exact ⟨line x,from_tuple hx,rfl⟩
  · rintro _ ⟨L,hL,rfl⟩
    obtain ⟨n,x,hx,rfl⟩ := to_tuple hL
    exact mem_iUnion.mpr ⟨n,x,hx,rfl⟩

end
end Tame
