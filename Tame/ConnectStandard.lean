module

public import Tame.Reference

@[expose] public section

/-!
# From the rational sample to the standard hexagon

After one linear change of coordinates the straight interpolation of
corresponding vertices preserves embeddedness. Each pair of edges has
a single linear functional witnessing their separation all along the path.
-/

namespace Tame.Lift
open Set
noncomputable section

def standard : Fin 6 → Space :=
  ![!₂[-1,0,0], !₂[1/4,1/4,1], !₂[1/2,1/4,-1],
    !₂[0,-1,0], !₂[0,1,0], !₂[1,0,-1/4]]

namespace Bridge

/-- The linear part of the map aligning the four frame vertices.
Removing the translation preserves all comparisons in each projection. -/
def align : Space →ₗ[ℝ] Space where
  toFun x := !₂[(3*x 0 - 5*x 2)/8, (-x 0 + 16*x 1 - x 2)/8, (-x 0 - x 2)/2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

theorem align_injective : Function.Injective align := by
  intro x y h
  have h₀ := congrArg (fun p : Space => p 0) h
  have h₁ := congrArg (fun p : Space => p 1) h
  have h₂ := congrArg (fun p : Space => p 2) h
  change (3*x 0 - 5*x 2)/8 = (3*y 0 - 5*y 2)/8 at h₀
  change (-x 0 + 16*x 1 - x 2)/8 = (-y 0 + 16*y 1 - y 2)/8 at h₁
  change (-x 0 - x 2)/2 = (-y 0 - y 2)/2 at h₂
  ext i
  fin_cases i <;> simp <;> linarith only [h₀,h₁,h₂]

def frameEquiv : Space ≃ᵃ[ℝ] Space :=
  (LinearEquiv.ofBijective align
    ⟨align_injective,LinearMap.injective_iff_surjective.mp align_injective⟩).toAffineEquiv

def project (n : ℝ × ℝ × ℝ) (x : Space) := n.1 * x 0 + n.2.1 * x 1 + n.2.2 * x 2

theorem project_edge (n : ℝ × ℝ × ℝ) (x y : Space) (t : ℝ) :
    project n (edge x y t) = (1-t) * project n x + t * project n y := by
  simp [project,edge]
  ring

/-- A separating direction for two half-open segments. A single strict
inequality suffices since neither segment includes its final vertex. -/
def Test (n : ℝ × ℝ × ℝ) (P : Fin 6 → Space) (i j : Fin 6) :=
  project n (P i) < project n (P j) ∧
  project n (P (i+1)) ≤ project n (P j) ∧
  project n (P i) ≤ project n (P (j+1)) ∧
  project n (P (i+1)) ≤ project n (P (j+1))

def normal : Fin 6 → Fin 6 → ℝ × ℝ × ℝ
  | 0, 1 => (1,0,-1)
  | 0, 2 => (0,-1,-1)
  | 0, 3 => (1,0,-1)
  | 0, 4 => (1,0,-1)
  | 0, 5 => (0,0,-1)
  | 1, 2 => (0,-1,-1)
  | 1, 3 => (-5,0,1)
  | 1, 4 => (1,1,0)
  | 1, 5 => (0,-1,0)
  | 2, 3 => (0,1,2)
  | 2, 4 => (0,1,1)
  | 2, 5 => (0,1,1)
  | 3, 4 => (2,1,0)
  | 3, 5 => (-1,0,-19)
  | 4, 5 => (-1,-2,0)
  | _, _ => (0,0,0)

private theorem aligned (x : Space) :
    align x = !₂[(3*x 0 - 5*x 2)/8, (-x 0 + 16*x 1 - x 2)/8, (-x 0 - x 2)/2] := rfl

private theorem third {α : Type} (a b c : α) : (![a,b,c] : Fin 3 → α) 2 = c := rfl

private def coordinates : Fin 6 → Space
  | 0 => !₂[-1,0,0]
  | 1 => !₂[1/4,1/4,1]
  | 2 => !₂[1/2,1/4,-1]
  | 3 => !₂[0,-1,0]
  | 4 => !₂[0,1,0]
  | 5 => !₂[1,0,-1/4]

private theorem std_eq : standard = coordinates := by funext i; fin_cases i <;> rfl

private def successor : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0

private theorem succ_eq (i : Fin 6) : i + 1 = successor i := by fin_cases i <;> rfl

set_option maxHeartbeats 2400000 in
theorem endpoints (i j : Fin 6) (h : i < j) :
    Test (normal i j) (align ∘ sample) i j ∧ Test (normal i j) standard i j := by
  fin_cases i <;> fin_cases j <;> first
    | exact (not_lt.mpr (by decide) h).elim
    | simp only [Test, succ_eq, successor, normal, Function.comp_apply, sample,
        aligned, std_eq, coordinates]
      norm_num [project,third]


def interpolate (P Q : Fin 6 → Space) (t : Time) (i : Fin 6) := edge (P i) (Q i) t

theorem Test.interpolate {P Q : Fin 6 → Space} {n : ℝ × ℝ × ℝ} {i j : Fin 6}
    (hp : Test n P i j) (hq : Test n Q i j) (t : Time) :
    Test n (Bridge.interpolate P Q t) i j := by
  have ht := sub_nonneg.mpr t.property.2
  have weak {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) :
      (1-t.val)*a + t.val*b ≤ (1-t.val)*c + t.val*d :=
    add_le_add (mul_le_mul_of_nonneg_left h ht) (mul_le_mul_of_nonneg_left k t.property.1)
  simp only [Test, Bridge.interpolate, project_edge]
  refine ⟨?_,weak hp.2.1 hq.2.1,weak hp.2.2.1 hq.2.2.1,weak hp.2.2.2 hq.2.2.2⟩
  rcases t.property.1.eq_or_lt with z|pos
  · simpa [← z] using hp.1
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.1.le ht)
    (mul_lt_mul_of_pos_left hq.1 pos)

theorem Test.distinct {P : Fin 6 → Space} {n : ℝ × ℝ × ℝ} {i j : Fin 6}
    (h : Test n P i j) (s t : EdgeTime) : polygonMap P (i,s) ≠ polygonMap P (j,t) := by
  let a := project n (P i)
  let b := project n (P (i+1))
  let c := project n (P j)
  let d := project n (P (j+1))
  have strict : (1-s.val)*a + s.val*b < c :=
    calc
      _ < (1-s.val)*c + s.val*c := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left h.1 (sub_pos.mpr s.property.2))
        (mul_le_mul_of_nonneg_left h.2.1 s.property.1)
      _ = c := by ring
  have weak : (1-s.val)*a + s.val*b ≤ d :=
    calc
      _ ≤ (1-s.val)*d + s.val*d := add_le_add
        (mul_le_mul_of_nonneg_left h.2.2.1 (sub_nonneg.mpr s.property.2.le))
        (mul_le_mul_of_nonneg_left h.2.2.2 s.property.1)
      _ = d := by ring
  intro hit
  have eq := congrArg (project n) hit
  simp only [polygonMap, project_edge] at eq
  let x := (1-s.val)*a + s.val*b
  have lt : x < (1-t.val)*c + t.val*d :=
    calc
      _ = (1-t.val)*x + t.val*x := by ring
      _ < _ := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left strict (sub_pos.mpr t.property.2))
        (mul_le_mul_of_nonneg_left weak t.property.1)
  exact lt.ne eq

theorem embedded (t : Time) : Function.Injective
    (polygonMap (interpolate (align ∘ sample) standard t)) := by
  let P := interpolate (align ∘ sample) standard t
  have test (i j : Fin 6) (lt : i < j) : Test (normal i j) P i j := by
    obtain ⟨hp,hq⟩ := endpoints i j lt
    exact hp.interpolate hq t
  have ne (i j : Fin 6) (ij : i ≠ j) : P i ≠ P j := by
    rcases ij.lt_or_gt with h|h
    · exact fun e => (test i j h).1.ne (congrArg _ e)
    · exact fun e => (test j i h).1.ne (congrArg _ e.symm)
  rintro ⟨i,s⟩ ⟨j,r⟩ e
  rcases lt_trichotomy i j with h|rfl|h
  · exact ((test i j h).distinct s r e).elim
  · have diff : (s.val - r.val) • (P (i+1) - P i) = 0 := by
      change edge (P i) (P (i+1)) s = edge (P i) (P (i+1)) r at e
      rw [← sub_eq_zero] at e
      convert e using 1
      unfold edge
      module
    have shift : ∀ k : Fin 6, k+1 ≠ k := by decide
    have sr := (smul_eq_zero.mp diff).resolve_right (sub_ne_zero.mpr (ne _ _ (shift i)))
    exact Prod.ext rfl (Subtype.ext (sub_eq_zero.mp sr))
  · exact ((test j i h).distinct r s e.symm).elim

theorem isotopy : AmbientIsotopic (range (polygonMap (align ∘ sample)))
    (range (polygonMap standard)) := by
  have cont : Continuous (interpolate (align ∘ sample) standard) := by
    apply continuous_pi
    intro i
    unfold interpolate edge
    fun_prop
  have iso := embedded_hexagon_path _ cont embedded
  have e0 : interpolate (align ∘ sample) standard 0 = align ∘ sample := by
    funext i
    exact edge_zero _ _
  have e1 : interpolate (align ∘ sample) standard 1 = standard := by
    funext i
    exact edge_one _ _
  rwa [e0,e1] at iso

end Bridge

theorem sample_of_standard
    (h : AmbientIsotopic (Set.range (polygonMap standard)) (torusTrefoil true)) :
    TrefoilHexagon sample := by
  have aligned : TrefoilHexagon (Bridge.frameEquiv ∘ sample) := by
    refine ⟨?_,true,Bridge.isotopy.trans h⟩
    rw [polygonMap_affine]
    exact Bridge.frameEquiv.injective.comp sample_embedded
  simpa only [Function.comp_def, AffineEquiv.symm_apply_apply] using
    aligned.affine Bridge.frameEquiv.symm

end
end Tame.Lift
