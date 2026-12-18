module

public import ConeReduction
public import Mathlib.Analysis.Convex.Strict

@[expose] public section

/-!
# Excluding four collinear contacts in a plane section

After removing one point it suffices that no open chord has a third
point of the section on it. This holds on a strictly supported arc,
or on the boundary of a closed strictly convex body in plane
coordinates. Taking the boundary in plane coordinates matters because
a planar convex body has empty interior in three-space.
-/
namespace Tame.Ray.Box
open Set Function
noncomputable section

def ThreeOnLines (K : Knot) (P : Set Space) : Prop :=
  ∀ X Y : Space, X ≠ Y → ∀ u v : ℝ, 1 < u → 1 < v → u ≠ v →
    X ∈ range K.curve ∩ P → Y ∈ range K.curve ∩ P →
    X + u • (Y - X) ∈ range K.curve ∩ P → X + v • (Y - X) ∈ range K.curve ∩ P →
    False

/-- No third point of the set lies strictly between two of its points. -/
def NoThreeOnLines (S : Set Space) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → a • x + b • y ∉ S

/-- Each point uniquely maximizes a linear functional on the set. -/
def StrictlySupported (S : Set Space) : Prop :=
  ∀ p ∈ S, ∃ H : Space →ₗ[ℝ] ℝ, ∀ q ∈ S, q ≠ p → H q < H p

variable {S T : Set Space} {K : Knot} {P : Set Space}

theorem NoThreeOnLines.mono (h : NoThreeOnLines S) (sub : T ⊆ S) : NoThreeOnLines T :=
  fun x hx y hy ne a b ha hb ab z => h x (sub hx) y (sub hy) ne a b ha hb ab (sub z)

theorem StrictlySupported.no_three (h : StrictlySupported S) : NoThreeOnLines S := by
  intro x hx y hy ne a b ha hb ab hz
  let z := a • x + b • y
  obtain ⟨H,top⟩ := h z hz
  have le (p) (hp : p ∈ S) : H p ≤ H z := by
    by_cases e : p = z
    · exact (congrArg H e).le
    exact (top p hp e).le
  have eq : a * H x + b * H y = a * H z + b * H z := by
    rw [← add_mul,ab,one_mul]
    exact (show H z = a * H x + b * H y by
      simp only [z,map_add,map_smul,smul_eq_mul]).symm
  by_cases e : x = z
  · have n : y ≠ z := fun f => ne (e.trans f.symm)
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le x hx) ha.le)
      (mul_lt_mul_of_pos_left (top y hy n) hb)).ne eq
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (top x hx e) ha)
    (mul_le_mul_of_nonneg_left (le y hy) hb.le)).ne eq

private theorem NoThreeOnLines.ordered (h : NoThreeOnLines S) {x d : Space}
    (nz : d ≠ 0) {r s t : ℝ} (rs : r < s) (st : s < t)
    (hr : x + r • d ∈ S) (hs : x + s • d ∈ S) (ht : x + t • d ∈ S) : False := by
  let b := (s-r)/(t-r)
  have pos := sub_pos.mpr (rs.trans st)
  have bp : 0 < b := div_pos (sub_pos.mpr rs) pos
  have bl : b < 1 := (div_lt_one pos).mpr (by linarith)
  have ne : x + r • d ≠ x + t • d :=
    fun e => (rs.trans st).ne (smul_left_injective ℝ nz (add_left_cancel e))
  apply h _ hr _ ht ne (1-b) b (sub_pos.mpr bl) bp (sub_add_cancel _ _)
  have eq : (1-b) * r + b * t = s := by
    have e : b * (t-r) = s-r := div_mul_cancel₀ _ pos.ne'
    linarith
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,
    eq,sub_add_cancel,one_smul]
  exact hs

theorem ThreeOnLines.of_no_three (e : Space)
    (h : NoThreeOnLines ((range K.curve ∩ P) \ {e})) : ThreeOnLines K P := by
  intro X Y xy u v hu hv uv hx hy hU hV
  let f (t : ℝ) := X + t • (Y-X)
  let S := (range K.curve ∩ P) \ {e}
  have nz : Y-X ≠ 0 := sub_ne_zero.mpr xy.symm
  have inj : Injective f := fun _ _ eq => smul_left_injective ℝ nz (add_left_cancel eq)
  have h₀ : f 0 = X := by simp [f]
  have h₁ : f 1 = Y := by simp [f]
  have mx : f 0 ∈ range K.curve ∩ P := h₀.symm ▸ hx
  have my : f 1 ∈ range K.curve ∩ P := h₁.symm ▸ hy
  have bad {r : ℝ} (hr : r ≤ 1) (wr : f r ∈ S) (wu : f u ∈ S) (wv : f v ∈ S) : False := by
    rcases lt_or_gt_of_ne uv with lt|lt
    · exact h.ordered nz (hr.trans_lt hu) lt wr wu wv
    exact h.ordered nz (hr.trans_lt hv) lt wr wv wu
  have off {r s : ℝ} (lt : r < s) (eq : f r = e) (mem : f s ∈ range K.curve ∩ P) :
      f s ∈ S :=
    ⟨mem,fun he => lt.ne (inj (eq.trans (show f s = e from he).symm))⟩
  by_cases x : f 0 = e
  · exact bad le_rfl (off zero_lt_one x my) (off (zero_lt_one.trans hu) x hU)
      (off (zero_lt_one.trans hv) x hV)
  have ox : f 0 ∈ S := ⟨mx,x⟩
  by_cases y : f 1 = e
  · exact bad zero_le_one ox (off hu y hU) (off hv y hV)
  have oy : f 1 ∈ S := ⟨my,y⟩
  by_cases z : f u = e
  · have ov : f v ∈ S :=
      ⟨hV,fun he => uv (inj (z.trans (show f v = e from he).symm))⟩
    exact h.ordered nz zero_lt_one hv ox oy ov
  exact h.ordered nz zero_lt_one hu ox oy ⟨hU,z⟩

theorem ThreeOnLines.of_support (e : Space)
    (h : StrictlySupported ((range K.curve ∩ P) \ {e})) : ThreeOnLines K P :=
  of_no_three e h.no_three

/-- In particular the section may consist of a strictly supported arc
and at most one other point. No smoothness of the arc is needed. -/
theorem ThreeOnLines.of_arc (e : Space) {γ : Time → Space}
    (arc : StrictlySupported (range γ)) (cover : range K.curve ∩ P ⊆ insert e (range γ)) :
    ThreeOnLines K P :=
  of_no_three e (arc.no_three.mono fun _ h => (cover h.1).resolve_left h.2)

/-- Read the convex boundary in any injective system of coordinates on
the plane. One exceptional point may be anywhere in that plane. -/
theorem ThreeOnLines.of_strictConvex (e : Space) (π : Space →ₗ[ℝ] ℝ × ℝ)
    (inj : InjOn π P) {B : Set (ℝ × ℝ)} (closed : IsClosed B) (strict : StrictConvex ℝ B)
    (cover : MapsTo π ((range K.curve ∩ P) \ {e}) (frontier B)) : ThreeOnLines K P := by
  apply of_no_three e
  intro x hx y hy ne a b ha hb ab z
  have mem (p) (hp : p ∈ (range K.curve ∩ P) \ {e}) : π p ∈ B :=
    closed.closure_eq ▸ (cover hp).1
  apply (cover z).2
  rw [map_add,map_smul,map_smul]
  exact strict (mem x hx) (mem y hy) (fun eq => ne (inj hx.1.2 hy.1.2 eq)) ha hb ab

end
end Tame.Ray.Box
