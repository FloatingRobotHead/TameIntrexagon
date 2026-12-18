module

public import CommonAdmission
public import RestrictPair

@[expose] public section

/-!
# What remains when the section admits both signs at an endpoint

Prescribing positive starts and negative ends is then possible for
a suitable plane equation. Every record in the component excludes
the displacement (1,-1) from this restricted cone.
-/
namespace Tame.Ray.Box.Common
open Set Filter Topology Split Displacement
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n k : ℕ}

theorem excluded (same : A.I = A.J) (E : PlaneEquation A.P)
    (trim : Trimmed (A.test m n k) A.P A.I A.J (A.b (cell m n k)))
    {z : (A.test m n k).S}
    (hz : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k))) :
    ¬ (A.test m n k).restrictedCone E z.val opposing (1,-1) := by
  intro hit
  obtain ⟨on,sp⟩ := (A.pin.universal _ E).1 z hz
  obtain ⟨i,j,lt,si,sj,ci,cj⟩ := (A.test m n k).restricted_pair
    (A.control.marked _).reg on sp hit
  have sg : A.Signed E 1 (-1) i j z := ⟨hz,lt,si,sj⟩
  rcases record_bands same trim hz with band|band
  · have l := (signed_labels sg band).2
    simp only [Bool.false_eq_true,↓reduceIte] at l
    have h : j = 1 ∨ j = 3 := by omega
    rcases h with rfl|rfl
    · change (0:ℝ) ≤ -1 * - -1 at cj
      norm_num at cj
    · change (0:ℝ) ≤ 1 * -1 at cj
      norm_num at cj
  have l := (signed_labels sg band).1
  simp only [↓reduceIte] at l
  have h : i = 2 ∨ i = 4 := by omega
  rcases h with rfl|rfl
  · change (0:ℝ) ≤ -1 * 1 at ci
    norm_num at ci
  · change (0:ℝ) ≤ 1 * -1 at ci
    norm_num at ci

def Obstruction (A : ScaleArray K L) (E : PlaneEquation A.P) (m n k : ℕ) : Prop :=
  ∀ z : (A.test m n k).S,
    (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
    (∀ i, let h := fun t => E.H (K.curve t) - E.d
          let s := (A.test m n k).time z.val i
          upAt h s ∨ downAt h s → Allowed (upAt h s) (downAt h s) (opposing i)) ∧
    ¬ (A.test m n k).restrictedCone E z.val opposing (1,-1)

def Conclusion (A : ScaleArray K L) : Prop :=
  ∃ E : PlaneEquation A.P, (∀ r, ArmEnd K E.H E.d A.I r) ∧
    ((∃ F : PlaneEquation A.P,
      (F = E ∨ F = E.flip) ∧ ArmEnd K F.H F.d A.I false ∧ ArmEnd K (-F.H) (-F.d) A.I true ∧
      ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Obstruction A F m n k) ∨
     ((∀ r, ¬ ArmEnd K (-E.H) (-E.d) A.I r) ∧
       ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop, Test A E m n k))

theorem conclusion (same : A.I = A.J) : Conclusion A := by
  obtain ⟨E,both,h⟩ := reduction same
  refine ⟨E,both,?_⟩
  rcases h with ⟨r,hr⟩|h
  · left
    have choose : ∃ F : PlaneEquation A.P, (F = E ∨ F = E.flip) ∧
        ArmEnd K F.H F.d A.I false ∧ ArmEnd K (-F.H) (-F.d) A.I true := by
      cases r
      · exact ⟨E.flip,Or.inr rfl,hr,by simpa [PlaneEquation.flip] using both true⟩
      exact ⟨E,Or.inl rfl,both false,hr⟩
    obtain ⟨F,eq,ini,term⟩ := choose
    refine ⟨F,eq,ini,term,?_⟩
    filter_upwards [A.separate] with m hm
    intro n
    filter_upwards [hm n] with k trim z hz
    exact ⟨admission same ini term trim hz,excluded same F trim hz⟩
  exact Or.inr h

end
end Tame.Ray.Box.Common
