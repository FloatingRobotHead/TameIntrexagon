module

public import Tame.Statement
public import Tame.KnotRay

@[expose] public section

/-!
# Reading a periodic polygon on a uniform grid

The half-open parameter interval of each edge gives a bijection between
the finite family of parametrized edges and the half-open period of the
curve. The final edge returns to the first sample by periodicity.
-/
namespace Tame
open Set Function
noncomputable section

def gridTime {n : ℕ} (a : Fin (n+3) × EdgeTime) : ℝ :=
  ((a.1.val : ℝ) + a.2.val) / (n + 3 : ℝ)

private theorem gridTime_mem {n : ℕ} (a : Fin (n+3) × EdgeTime) :
    gridTime a ∈ Ico (0 : ℝ) 1 := by
  have pos : 0 < (n + 3 : ℝ) := by positivity
  have step : (a.1.val : ℝ) + 1 ≤ (n + 3 : ℝ) := by exact_mod_cast a.1.isLt
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) a.2.property.1) pos.le,?_⟩
  rw [gridTime,div_lt_iff₀ pos,one_mul]
  exact (add_lt_add_right a.2.property.2 _).trans_le step

private theorem gridTime_inj (n : ℕ) :
    Injective (gridTime (n := n)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have pos : 0 < (n + 3 : ℝ) := by positivity
  have e : (i.val : ℝ) + s.val = (j.val : ℝ) + t.val := (div_left_inj' pos.ne').mp eq
  have same : i = j := by
    rcases lt_trichotomy i.val j.val with h|h|h
    · have gap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [s.property.2,t.property.1]
    · exact Fin.ext h
    have gap : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [t.property.2,s.property.1]
  subst j
  exact Prod.ext rfl (Subtype.ext (add_left_cancel e))

theorem gridTime_covers (n : ℕ) (x : ℝ) (h : x ∈ Ico (0 : ℝ) 1) :
    ∃ a : Fin (n+3) × EdgeTime, gridTime a = x := by
  let r := x * (n + 3 : ℝ)
  have pos : 0 < (n + 3 : ℝ) := by positivity
  have nonneg : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (mul_nonneg h.1 pos.le)
  have cast : (⌊r⌋.toNat : ℝ) = (⌊r⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg nonneg
  have lt : (⌊r⌋.toNat : ℝ) < (n + 3 : ℝ) := by
    rw [cast]
    exact (Int.floor_le r).trans_lt (mul_lt_of_lt_one_left pos h.2)
  let i : Fin (n+3) := ⟨⌊r⌋.toNat,by exact_mod_cast lt⟩
  refine ⟨(i,⟨Int.fract r,Int.fract_nonneg r,Int.fract_lt_one r⟩),?_⟩
  change ((⌊r⌋.toNat : ℝ) + Int.fract r) / (n + 3 : ℝ) = x
  rw [cast,add_comm,Int.fract_add_floor,div_eq_iff pos.ne']

private theorem grid_next (K : Knot) {n : ℕ} (i : Fin (n+3)) :
    K.curve (((i+1).val : ℝ) / (n+3 : ℝ)) =
    K.curve (((i.val : ℝ)+1) / (n+3 : ℝ)) := by
  by_cases h : i.val + 1 < n + 3
  · rw [Fin.val_add_one_of_lt' h,Nat.cast_add,Nat.cast_one]
  have last : i.val + 1 = n + 3 := by omega
  have wrap : (i + 1).val = 0 := by
    rw [Fin.val_add,Fin.val_one,last,Nat.mod_self]
  have one : (i.val : ℝ) + 1 = (n + 3 : ℝ) := by exact_mod_cast last
  rw [wrap,Nat.cast_zero,zero_div,one,div_self (by positivity)]
  simpa only [zero_add] using (K.periodic 0).symm

theorem grid_polygon {K : Knot} {n : ℕ} (P : ℝ → Space)
    (rule : ∀ (i : ℤ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      P (((i : ℝ) + s) / (n+3 : ℝ)) =
      edge (K.curve (i / (n+3 : ℝ))) (K.curve (((i : ℝ)+1) / (n+3 : ℝ))) s)
    (H : Space ≃ₜ Space) (ag : ∀ x, H (K.curve x) = P x) :
    ∃ v : Fin (n+3) → Space, Function.Injective (polygonMap v) ∧
      H '' Set.range K.curve = Set.range (polygonMap v) := by
  let v : Fin (n+3) → Space := fun i => K.curve (i.val / (n+3 : ℝ))
  have eq (a : Fin (n+3) × EdgeTime) : H (K.curve (gridTime a)) = polygonMap v a := by
    rw [ag,polygonMap]
    unfold v gridTime
    rw [grid_next K]
    simpa only [Int.cast_natCast] using rule a.1.val a.2.val ⟨a.2.property.1,a.2.property.2.le⟩
  refine ⟨v,?_,Subset.antisymm ?_ ?_⟩
  · intro a b h
    rw [← eq,← eq] at h
    exact gridTime_inj n (K.embedded (gridTime_mem a) (gridTime_mem b) (H.injective h))
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨a,ha⟩ := gridTime_covers n (Int.fract x) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    exact ⟨a,by rw [← eq,ha,Ray.knot_fract]⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,mem_range_self (gridTime a),eq a⟩

end
end Tame
