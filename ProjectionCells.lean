module

public import RegularGrid
public import Tame.Stability

@[expose] public section
/-!
# Uniform cells and periodic lifts

Every other lifted mesh interval, including an integer translate, is
entirely to one side of a given mesh interval. Both may share an endpoint.
-/
namespace Tame.MeshArc
open Set
noncomputable section
variable {n : ℕ}

def first (i : Fin (n+3)) := (i.val : ℝ) / (n+3:ℝ)
def last (i : Fin (n+3)) := ((i.val : ℝ)+1) / (n+3:ℝ)
def arc (K : Knot) (i : Fin (n+3)) := K.curve '' Ico (first i) (last i)
def chord (K : Knot) (i : Fin (n+3)) :=
  edge (K.curve (first i)) (K.curve (last i)) '' Ico (0:ℝ) 1

theorem width (i : Fin (n+3)) : last i - first i = 1 / (n+3:ℝ) := by
  unfold last first; ring

theorem lt (i : Fin (n+3)) : first i < last i := by
  rw [← sub_pos,width]
  positivity

theorem left (i : Fin (n+3)) : 0 ≤ first i := by unfold first; positivity

theorem right (i : Fin (n+3)) : last i ≤ 1 := by
  rw [last,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast i.isLt

theorem start_mem (i : Fin (n+3)) : first i ∈ Icc (0:ℝ) 1 :=
  ⟨left i,(lt i).le.trans (right i)⟩

theorem finish_mem (i : Fin (n+3)) : last i ∈ Icc (0:ℝ) 1 :=
  ⟨(left i).trans (lt i).le,right i⟩

theorem next (K : Knot) (i : Fin (n+3)) :
    K.curve (first (i+1)) = K.curve (last i) := by
  unfold first last
  by_cases h : i.val + 1 < n + 3
  · rw [Fin.val_add_one_of_lt' h,Nat.cast_add,Nat.cast_one]
  have e : i.val + 1 = n + 3 := by omega
  have wrap : (i + 1).val = 0 := by
    rw [Fin.val_add,Fin.val_one,e,Nat.mod_self]
  have one : (i.val : ℝ) + 1 = n + 3 := by exact_mod_cast e
  rw [wrap,Nat.cast_zero,zero_div,one,div_self (by positivity)]
  simpa only [zero_add] using (K.periodic 0).symm

theorem separate {i j : Fin (n+3)} (ne : j ≠ i) (k : ℤ) :
    last j + (k:ℝ) ≤ first i ∨ last i ≤ first j + (k:ℝ) := by
  rcases lt_trichotomy k 0 with h|rfl|h
  · have neg : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact Or.inl (by linarith [right j,left i])
  · rw [Int.cast_zero,add_zero,add_zero]
    have pos : 0 < (n+3:ℝ) := by positivity
    rcases lt_or_gt_of_ne ne with h|h
    · exact Or.inl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) pos.le)
    exact Or.inr (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) pos.le)
  have pos : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  exact Or.inr (by linarith [right i,left j])

theorem arc_union (K : Knot) (n : ℕ) :
    (⋃ i : Fin (n+3), arc K i) = range K.curve := by
  refine Subset.antisymm (iUnion_subset fun _ => image_subset_range _ _) ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨i,s⟩,e⟩ := gridTime_covers n (Int.fract x) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  refine mem_iUnion.mpr ⟨i,Int.fract x,?_,Ray.knot_fract K _⟩
  rw [← e]
  have pos : 0 < (n+3:ℝ) := by positivity
  exact ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right s.property.1) pos.le,
    div_lt_div_of_pos_right (add_lt_add_right s.property.2 _) pos⟩

theorem disjoint_arcs (K : Knot) {i j : Fin (n+3)} (ne : j ≠ i) :
    Disjoint (arc K i) (arc K j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have eq : y = x := K.embedded
    ⟨(left j).trans hy.1,hy.2.trans_le (right j)⟩
    ⟨(left i).trans hx.1,hx.2.trans_le (right i)⟩ e
  rcases separate ne 0 with h|h <;> simp only [Int.cast_zero,add_zero] at h <;>
    linarith [hx.1,hx.2,hy.1,hy.2]

theorem chord_polygon (K : Knot) (n : ℕ)
    (dis : ∀ i j : Fin (n+3), j ≠ i → Disjoint (chord K i) (chord K j)) :
    let v : Fin (n+3) → Space := fun i => K.curve (first i)
    Function.Injective (polygonMap v) ∧ range (polygonMap v) = ⋃ i : Fin (n+3), chord K i := by
  intro v
  have read (i : Fin (n+3)) (u : EdgeTime) :
      polygonMap v (i,u) = edge (K.curve (first i)) (K.curve (last i)) u.val := by
    simp only [polygonMap,v,next]
  have hit (i : Fin (n+3)) (u : EdgeTime) : polygonMap v (i,u) ∈ chord K i :=
    ⟨u.val,u.property,(read i u).symm⟩
  refine ⟨?_,Subset.antisymm ?_ ?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ h
    have eq : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (dis i j ne) (hit i s) (h.symm ▸ hit j t)
    subst j
    have apart := Ray.knot_distinct K (lt i) (by
      rw [← sub_lt_iff_lt_add',width,div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [read,read] at h
    have zero : (s.val-t.val) • (K.curve (first i)-K.curve (last i)) = 0 := by
      rw [show (s.val-t.val) • (K.curve (first i)-K.curve (last i)) =
        edge (K.curve (first i)) (K.curve (last i)) t.val -
        edge (K.curve (first i)) (K.curve (last i)) s.val by unfold edge; module,h,sub_self]
    have st := (smul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr apart)
    exact Prod.ext rfl (Subtype.ext (sub_eq_zero.mp st))
  · rintro _ ⟨⟨i,u⟩,rfl⟩
    exact mem_iUnion.mpr ⟨i,hit i u⟩
  intro x hx
  obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hx
  exact ⟨(i,⟨t,ht⟩),read i _⟩

end
end Tame.MeshArc
