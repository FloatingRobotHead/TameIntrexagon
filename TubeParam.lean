module

public import TubePiece

@[expose] public section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

variable {n : ℕ} [NeZero n]

def station (i : Fin n) (s : ℝ) := modOne (((i.val : ℝ) + s) / (n:ℝ))

theorem segment_open (t : ℝ) (ht : t ∈ Ico 0 1) : ∃ (i : Fin n) (s : ℝ),
    s ∈ Ico 0 1 ∧ ((i.val : ℝ) + s) / (n:ℝ) = t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : 0 ≤ t * (n:ℝ) := mul_nonneg ht.1 hn.le
  let i : Fin n := ⟨⌊t * (n:ℝ)⌋₊,(Nat.floor_lt hn').mpr (by nlinarith [ht.2])⟩
  refine ⟨i,t * n - i.val,⟨sub_nonneg.mpr (Nat.floor_le hn'),?_⟩,?_⟩
  · exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  · rw [div_eq_iff hn.ne']
    ring

theorem segment (t : ℝ) (ht : t ∈ Icc 0 1) : ∃ (i : Fin n) (s : ℝ),
    s ∈ Icc 0 1 ∧ ((i.val : ℝ) + s) / (n:ℝ) = t := by
  rcases ht.2.eq_or_lt with rfl|lt
  · have he : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.one_le)
    refine ⟨⟨n-1,by omega⟩,1,by simp,?_⟩
    rw [div_eq_iff (by exact_mod_cast (NeZero.ne n) : (n:ℝ) ≠ 0),one_mul]
    exact_mod_cast he
  obtain ⟨i,s,hs,e⟩ := segment_open (n:=n) t ⟨ht.1,lt⟩
  exact ⟨i,s,⟨hs.1,hs.2.le⟩,e⟩

theorem station_surj (t : T) : ∃ (i : Fin n) (s : EdgeTime), station i s = t := by
  let u := AddCircle.equivIco (1:ℝ) 0 t
  obtain ⟨i,s,hs,e⟩ := segment_open (n:=n) u (by simpa using u.property)
  refine ⟨i,⟨s,hs⟩,?_⟩
  change modOne (((i.val:ℝ) + s) / (n:ℝ)) = _
  rw [e]
  exact (AddCircle.equivIco (1:ℝ) 0).symm_apply_apply t

theorem station_end (i : Fin n) : station i 1 = station (i+1) 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    unfold station
    rw [Fin.val_add_one]
    split_ifs with h
    · subst i
      rw [Fin.val_last,Nat.cast_add,Nat.cast_one,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
      simp [modOne]
    · simp

theorem station_unique {i j : Fin n} {s t : EdgeTime} (h : station i s = station j t) :
    i = j ∧ s = t := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have bound (k : Fin n) (u : EdgeTime) :
      ((k.val:ℝ) + u) / (n:ℝ) ∈ Ico 0 (0 + 1) := by
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.property.1) hn.le,?_⟩
    rw [div_lt_iff₀ hn]
    have r : (k.val:ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith [u.property.2]
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (bound i s) (bound j t)).mp h
  replace e := (div_left_inj' hn.ne').mp e
  have eq : i = j := by
    rcases lt_trichotomy i.val j.val with ij|ij|ij
    · have l : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast ij
      linarith [s.property.2,t.property.1]
    · exact Fin.ext ij
    · have l : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast ij
      linarith [t.property.2,s.property.1]
  subst j
  exact ⟨rfl,Subtype.ext (add_left_cancel e)⟩

end
end Tame.Tubular
