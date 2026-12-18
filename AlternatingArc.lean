module

public import FullProjection

@[expose] public section

/-!
# The same nearer hit throughout a rectangle

The two hit times below are coordinates of the actual completing
sextuple. The color of the nearer hit can be chosen before one specifies
how close the completion has to be to the reference tuple.
-/
namespace Tame.Ray.Box
open Set Topology Filter
open scoped RealInnerProductSpace
noncomputable section

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {z : FullBase τ} {S : Set (FullBase τ)}

def hitTime (z : FullBase τ) (blue : Bool) : ℝ :=
  z.1.1.1.val + (if blue then z.2.2.val else z.2.1.val)

theorem hitTime_continuous (i : Bool) :
    Continuous (fun z : FullBase τ => hitTime z i) := by
  cases i
  · exact continuous_fst.fst.fst.subtype_val.add continuous_snd.fst.subtype_val
  · exact continuous_fst.fst.fst.subtype_val.add continuous_snd.snd.subtype_val

def AlternatesAt (K : Knot) (A C B D : ℝ) : Prop :=
  (∃ u v : ℝ, 0 < u ∧ u < v ∧
    K.curve B = K.curve C + u • (K.curve C - K.curve A) ∧
    K.curve D = K.curve C + v • (K.curve C - K.curve A)) ∧
    ((A < B ∧ B < C ∧ C < D ∧ D < A+1) ∨
     (A < D ∧ D < C ∧ C < B ∧ B < A+1))

private def hitDistance (K : Knot) (w : ℝ) (i : Bool) (z : FullBase τ) :=
  dist (K.curve (hitTime z i)) (K.curve (clock w z.1 2))

private theorem hd_continuous (K : Knot) (w : ℝ) (i : Bool) :
    Continuous (hitDistance K (τ := τ) w i) :=
  (K.continuous.comp (hitTime_continuous i)).dist
    (K.continuous.comp ((clock_continuous w 2).comp continuous_fst))

theorem ForwardTuple.hit_station (h : ForwardTuple K hw hs z) (i : Bool) :
    let C := K.curve (clock w z.1 2)
    let A := K.curve (clock w z.1 0)
    ∃ r : ℝ, 0 < r ∧ K.curve (hitTime z i) = C + r • (C - A) := by
  let t := Split.orderedTimes hw hs z.1 z.2.1 z.2.2
  let C := K.curve (t 3)
  let A := K.curve (t 0)
  let X := K.curve (hitTime z i)
  obtain ⟨ord,width,_,onL,forward⟩ := h
  have ne : A ≠ C := knot_distinct K (ord (show (0:Fin 6) < 3 by decide))
    ((ord (show (3:Fin 6) < 5 by decide)).trans width)
  have e : axisLine C (C-A) = through K (wz K hw hs z.1) := by
    let l := wz K hw hs z.1
    rw [← neg_sub A,axisLine,← neg_one_smul ℝ,
      Submodule.span_singleton_smul_eq (show IsUnit (-1:ℝ) by simp)]
    exact chord_line (A := K.curve l.1) (V := l.2) (onL 3) (onL 0) ne.symm
  have mem : X ∈ axisLine C (C-A) := by
    rw [e]
    cases i
    · exact onL 2
    · exact onL 5
  have pos : 0 < ⟪X-C,C-A⟫ := by cases i; exact forward.1; exact forward.2
  obtain ⟨r,er⟩ := Submodule.mem_span_singleton.mp mem
  rw [← er,real_inner_smul_left,real_inner_self_eq_norm_sq] at pos
  refine ⟨r,pos_of_mul_pos_left pos (sq_nonneg _),?_⟩
  change X = C + r • (C-A)
  rw [er,add_sub_cancel]

private theorem ordered_dists (h : ForwardTuple K hw hs z) (i j : Bool) :
    hitDistance K w i z ≤ hitDistance K w j z →
      hitDistance K w j z ≤ hitDistance K w i z →
      K.curve (hitTime z i) = K.curve (hitTime z j) := by
  obtain ⟨u,hu,eu⟩ := h.hit_station i
  obtain ⟨v,hv,ev⟩ := h.hit_station j
  intro a b
  have eq := le_antisymm a b
  unfold hitDistance at eq
  rw [eu,ev,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,add_sub_cancel_left,
    norm_smul_of_nonneg hu.le,norm_smul_of_nonneg hv.le] at eq
  rw [eu,ev]
  by_cases zero : K.curve (clock w z.1 2) - K.curve (clock w z.1 0) = 0
  · rw [zero,smul_zero,smul_zero]
  rw [mul_right_cancel₀ (norm_ne_zero_iff.mpr zero) eq]

private theorem nearer (h : ForwardTuple K hw hs z) :
    ∃ i : Bool, hitDistance K w i z < hitDistance K w (!i) z := by
  rcases lt_trichotomy (hitDistance K w false z) (hitDistance K w true z) with l|e|r
  · exact ⟨false,l⟩
  · have ne := knot_distinct K (h.1 (show (2:Fin 6) < 5 by decide))
      (h.2.1.trans (add_lt_add_left (h.1 (show (0:Fin 6) < 2 by decide)) _))
    exact (ne (ordered_dists h false true e.le e.ge)).elim
  exact ⟨true,r⟩

private theorem same_hits (h : ForwardTuple K hw hs z) (i : Bool)
    (lt : hitDistance K w i z < hitDistance K w (!i) z) :
    AlternatesAt K (clock w z.1 0) (clock w z.1 2) (hitTime z i) (hitTime z (!i)) := by
  obtain ⟨u,hu,eu⟩ := h.hit_station i
  obtain ⟨v,hv,ev⟩ := h.hit_station (!i)
  unfold hitDistance at lt
  rw [eu,ev,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,add_sub_cancel_left,
    norm_smul_of_nonneg hu.le,norm_smul_of_nonneg hv.le] at lt
  have uv : u < v := lt_of_mul_lt_mul_right lt (norm_nonneg _)
  refine ⟨⟨u,v,hu,uv,eu,ev⟩,?_⟩
  have cyclic := And.intro (h.1 (show (0:Fin 6) < 2 by decide))
    (And.intro (h.1 (show (2:Fin 6) < 3 by decide))
      (And.intro (h.1 (show (3:Fin 6) < 5 by decide)) h.2.1))
  cases i
  · exact Or.inl cyclic
  · exact Or.inr cyclic

theorem RegularTuple.fixed_hit_rectangle (r : RegularTuple w S z) (R : FullFamily K hw hs S)
    (hz : z ∈ S) :
    ∃ i : Bool, AlternatesAt K (clock w z.1 0) (clock w z.1 2) (hitTime z i) (hitTime z (!i)) ∧
      ∀ N ∈ 𝓝 z, ∃ U ∈ 𝓝 (clock w z.1 0), ∃ V ∈ 𝓝 (clock w z.1 2),
      ∀ A ∈ U, ∀ C ∈ V, ∃ y ∈ N ∩ S, clock w y.1 0 = A ∧ clock w y.1 2 = C ∧
        AlternatesAt K A C (hitTime y i) (hitTime y (!i)) := by
  obtain ⟨i,lt⟩ := nearer (R.complete z hz)
  refine ⟨i,same_hits (R.complete z hz) i lt,?_⟩
  intro N hn
  have safe := (isOpen_lt (hd_continuous K w i) (hd_continuous K w (!i))).mem_nhds lt
  obtain ⟨U,hU,V,hV,all⟩ := r.alternating_rectangle R (inter_mem hn safe)
  refine ⟨U,hU,V,hV,?_⟩
  intro A ha C hc
  obtain ⟨y,⟨⟨hy,lt'⟩,hs'⟩,a,c,h,_⟩ := all A ha C hc
  refine ⟨y,⟨hy,hs'⟩,a,c,?_⟩
  rw [← a,← c]
  exact same_hits h i lt'

end
end Tame.Ray.Box
