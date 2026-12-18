module
public import Foundations

/-!
# Parametrizing a simple closed polygon

The circle is obtained from n unit intervals. Both the angular and
linear parameters identify the terminal endpoint of an interval with
the beginning of the next. On the half-open intervals both are injective.
-/
@[expose] public section
namespace WeakSakuma.SegmentCycle
open Set Function Topology
noncomputable section
variable {n : ℕ} [NeZero n]

def angle (p : Fin n × I) : T := modOne ((p.1.val+p.2.val)/n)

omit [NeZero n] in
theorem angle_cont : Continuous (angle (n := n)) := by
  have ci : Continuous (fun i : Fin n => (i.val:ℝ)) := continuous_of_discreteTopology
  exact modOne_cont.comp
    (((ci.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)).div_const _)

theorem angle_surj : Surjective (angle (n := n)) := by
  intro x
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico x
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let a := t*n
  have ha : 0 ≤ a := mul_nonneg ht.1 h.le
  have ha' : a < n := (mul_lt_mul_of_pos_right ht.2 h).trans_eq (one_mul _)
  let i : Fin n := ⟨⌊a⌋₊,(Nat.floor_lt ha).mpr ha'⟩
  refine ⟨(i,⟨a-i.val,sub_nonneg.mpr (Nat.floor_le ha),by
    have h' : a < i.val + (1:ℝ) := Nat.lt_floor_add_one a
    linarith⟩),congrArg modOne ?_⟩
  change (i.val+(a-i.val))/(n:ℝ) = _
  rw [add_sub_cancel,div_eq_iff h.ne']

theorem angle_succ (i : Fin n) : angle (i,1) = angle (i+1,0) := by
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  change modOne ((i.val+1:ℝ)/n) = modOne (((i+1).val + 0 : ℝ)/n)
  rw [add_zero]
  by_cases c : i.val + 1 < n
  · rw [Fin.val_add_one_of_lt' c, Nat.cast_add,Nat.cast_one]
  have e : i.val + 1 = n := by omega
  have s : (i+1).val = 0 := by
    change (i.val + 1 % n) % n = 0
    rw [Nat.add_mod_mod,e,Nat.mod_self]
  rw [s,Nat.cast_zero,zero_div,modOne_zero,show (i.val:ℝ)+1 = n by exact_mod_cast e,
    div_self h.ne']
  exact AddCircle.coe_period _

def short (p : Fin n × I) : Prop := p.2.val < 1

theorem angle_inj {p q : Fin n × I} (hp : short p) (hq : short q)
    (eq : angle p = angle q) : p = q := by
  have h : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have bound (z : Fin n × I) (hz : short z) : (z.1.val+z.2.val)/n ∈ Ico (0:ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (by positivity) z.2.property.1) h.le,(div_lt_one h).mpr ?_⟩
    have i : (z.1.val:ℝ)+1 ≤ n := by exact_mod_cast z.1.isLt
    exact lt_of_lt_of_le (add_lt_add_right hz _) i
  have e := congrArg (AddCircle.liftIco 1 0 (id : ℝ → ℝ)) eq
  unfold angle modOne at e
  rw [AddCircle.liftIco_zero_coe_apply (bound p hp),
    AddCircle.liftIco_zero_coe_apply (bound q hq), id_eq,id_eq, div_left_inj' h.ne'] at e
  unfold short at hp hq
  have same : p.1 = q.1 := by
    rcases lt_trichotomy p.1.val q.1.val with lt|lt|lt
    · have u : (p.1.val:ℝ)+1 ≤ q.1.val := by exact_mod_cast lt
      linarith [q.2.property.1]
    · exact Fin.ext lt
    · have u : (q.1.val:ℝ)+1 ≤ p.1.val := by exact_mod_cast lt
      linarith [p.2.property.1]
  rw [same] at e
  exact Prod.ext same (Subtype.ext (add_left_cancel e))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Fin n → E)

def point (p : Fin n × I) : E := s p.1 + p.2.val • (s (p.1+1)-s p.1)

theorem point_cont : Continuous (point s) := by
  have a : Continuous s := continuous_of_discreteTopology
  have b : Continuous (fun i : Fin n => s (i+1)-s i) := continuous_of_discreteTopology
  exact (a.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul (b.comp continuous_fst))

theorem point_range :
    range (point s) = ⋃ i, segment ℝ (s i) (s (i+1)) := by
  ext x
  rw [mem_iUnion]
  simp only [segment_eq_image']
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.1,p.2.val,p.2.property,rfl⟩
  rintro ⟨i,t,ht,rfl⟩
  exact ⟨(i,⟨t,ht⟩),rfl⟩

theorem normalize (p : Fin n × I) :
    ∃ q, short q ∧ angle p = angle q ∧ point s p = point s q := by
  rcases p.2.property.2.eq_or_lt with e | lt
  · exact ⟨(p.1+1,0),zero_lt_one,
      (congrArg angle (show p = (p.1,1) from Prod.ext rfl (Subtype.ext e))).trans (angle_succ p.1),
      by simp [point,e]⟩
  exact ⟨p,lt,rfl,rfl⟩

theorem point_inj (ne : ∀ i, s i ≠ s (i+1)) (hs : Injective s)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (s i) (s (i+1)),
      x ∈ segment ℝ (s j) (s (j+1)) → x = s i ∨ x = s (i+1))
    {p q : Fin n × I} (hp : short p) (hq : short q)
    (eq : point s p = point s q) : p = q := by
  have inj (i : Fin n) : Injective (fun t : I => point s (i,t)) := by
    intro t u e
    exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.mpr (ne i).symm)
      (add_left_cancel e))
  have endpoint {r z : Fin n × I} (hr : short r) (e : point s r = point s z)
      (d : r.1 ≠ z.1) : point s r = s r.1 := by
    have mem (w : Fin n × I) : point s w ∈ segment ℝ (s w.1) (s (w.1+1)) := by
      rw [segment_eq_image']
      exact ⟨w.2.val,w.2.property,rfl⟩
    refine (meet _ _ d _ (mem r) (e.symm ▸ mem z)).resolve_right ?_
    intro last
    have bad : r.2 = 1 := inj r.1 (last.trans (by simp [point]))
    exact hr.ne (congrArg Subtype.val bad)
  have same : p.1 = q.1 := by
    by_contra d
    exact d (hs ((endpoint hp eq d).symm.trans (eq.trans (endpoint hq eq.symm (Ne.symm d)))))
  obtain ⟨i,t⟩ := p
  obtain ⟨j,u⟩ := q
  change i = j at same
  subst j
  exact Prod.ext rfl (inj i eq)

theorem circle (ne : ∀ i, s i ≠ s (i+1)) (hs : Injective s)
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (s i) (s (i+1)),
      x ∈ segment ℝ (s j) (s (j+1)) → x = s i ∨ x = s (i+1)) :
    ∃ γ : T → E, IsEmbedding γ ∧ range γ = ⋃ i, segment ℝ (s i) (s (i+1)) := by
  have same (p q : Fin n × I) : angle p = angle q ↔ point s p = point s q := by
    obtain ⟨p',h,ep,fp⟩ := normalize s p
    obtain ⟨q',k,eq,fq⟩ := normalize s q
    rw [ep,eq,fp,fq]
    exact ⟨fun e => congrArg _ (angle_inj h k e),fun e => congrArg _ (point_inj s ne hs meet h k e)⟩
  obtain ⟨r,hr⟩ := (angle_surj (n := n)).hasRightInverse
  have eq : (point s ∘ r) ∘ angle = point s := funext fun p => (same _ _).mp (hr _)
  have quot := IsQuotientMap.of_surjective_continuous (angle_surj (n := n)) angle_cont
  have cg : Continuous (point s ∘ r) := quot.continuous_iff.mpr (by rw [eq]; exact point_cont s)
  have ig : Injective (point s ∘ r) := fun {x y} e =>
    (hr x).symm.trans (((same (r x) (r y)).mpr e).trans (hr y))
  refine ⟨_,(cg.isClosedEmbedding ig).isEmbedding,?_⟩
  rw [← (angle_surj (n := n)).range_comp (point s ∘ r),eq,point_range]

end
end WeakSakuma.SegmentCycle
end
