module

public import HitTargets

@[expose] public section

/-!
# Signs in a bracket of three hits

The two ordered records need only share the spatial hit of the other
color. A positive departure at the first mixed hit excludes a positive
departure at the shared hit. A negative departure at the shared hit
forces the last mixed hit to be inactive.
-/
namespace Tame.Ray.Box
open Set Topology Filter Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {m n k : ℕ} {rev : Bool}

namespace Mixed
variable {P : Set Space} {E : PlaneEquation P} {s : ℝ}

/-- The curve comes arbitrarily close to this contact on the indicated
side of the plane. The parameter may approach from either direction. -/
def Access (K : Knot) {P : Set Space} (E : PlaneEquation P) (s : ℝ) (v : Space) : Prop :=
  ∃ t : ℝ, K.curve t = v ∧ ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d)

theorem access_curve {t : ℝ} :
    Access K E s (K.curve t) ↔ ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d) := by
  refine ⟨?_,fun h => ⟨t,rfl,h⟩⟩
  rintro ⟨u,he,freq⟩ bad
  have eq : Int.fract u = Int.fract t :=
    K.embedded ⟨Int.fract_nonneg u,Int.fract_lt_one u⟩
      ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
      ((Ray.knot_fract K u).trans (he.trans (Ray.knot_fract K t).symm))
  let z : ℤ := ⌊u⌋ - ⌊t⌋
  have e : u - (z : ℝ) = t := by
    dsimp [z]
    rw [Int.cast_sub]
    change u - (⌊u⌋ : ℝ) = t - (⌊t⌋ : ℝ) at eq
    linarith only [eq]
  have step := (show Continuous (fun x : ℝ => x - (z : ℝ)) by fun_prop).tendsto u
  change Tendsto _ (𝓝 u) (𝓝 (u - (z : ℝ))) at step
  rw [e] at step
  obtain ⟨x,hx,contra⟩ := (freq.and_eventually (step.eventually bad)).exists
  change ¬ 0 < s * (E.H (K.curve (x - z)) - E.d) at contra
  rw [show K.curve (x - z) = K.curve x by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x := x) z] at contra
  exact contra hx

/-- Positive and negative approaches each persist under spatial limits,
even when the lifts used to witness them have no common bound. -/
theorem access_compact (K : Knot) (E : PlaneEquation P) (s : ℝ) :
    IsCompact {v | Access K E s v} := by
  let U := {x : ℝ | 0 < s * (E.H (K.curve x) - E.d)}
  have eq : {v | Access K E s v} = K.curve '' (Icc (0 : ℝ) 1 ∩ closure U) := by
    ext v
    constructor
    · rintro ⟨t,rfl,freq⟩
      refine ⟨Int.fract t,⟨⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩,?_⟩,Ray.knot_fract K t⟩
      apply mem_closure_iff_frequently.mpr
      apply (access_curve (K := K) (E := E) (s := s) (t := Int.fract t)).mp
      rw [Ray.knot_fract K t]
      exact ⟨t,rfl,freq⟩
    · rintro ⟨t,⟨_,h⟩,rfl⟩
      exact ⟨t,rfl,mem_closure_iff_frequently.mp h⟩
  rw [eq]
  exact (isCompact_Icc.inter_right isClosed_closure).image K.continuous

theorem active_iff_access {v : Space} (on : v ∈ P) (hit : v ∈ range K.curve) :
    v ∈ K.activeImage P ↔ Access K E 1 v ∨ Access K E (-1) v := by
  obtain ⟨t,rfl⟩ := hit
  have plane : P = {x | E.H x - E.d = 0} := by
    simpa only [sub_eq_zero] using E.plane
  rw [plane] at on
  have eq := K.curve_mem_activeImage_zero_iff (h := fun x => E.H x - E.d) (t := t) on
  rw [← plane] at eq
  simp only [access_curve,Displacement.upAt,Displacement.downAt,mem_closure_iff_frequently,
    Function.comp_apply,mem_setOf_eq,one_mul,neg_one_mul,neg_pos] at eq ⊢
  exact eq

theorem active_access (hp : IsClosed P) {v : Space} (h : v ∈ K.activeImage P) :
    Access K E 1 v ∨ Access K E (-1) v :=
  (active_iff_access (E := E) (K.activeImage_subset hp h) (image_subset_range _ _ h)).mp h

/-- An inactive hit can be moved off a line carrying no straight subarc
while keeping the perturbed point in the plane. -/
theorem inactive_movable {l : LineParam} {t : ℝ} (hp : IsClosed P)
    (on : K.curve t ∈ P) (inactive : K.curve t ∉ K.activeImage P)
    (good : through K l ∉ rationalLines K) :
    ∃ᶠ u in 𝓝 t, u ∈ interior (K.curve ⁻¹' P) ∧ K.curve u ∉ through K l := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp] at inactive
  have inside : t ∈ interior (K.curve ⁻¹' P) := by_contra (fun no => inactive ⟨on,no⟩)
  intro bad
  have stable : ∀ᶠ u in 𝓝 t, u ∈ interior (K.curve ⁻¹' P) :=
    isOpen_interior.mem_nhds inside
  have straight : ∀ᶠ u in 𝓝 t, K.curve u ∈ through K l := by
    filter_upwards [bad,stable] with u stop h
    exact by_contra (fun out => stop ⟨h,out⟩)
  obtain ⟨ε,he,small⟩ := Metric.mem_nhds_iff.mp straight
  apply good
  apply rational_of_arc K l (show t < t + ε/2 by linarith)
  intro u hu
  apply small
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith [hu.2]

end Mixed

open Mixed
variable {E : PlaneEquation A.P}

private theorem signed_direct {u v : ℝ} {z : (A.test m n k).S}
    (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)))
    (left : Access K E u (A.hitPoint false z))
    (right : Access K E v (A.hitPoint true z)) :
    A.Signed E (-u) (-v) 0 5 z := by
  unfold ScaleArray.hitPoint at left right
  rw [access_curve] at left right
  refine ⟨inside,by decide,?_,?_⟩
  · rw [show Model.orient 0 = -1 by simp [Model.orient],mul_neg_one,neg_neg]
    exact mem_closure_iff_frequently.mpr left
  · rw [show Model.orient 5 = -1 by simp [Model.orient],mul_neg_one,neg_neg]
    exact mem_closure_iff_frequently.mpr right

theorem Mixed.signed_hits (rev : Bool) {u v : ℝ} {z : (A.test m n k).S}
    (inside : (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)))
    (left : Access K E u (A.hitPoint rev z))
    (right : Access K E v (A.hitPoint (!rev) z)) :
    A.Signed E (if rev then -v else -u) (if rev then -u else -v) 0 5 z := by
  cases rev
  · exact signed_direct inside left right
  · exact signed_direct inside right left

namespace MixedEnds
variable (mix : MixedEnds A E rev) (no : ¬ HasTrefoilHexagon K) (ready : A.Ready m)
include mix no ready

theorem no_neg_partner (n : ℕ) :
    ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S), A.Signed E (-1) (-1) i j z →
      firstLabel rev i j = 0 → ¬ A.mark z rev < A.mark z (!rev) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply A.signed_tail m n E i j (-1) (-1)
    (fun _ z => firstLabel rev i j = 0 → ¬ A.mark z rev < A.mark z (!rev))
  intro c ei ej
  by_cases zero : firstLabel rev i j = 0
  case neg => exact Eventually.of_forall fun _ h => (zero h).elim
  obtain ⟨ht,o,pic⟩ := ready n c
  obtain ⟨v,st,pen⟩ := c.pentagon pic
  by_cases dir : v = rev
  case neg =>
    filter_upwards [c.station_gap_late st] with k gap _ earlier
    have lt := (lt_add_of_pos_right _ A.control.pos.2.1).trans_le gap
    cases v <;> cases rev <;> first | exact (dir rfl).elim | exact (lt_asymm earlier lt).elim
  subst v
  have s := c.sample rev ht o pen
  rw [ei,ej,zero] at s
  simp only [ite_self] at s
  have out := A.pin.left.outside A.pin.right mix.distinct s.first
  have away := A.pin.right.outside A.pin.left mix.distinct.symm s.last
  have side : ∃ᶠ x in 𝓝 (fiveTimes c.t rev 1), E.d < E.H (K.curve x) := by
    simpa [slot,Model.orient,sub_pos] using s.si
  exact (mixed_partner_exclude (p := fiveTimes c.t rev) s.lt (Or.inr side)
    (by simpa only [neg_one_mul] using s.sj) no s.order s.approx mix.initial (mix.final rev)
    s.turn s.first s.last out away).elim

theorem no_two_pos (n : ℕ) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S, A.Signed E (-1) (-1) 0 5 z →
      ¬ A.mark z rev < A.mark z (!rev) := by
  filter_upwards [mix.no_neg_partner no ready n] with k rule z signs
  exact rule 0 5 z signs (by cases rev <;> rfl)

/-- If the ordinary color comes first and admits a negative departure,
the mixed hit cannot have a departure on either side. -/
theorem ordinary_first (n : ℕ) :
    ∀ᶠ k in atTop, ∀ w : (A.test m n k).S,
      (A.test m n k).base w ∈ connectedComponent (A.b (cell m n k)) →
      A.mark w (!rev) < A.mark w rev → Access K E (-1) (A.hitPoint (!rev) w) →
      ¬ (Access K E 1 (A.hitPoint rev w) ∨ Access K E (-1) (A.hitPoint rev w)) := by
  filter_upwards [mix.axis_records no ready n,mix.opposite_records no ready n]
    with k ax op w hw last neg act
  rcases act with up|down
  · have pair := signed_hits rev hw up neg
    have recd := op 0 5 w (by cases rev <;> simpa using pair)
    exact lt_asymm last ((lt_add_of_pos_right _ A.control.pos.2.1).trans_le recd.2.1)
  · have pair := signed_hits rev hw down neg
    have bad := (ax (!rev) 0 5 w (by cases rev <;> simpa using pair) (by simpa using last)).1
    cases rev <;> simp at bad

/-- Restrictions at a positive mixed hit. With the mixed color first,
neither the other hit nor the other initial frame point admits a positive
departure. With the ordinary color first, its hit cannot admit a negative
departure. -/
theorem first_pos_restriction (n : ℕ) :
    ∀ᶠ k in atTop, ∀ z : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      Access K E 1 (A.hitPoint rev z) →
      (A.mark z rev < A.mark z (!rev) →
        ¬ Access K E 1 (A.hitPoint (!rev) z) ∧
        ¬ Access K E 1 (K.curve (A.clock6 z (if rev then 1 else 0)))) ∧
      (A.mark z (!rev) < A.mark z rev → ¬ Access K E (-1) (A.hitPoint (!rev) z)) := by
  filter_upwards [mix.no_neg_partner no ready n,mix.ordinary_first no ready n]
    with k rule other z hz pos
  refine ⟨fun first => ⟨?_,?_⟩,fun last neg => other z hz last neg (Or.inl pos)⟩
  · intro plus
    exact rule 0 5 z (by simpa using signed_hits rev hz pos plus) (by cases rev <;> rfl) first
  intro front
  unfold ScaleArray.hitPoint at pos
  rw [access_curve] at pos front
  cases rev
  · refine rule 0 4 z ?_ rfl first
    refine ⟨hz,by decide,?_,?_⟩
    · rw [show Model.orient 0 = -1 by simp [Model.orient],mul_neg_one,neg_neg]
      exact mem_closure_iff_frequently.mpr pos
    · rw [show Model.orient 4 = -1 by simp [Model.orient],mul_neg_one,neg_neg]
      exact mem_closure_iff_frequently.mpr front
  · refine rule 1 5 z ?_ rfl first
    refine ⟨hz,by decide,?_,?_⟩
    · rw [show Model.orient 1 = -1 by simp [Model.orient],mul_neg_one,neg_neg]
      exact mem_closure_iff_frequently.mpr front
    · rw [show Model.orient 5 = -1 by simp [Model.orient],mul_neg_one,neg_neg]
      exact mem_closure_iff_frequently.mpr pos

theorem bracket_records (n : ℕ) :
    ∀ᶠ k in atTop, ∀ z w : (A.test m n k).S,
      (A.test m n k).base z ∈ connectedComponent (A.b (cell m n k)) →
      (A.test m n k).base w ∈ connectedComponent (A.b (cell m n k)) →
      A.mark z rev < A.mark z (!rev) → A.mark w (!rev) < A.mark w rev →
      A.hitPoint (!rev) z = A.hitPoint (!rev) w →
      Access K E 1 (A.hitPoint rev z) →
      (Access K E (-1) (A.hitPoint (!rev) z) ∨ Access K E 1 (A.hitPoint rev w)) →
      (Access K E (-1) (A.hitPoint (!rev) z) ∧ ¬ Access K E 1 (A.hitPoint (!rev) z) ∧
        A.hitPoint rev w ∉ K.activeImage A.P) ∨
      (Access K E 1 (A.hitPoint rev w) ∧ A.hitPoint (!rev) z ∉ K.activeImage A.P) := by
  filter_upwards [mix.no_two_pos no ready n,mix.ordinary_first no ready n] with k early other
  intro z w hz hw first last shared pos either
  have notpos : ¬ Access K E 1 (A.hitPoint (!rev) z) := by
    intro plus
    exact early z (by simpa using signed_hits rev hz pos plus) first
  by_cases neg : Access K E (-1) (A.hitPoint (!rev) z)
  · refine Or.inl ⟨neg,notpos,?_⟩
    rw [shared] at neg
    intro act
    exact other w hw last neg (active_access (listed_closed A.pin.listed) act)
  · refine Or.inr ⟨either.resolve_left neg,?_⟩
    intro act
    exact neg ((active_access (E := E) (listed_closed A.pin.listed) act).resolve_left notpos)

end MixedEnds
end
end Tame.Ray.Box
