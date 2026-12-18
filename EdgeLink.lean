module

public import Link

/-!
# Normalized edge links give all transverse charts

The normalized link is the usual simplicial one, of total weight one.
A homeomorphism with a circle or a closed semicircle extends radially to
the cone. In the interval case, only the endpoints belong to the old
boundary. The cone point lies on it too.
-/

@[expose] public section
namespace WeakSakuma.Frontier
open Set Topology Filter
noncomputable section

section Radial

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {T : Set F}

/-- A radial coordinate on a cone, allowed to dominate the ambient norm. -/
structure Radius (S : Set E) where
  r : E → ℝ
  cont : Continuous r
  zero : (0 : E) ∈ S
  stable : ∀ x ∈ S, ∀ c : ℝ, 0 < c → c • x ∈ S
  homogeneous : ∀ x ∈ S, ∀ c : ℝ, 0 ≤ c → r (c • x) = c * r x
  bound : ∀ x ∈ S, ‖x‖ ≤ r x

namespace Radius

variable (R : Radius S) (Q : Radius T)

def unit : Set E := {x | x ∈ S ∧ R.r x = 1}

theorem at_zero : R.r 0 = 0 := by
  simpa using R.homogeneous 0 R.zero 0 le_rfl

theorem pos (x : ↥S) (hx : x.val ≠ 0) : 0 < R.r x.val :=
  (norm_pos_iff.mpr hx).trans_le (R.bound _ x.property)

def normalize (x : ↥S) (hx : x.val ≠ 0) : ↥R.unit :=
  ⟨(R.r x.val)⁻¹ • x.val,
    R.stable _ x.property _ (inv_pos.mpr (R.pos x hx)),by
    rw [R.homogeneous _ x.property _ (inv_pos.mpr (R.pos x hx)).le,inv_mul_cancel₀ (R.pos x hx).ne']⟩

open Classical in
def lift (e : ↥R.unit → ↥Q.unit) (x : ↥S) : ↥T :=
  if hx : x.val = 0 then ⟨0,Q.zero⟩ else
    ⟨R.r x.val • (e (R.normalize x hx)).val,Q.stable _ (e _).property.1 _ (R.pos x hx)⟩

theorem lift_zero (e : ↥R.unit → ↥Q.unit) (x : ↥S) (hx : x.val = 0) :
    (R.lift Q e x).val = 0 := by
  simp only [lift,dif_pos hx]

theorem lift_ne (e : ↥R.unit → ↥Q.unit) (x : ↥S) (hx : x.val ≠ 0) :
    (R.lift Q e x).val = R.r x.val • (e (R.normalize x hx)).val := by
  simp only [lift,dif_neg hx]

theorem lift_radius (e : ↥R.unit → ↥Q.unit) (x : ↥S) :
    Q.r (R.lift Q e x).val = R.r x.val := by
  by_cases hx : x.val = 0
  · rw [lift_zero _ _ _ _ hx,hx,R.at_zero,Q.at_zero]
  rw [lift_ne _ _ _ _ hx,Q.homogeneous _ (e _).property.1 _ (R.pos x hx).le,
    (e _).property.2,mul_one]

theorem lift_inv (e : ↥R.unit ≃ₜ ↥Q.unit) (x : ↥S) : Q.lift R e.symm (R.lift Q e x) = x := by
  apply Subtype.ext
  by_cases hx : x.val = 0
  · rw [lift_zero _ _ _ _ (lift_zero _ _ _ _ hx),hx]
  have ne : (R.lift Q e x).val ≠ 0 := by
    intro z
    have h := R.lift_radius Q e x
    rw [z,Q.at_zero] at h
    exact (R.pos x hx).ne h
  have normed : Q.normalize (R.lift Q e x) ne = e (R.normalize x hx) := by
    apply Subtype.ext
    change (Q.r (R.lift Q e x).val)⁻¹ • (R.lift Q e x).val = _
    rw [R.lift_radius, R.lift_ne Q e x hx, inv_smul_smul₀ (R.pos x hx).ne']
  rw [Q.lift_ne R e.symm _ ne,normed,e.symm_apply_apply,R.lift_radius]
  exact smul_inv_smul₀ (R.pos x hx).ne' x.val

theorem lift_continuous (e : ↥R.unit ≃ₜ ↥Q.unit) : Continuous (R.lift Q e) := by
  have cr : Continuous fun x : ↥S => R.r x.val := R.cont.comp continuous_subtype_val
  have open' : IsOpen {x : ↥S | x.val ≠ 0} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  by_cases hx : x.val = 0
  · unfold ContinuousAt
    change Tendsto (fun y => (R.lift Q e y).val) (𝓝 x) (𝓝 (R.lift Q e x).val)
    rw [R.lift_zero Q e x hx]
    refine squeeze_zero_norm (a := fun y : ↥S => R.r y.val) (fun y =>
      (Q.bound _ (R.lift Q e y).property).trans_eq (R.lift_radius Q e y)) ?_
    have h := cr.tendsto x
    rw [hx,R.at_zero] at h
    exact h
  apply open'.continuousOn_iff.mp _ hx
  apply continuousOn_iff_continuous_domRestrict.mpr
  have cv : Continuous fun y : ↥{p : ↥S | p.val ≠ 0} => y.val.val :=
    continuous_subtype_val.comp continuous_subtype_val
  have c := R.cont.comp cv
  have cn : Continuous fun y : ↥{p : ↥S | p.val ≠ 0} => R.normalize y.val y.property :=
    ((c.inv₀ (fun y => (R.pos y.val y.property).ne')).smul cv).subtype_mk _
  exact (c.smul (continuous_subtype_val.comp (e.continuous.comp cn))).congr fun y =>
    (R.lift_ne Q e y.val y.property).symm

def extend (e : ↥R.unit ≃ₜ ↥Q.unit) : ↥S ≃ₜ ↥T where
  toFun := R.lift Q e
  invFun := Q.lift R e.symm
  left_inv := R.lift_inv Q e
  right_inv := Q.lift_inv R e.symm
  continuous_toFun := R.lift_continuous Q e
  continuous_invFun := Q.lift_continuous R e.symm

end Radius
end Radial


/-- The square and its upper half serve as polygonal circle and interval. -/
def fullPlane : Radius (univ : Set (ℝ × ℝ)) where
  r := (‖·‖)
  cont := continuous_norm
  zero := mem_univ _
  stable := fun _ _ _ _ => mem_univ _
  homogeneous := fun x _ c hc => by rw [norm_smul,Real.norm_of_nonneg hc]
  bound := fun _ _ => le_rfl

def upperPlane : Radius ({p : ℝ × ℝ | 0 ≤ p.2} : Set (ℝ × ℝ)) where
  r := (‖·‖)
  cont := continuous_norm
  zero := by simp
  stable := fun _ hp _ hc => mul_nonneg hc.le hp
  homogeneous := fun x _ c hc => by rw [norm_smul,Real.norm_of_nonneg hc]
  bound := fun _ _ => le_rfl

variable {V : Type} [Fintype V] {K : Tower.Complex V} {D : Set ↥K.points} {i w : V}

def normalized (K : Tower.Complex V) (i w : V) : Set (V → ℝ) :=
  {p | p ∈ cone K i w ∧ ∑ v, p v = 1}

/-- The usual boundary subcomplex condition and normalized edge links.
In the boundary case, the two endpoints are exactly the boundary link. -/
structure EdgeLinks (K : Tower.Complex V) (D : Set ↥K.points) : Prop where
  closedFace : ∀ x y : ↥K.points, x ∈ D → (∀ v, x.val v = 0 → y.val v = 0) → y ∈ D
  link : ∀ i w : V, i ≠ w → (cone K i w).Nonempty →
    ((∀ x ∈ D, x.val i = 0 ∨ x.val w = 0) ∧
      Nonempty (↥(normalized K i w) ≃ₜ ↥fullPlane.unit)) ∨
    (∃ e : ↥(normalized K i w) ≃ₜ ↥upperPlane.unit, ∀ x : ↥(normalized K i w),
      (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔ (e x).val.2 = 0)

theorem cone_zero (ne : i ≠ w) (h : (cone K i w).Nonempty) : (0 : V → ℝ) ∈ cone K i w := by
  classical
  obtain ⟨p,hp⟩ := h
  obtain ⟨y,hy⟩ := hp.2.2.2
  let z : V → ℝ := fun v => (if v = i then 1 / 2 else 0) + (if v = w then 1 / 2 else 0)
  have hz : z ∈ K.points := by
    apply K.face _ y.property
    · intro v
      unfold z
      split <;> split <;> norm_num
    · simp [z,Finset.sum_add_distrib]
      norm_num
    · intro v hv
      obtain ⟨e,f,_⟩ := (hy v).mp hv
      simp [z,e,f]
  refine ⟨rfl,rfl,fun _ => le_rfl,⟨z,hz⟩,?_⟩
  intro v
  by_cases e : v = i
  · subst v; norm_num [z,ne]
  by_cases f : v = w
  · subst v; norm_num [z,ne.symm]
  simp [z,e,f]

theorem cone_smul (p : V → ℝ) (hp : p ∈ cone K i w) (c : ℝ) (hc : 0 < c) :
    c • p ∈ cone K i w := by
  refine ⟨by simp [hp.1],by simp [hp.2.1],fun v => mul_nonneg hc.le (hp.2.2.1 v),?_⟩
  obtain ⟨y,hy⟩ := hp.2.2.2
  refine ⟨y,fun v => ?_⟩
  simp [hy v,hc.ne']

def coneRadius (ne : i ≠ w) (h : (cone K i w).Nonempty) : Radius (cone K i w) where
  r p := ∑ v, p v
  cont := by fun_prop
  zero := cone_zero ne h
  stable := cone_smul
  homogeneous := fun p _ c _ => by simp [Finset.mul_sum]
  bound p hp := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun v _ => hp.2.2.1 v))).mpr ?_
    intro v
    rw [Real.norm_of_nonneg (hp.2.2.1 v)]
    exact Finset.single_le_sum (fun u _ => hp.2.2.1 u) (Finset.mem_univ v)

theorem same_boundary {p q : ↥(cone K i w)} (he : ∀ v, p.val v = 0 ↔ q.val v = 0) :
    p ∈ coneBoundary D i w ↔ q ∈ coneBoundary D i w := by
  unfold coneBoundary showsFace
  simp only [mem_setOf_eq,he]

theorem apex_boundary (H : EdgeLinks K D) {p q : ↥(cone K i w)} (h : p ∈ coneBoundary D i w)
    (hq : q.val = 0) : q ∈ coneBoundary D i w := by
  obtain ⟨x,hx,h₁⟩ := h
  obtain ⟨y,h₂⟩ := q.property.2.2.2
  refine ⟨y,H.closedFace x y hx ?_,h₂⟩
  intro v hv
  obtain ⟨e,f,_⟩ := (h₁ v).mp hv
  exact (h₂ v).mpr ⟨e,f,by simp [hq]⟩


theorem half_boundary (H : EdgeLinks K D) (ne : i ≠ w) (h : (cone K i w).Nonempty)
    (e : ↥(normalized K i w) ≃ₜ ↥upperPlane.unit)
    (he : ∀ x : ↥(normalized K i w),
      (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w ↔ (e x).val.2 = 0)
    (p : ↥(cone K i w)) :
    p ∈ coneBoundary D i w ↔ ((coneRadius ne h).extend upperPlane e p).val.2 = 0 := by
  let R := coneRadius ne h
  change p ∈ coneBoundary D i w ↔ (R.lift upperPlane e p).val.2 = 0
  by_cases hp : p.val = 0
  · let t : ↥upperPlane.unit := ⟨(1,0),by simp [Radius.unit,upperPlane,Prod.norm_def]⟩
    have ht : (e (e.symm t)).val.2 = 0 := by rw [e.apply_symm_apply]
    rw [R.lift_zero upperPlane e p hp]
    exact iff_of_true (apex_boundary H ((he _).mpr ht) hp) rfl
  let x : ↥(normalized K i w) := R.normalize p hp
  have hb : p ∈ coneBoundary D i w ↔ (⟨x.val,x.property.1⟩ : ↥(cone K i w)) ∈ coneBoundary D i w := by
    apply same_boundary
    intro v
    change p.val v = 0 ↔ ((R.r p.val)⁻¹ • p.val) v = 0
    simp [(R.pos p hp).ne']
  rw [hb,he,R.lift_ne upperPlane e p hp]
  change (e x).val.2 = 0 ↔ R.r p.val * (e x).val.2 = 0
  simp [(R.pos p hp).ne']

theorem EdgeLinks.charts (H : EdgeLinks K D) : EdgeCharts K D where
  support x y hs := ⟨fun hx => H.closedFace x y hx fun v => (hs v).mp,
    fun hy => H.closedFace y x hy fun v => (hs v).mpr⟩
  edge i w ne p := by
    have h : (cone K i w).Nonempty := ⟨p.val,p.property⟩
    rcases H.link i w ne h with ⟨hi,⟨e⟩⟩|⟨e,he⟩
    · let f := ((coneRadius ne h).extend fullPlane e).trans (Homeomorph.Set.univ _)
      refine Or.inl ⟨f.toOpenPartialHomeomorph,mem_univ _,disjoint_left.mpr ?_⟩
      rintro q _ ⟨y,hy,hp⟩
      rcases hi y hy with h₁ | h₂
      · exact ((hp i).mp h₁).1 rfl
      · exact ((hp w).mp h₂).2.1 rfl
    · exact Or.inr ⟨((coneRadius ne h).extend upperPlane e).toOpenPartialHomeomorph,mem_univ _,
        fun q _ => half_boundary H ne h e he q⟩

theorem section_of_links (H : EdgeLinks K D)
    (A : Finset V) (hA : A.Nonempty) {a : ℝ} (ha : 0 < a)
    (x : ↥(face K A hA a)) (hx : ∀ i ∈ A, x.val.val i = a)
    (w : V) (hw : a < x.val.val w) : SectionChart (Subtype.val ⁻¹' D) x :=
  section_of_edges H.charts A hA ha x hx w hw

end
end WeakSakuma.Frontier
