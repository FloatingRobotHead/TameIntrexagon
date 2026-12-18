module
public import PLStrip
public import BicollarPL

/-!
# Attaching the piecewise affine strip to the exterior disk

This construction uses the given square models of both the tube and
the exterior disk. The interpolation stays in a finite affine family,
including the case of a nonzero twist.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial PLStrip
noncomputable section

structure SquareFilling (a : T → R3) (U : Set R3) where
  d : Plane → R3
  cont : ContinuousOn d slab
  inj : InjOn d slab
  form : Formulas slab d
  edge : ∀ s, d (rim s) = a s
  inside : ∀ x : Plane, ‖x‖ < 1 → d x ∈ U

theorem SquareFilling.embedding {a : T → R3} {U : Set R3} (D : SquareFilling a U) :
    IsClosedEmbedding (slab.domRestrict D.d) := by
  have eq : slab = Metric.closedBall (0 : Plane) 1 := by
    ext x; simp [slab,Metric.mem_closedBall]
  letI : CompactSpace ↥slab := isCompact_iff_compactSpace.mp (by rw [eq]; exact isCompact_closedBall _ _)
  exact (continuousOn_iff_continuous_domRestrict.mp D.cont).isClosedEmbedding
    (fun x y h => Subtype.ext (D.inj x.property y.property h))

namespace FiniteAffine
theorem join {S R : Set Plane} {f : Plane → ℝ} (h : FiniteAffine S f) (g : FiniteAffine R f) :
    FiniteAffine (S ∪ R) f := by
  obtain ⟨ι,fi,c,a,b,x⟩ := h
  obtain ⟨κ,fk,d,p,q,y⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim c d,Sum.elim a p,Sum.elim b q,?_⟩
  rintro z (m|m)
  · obtain ⟨i,e⟩ := x z m
    exact ⟨Sum.inl i,e⟩
  obtain ⟨i,e⟩ := y z m
  exact ⟨Sum.inr i,e⟩
end FiniteAffine

namespace PLStrip
def innerBox := {x : Plane | ‖x‖ ≤ 1/2}
def expand (x : Plane) := (2:ℝ) • x

theorem cover : slab = innerBox ∪ band := by
  ext x
  change ‖x‖ ≤ 1 ↔ ‖x‖ ≤ 1/2 ∨ (1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1)
  constructor
  · exact fun h => (le_total ‖x‖ (1/2)).imp_right (fun e => ⟨e,h⟩)
  rintro (h|h)
  · linarith
  exact h.2

theorem expand_norm (x : Plane) : ‖expand x‖ = 2 * ‖x‖ := by
  rw [expand,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

theorem into : MapsTo expand innerBox slab := by
  intro x (hx : ‖x‖ ≤ 1/2)
  change ‖expand x‖ ≤ 1
  rw [expand_norm]
  linarith

theorem expand_affine {u : Plane → ℝ} (h : FiniteAffine slab u) :
    FiniteAffine innerBox (fun x => u (expand x)) := by
  obtain ⟨ι,fin,c,a,b,p⟩ := h
  refine ⟨ι,fin,c,fun i => a i * 2,fun i => b i * 2,fun x hx => ?_⟩
  obtain ⟨i,e⟩ := p _ (into hx)
  refine ⟨i,?_⟩
  apply e.trans
  change c i + a i * (2*x.1) + b i * (2*x.2) = _
  ring

variable {F : Domain → R3} {m : ℤ} (D : SquareFilling (slope F m) (F '' Tube)ᶜ)
  (P : Param)

def attach (x : Plane) :=
  if ‖x‖ < 1/2 then D.d (expand x) else F (P.pt m x)

theorem on_band : EqOn (attach D P) (F ∘ P.pt m) band :=
  fun _ hx => if_neg (not_lt.mpr hx.1)

theorem on_inner : EqOn (attach D P) (D.d ∘ expand) innerBox := by
  intro x (hx : ‖x‖ ≤ 1/2)
  rcases hx.eq_or_lt with h|h
  · have ⟨a,b⟩ := P.inner m h
    unfold attach
    rw [if_neg h.not_lt,a,comp_apply,expand,← b,D.edge]
    rfl
  exact if_pos h

theorem cont (cf : Continuous F) : ContinuousOn (attach D P) slab := by
  rw [cover]
  have c : Continuous expand := by unfold expand; fun_prop
  exact ((D.cont.comp c.continuousOn into).congr (on_inner D P)).union_of_isClosed
    ((cf.comp_continuousOn (P.pt_cont m)).congr (on_band D P))
    (isClosed_le continuous_id.norm continuous_const)
    ((isClosed_le continuous_const continuous_id.norm).inter
      (isClosed_le continuous_id.norm continuous_const))

theorem form (h : ChartFormulas F) : Formulas slab (attach D P) := by
  have g := P.formulas m h
  have coord (π : R3 → ℝ) (l : FiniteAffine slab (π ∘ D.d))
      (r : FiniteAffine band (π ∘ F ∘ P.pt m)) :
      FiniteAffine slab (π ∘ attach D P) := by
    rw [cover]
    exact ((expand_affine l).congr (fun x hx => congrArg π (on_inner D P hx).symm)).join
      (r.congr (fun x hx => congrArg π (on_band D P hx).symm))
  exact ⟨coord Prod.fst D.form.1 g.1,coord (fun x => x.2.1) D.form.2.1 g.2.1,
    coord (fun x => x.2.2) D.form.2.2 g.2.2⟩

theorem outside {x : Plane} (h : ‖x‖ < 1/2) : attach D P x ∉ F '' Tube := by
  rw [attach,if_pos h]
  exact D.inside _ (by rw [expand_norm]; linarith)

theorem within {x : Plane} (h : x ∈ band) : attach D P x ∈ F '' Tube :=
  ⟨_,P.mem m h,(on_band D P h).symm⟩

theorem inj (hi : InjOn F DoubleTube) : InjOn (attach D P) slab := by
  intro x (hx : ‖x‖ ≤ 1) y (hy : ‖y‖ ≤ 1) e
  rcases lt_or_ge ‖x‖ (1/2) with a|a <;> rcases lt_or_ge ‖y‖ (1/2) with b|b
  · have eq := D.inj (into (show x ∈ innerBox from a.le)) (into (show y ∈ innerBox from b.le))
      ((on_inner D P a.le).symm.trans (e.trans (on_inner D P b.le)))
    exact smul_right_injective Plane (by norm_num : (2:ℝ) ≠ 0) eq
  · exact (outside D P a (e.symm ▸ within D P (show y ∈ band from ⟨b,hy⟩))).elim
  · exact (outside D P b (e ▸ within D P (show x ∈ band from ⟨a,hx⟩))).elim
  have x' : x ∈ band := ⟨a,hx⟩
  have y' : y ∈ band := ⟨b,hy⟩
  exact P.inj m x' y' (unit_inj F hi (P.mem m x') (P.mem m y')
    ((on_band D P x').symm.trans (e.trans (on_band D P y'))))

theorem edge (s : T) : attach D P (rim s) = F (s,0) := by
  rw [on_band D P (show rim s ∈ band from by simp [band]; norm_num),comp_apply,P.outer]

end PLStrip

/-- A proper finite-affine exterior square filling produces a finite-affine
embedded square filling of the core, with the prescribed parametrization. -/
theorem core_square {F : Domain → R3} {m : ℤ} (cf : Continuous F)
    (hi : InjOn F DoubleTube) (pl : ChartFormulas F)
    (D : SquareFilling (slope F m) (F '' Tube)ᶜ) :
    Nonempty (SquareFilling (fun s => F (s,0)) univ) := by
  obtain ⟨t,h,g⟩ := PLStrip.branch
  let P : Param := ⟨t,h,g⟩
  exact ⟨⟨attach D P,cont D P cf,inj D P hi,form D P pl,edge D P,fun _ _ => mem_univ _⟩⟩

open Ambient

def Bicollared {a : T → R3} {U : Set R3} (D : SquareFilling a U) : Prop :=
  ∃ b : ℝ, 1 < b ∧ ∃ J : Cube b → R3, IsEmbedding J ∧
    (∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ ≤ 1 → J x ∈ interior (range J)) ∧
    ∀ x : Cube b, x.val.2.2 = 0 → ‖x.val‖ ≤ 1 → J x = D.d (x.val.1,x.val.2.1)

theorem square_to_round {F : Domain → R3} (D : SquareFilling (fun s => F (s,0)) univ)
    (h : Bicollared D) : AmbientIsotopic (core F) roundCircle := by
  obtain ⟨b,hb,J,ej,inside,eq⟩ := h
  exact core_bicollar_PL (d := D.d) D.form.1 D.form.2.1 D.form.2.2 D.edge hb ej inside eq

end
end WeakSakuma
end
