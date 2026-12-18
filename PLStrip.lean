module
public import SquarePL
public import RimInverse
public import RimPieces
public import SquareAnnulus
public import Clip

/-!
# An annulus with finitely many affine formulas for any integer twist

On each intermediate square, use a monotone piecewise affine map of
each side onto a full side. Clip the two transverse coordinates at
radius 2(1-‖x‖). The transverse norm recovers the square level exactly.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Radial
noncomputable section

abbrev Plane := ℝ × ℝ

def slab := {x : Plane | ‖x‖ ≤ 1}

/-- Each of the three coordinates is selected from finite affine data. -/
def Formulas (S : Set Plane) (d : Plane → R3) :=
  FiniteAffine S (fun x => (d x).1) ∧ FiniteAffine S (fun x => (d x).2.1) ∧
  FiniteAffine S (fun x => (d x).2.2)

/-- The input product chart in unwrapped coordinates, restricted to the
unit tube. Continuity and injectivity are separate hypotheses. -/
def ChartCoordinate (g : Domain → ℝ) :=
  ∃ (ι : Type) (_ : Finite ι) (c l a b : ι → ℝ),
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : Plane, ‖y‖ ≤ 1 →
      ∃ i, g (modOne t,y) = c i + l i * t + a i * y.1 + b i * y.2

def ChartFormulas (F : Domain → R3) :=
  ChartCoordinate (fun z => (F z).1) ∧ ChartCoordinate (fun z => (F z).2.1) ∧
    ChartCoordinate (fun z => (F z).2.2)

namespace PLStrip
def band : Set Plane := {x | 1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
def radius (x : Plane) : ℝ := 2 * (1-‖x‖)

theorem bounds {x : Plane} (hx : x ∈ band) : 0 ≤ radius x ∧ radius x ≤ 1 := by
  unfold radius
  constructor <;> linarith [hx.1,hx.2]

theorem radius_formula : FiniteAffine band radius :=
  ((FiniteAffine.const band 1).sub (FiniteAffine.norm band)).smul 2

theorem ann_formula : FiniteAffine band (fun x => (annDir x).1) ∧
    FiniteAffine band (fun x => (annDir x).2) := by
  have r := (FiniteAffine.const band 1).sub (FiniteAffine.norm band)
  have x := FiniteAffine.fst band
  have y := FiniteAffine.snd band
  exact ⟨x.add (r.neg.max (r.min x)),y.add (r.neg.max (r.min y))⟩

/-- A branch of the parameter need not be continuous across the seam. -/
theorem branch : ∃ t : Plane → ℝ, FiniteAffine band t ∧
    ∀ x ∈ band, 0 ≤ t x ∧ t x ≤ 1 ∧ rim (modOne (t x)) = annDir x := by
  classical
  obtain ⟨ι,fin,c,a,b,inv⟩ := rim_inverse_pieces
  let w (i : ι) (x : Plane) := c i + a i * (annDir x).1 + b i * (annDir x).2
  have h (x : Plane) (hx : x ∈ band) :
      ∃ i, 0 ≤ w i x ∧ w i x ≤ 1 ∧ rim (modOne (w i x)) = annDir x :=
    inv _ (annDir_norm hx.1 hx.2)
  let t (x : Plane) := if hx : x ∈ band then w (h x hx).choose x else 0
  refine ⟨t,FiniteAffine.select w (fun i => ?_) (fun x hx => ?_),fun x hx => ?_⟩
  · exact ((FiniteAffine.const band _).add (ann_formula.1.smul (a i))).add
      (ann_formula.2.smul (b i))
  · exact ⟨_,dif_pos hx⟩
  unfold t
  rw [dif_pos hx]
  exact (h x hx).choose_spec

structure Param where
  t : Plane → ℝ
  form : FiniteAffine band t
  ok : ∀ x ∈ band, 0 ≤ t x ∧ t x ≤ 1 ∧ rim (modOne (t x)) = annDir x

namespace Param
variable (P : Param)
def s (x : Plane) := modOne (P.t x)
def v (m : ℤ) (x : Plane) := rim (m • P.s x)
def pt (m : ℤ) (x : Plane) : Domain := (P.s x,clip (radius x) (P.v m x))

theorem s_cont : ContinuousOn P.s band := by
  have emb := (rim_cont.isClosedEmbedding rim_inj).isEmbedding
  rw [continuousOn_iff_continuous_domRestrict,emb.continuous_iff]
  have eq : rim ∘ band.domRestrict P.s = annDir ∘ Subtype.val := by
    ext x <;> rw [comp_apply,Set.domRestrict_apply] <;>
      exact congrArg _ (P.ok _ x.property).2.2
  rw [eq]
  exact annDir_cont.comp continuous_subtype_val

theorem pt_cont (m : ℤ) : ContinuousOn (P.pt m) band := by
  have cr : Continuous radius := continuous_const.mul (continuous_const.sub continuous_id.norm)
  have cv : ContinuousOn (P.v m) band :=
    rim_cont.comp_continuousOn (continuous_const_smul m |>.comp_continuousOn P.s_cont)
  exact P.s_cont.prodMk (clip_cont.comp_continuousOn (cr.continuousOn.prodMk cv))

theorem transverse (m : ℤ) {x} (h : x ∈ band) : ‖(P.pt m x).2‖ = radius x :=
  clip_norm (bounds h).1 (bounds h).2 (rim_norm _)

theorem mem (m : ℤ) {x} (h : x ∈ band) : P.pt m x ∈ Tube :=
  (P.transverse m h).trans_le (bounds h).2

theorem inj (m : ℤ) : InjOn (P.pt m) band := by
  intro x hx y hy e
  have rad := (P.transverse m hx).symm.trans
    ((congrArg (fun w : Domain => ‖w.2‖) e).trans (P.transverse m hy))
  have eq : modOne (P.t x) = modOne (P.t y) := congrArg Prod.fst e
  apply annDir_inj (by unfold radius at rad; linarith)
  exact (P.ok x hx).2.2.symm.trans ((congrArg rim eq).trans (P.ok y hy).2.2)

theorem inner (m : ℤ) {x : Plane} (h : ‖x‖ = 1/2) :
    P.pt m x = (P.s x,rim (m • P.s x)) ∧ rim (P.s x) = (2:ℝ) • x := by
  have hx : x ∈ band := ⟨h.ge,by linarith⟩
  have eq : radius x = 1 := by unfold radius; linarith
  exact ⟨by unfold pt v; rw [eq,clip_one (rim_norm _)], (P.ok _ hx).2.2.trans (annDir_half h)⟩

theorem outer (m : ℤ) (u : T) : P.pt m (rim u) = (u,0) := by
  have hx : rim u ∈ band := by simp [band]; norm_num
  have eq : P.s (rim u) = u := rim_inj ((P.ok _ hx).2.2.trans (annDir_one (rim_norm _)))
  simp [pt,radius,eq,clip_zero]

theorem v_form (m : ℤ) (π : Plane → ℝ)
    (a : ∀ x y t, π (x + t • y) = π x + t * π y) :
    FiniteAffine band (fun x => π (P.v m x)) := by
  obtain ⟨ι,fin,u,w,h⟩ := rim_pieces m
  refine FiniteAffine.select (fun i x => π (u i) + π (w i) * P.t x)
    (fun i => (FiniteAffine.const band _).add (P.form.smul _)) ?_
  intro x hx
  obtain ⟨i,e⟩ := h (P.t x) (P.ok x hx).1 (P.ok x hx).2.1
  exact ⟨i,by unfold v s; rw [e,a,mul_comm]⟩

theorem chart_form (m : ℤ) {g : Domain → ℝ} (cg : ChartCoordinate g) :
    FiniteAffine band (fun x => g (P.pt m x)) := by
  have r := radius_formula
  have x := r.neg.max (r.min (P.v_form m Prod.fst (fun _ _ _ => rfl)))
  have y := r.neg.max (r.min (P.v_form m Prod.snd (fun _ _ _ => rfl)))
  obtain ⟨ι,fin,c,l,a,b,h⟩ := cg
  refine FiniteAffine.select (fun i z => c i + l i * P.t z + a i * (P.pt m z).2.1 +
    b i * (P.pt m z).2.2) (fun i => ?_) (fun z hz => ?_)
  · exact (((FiniteAffine.const band _).add (P.form.smul _)).add (x.smul _)).add (y.smul _)
  exact h _ (P.ok z hz).1 (P.ok z hz).2.1 _ (P.mem m hz)

theorem formulas (m : ℤ) {F : Domain → R3} (h : ChartFormulas F) :
    Formulas band (F ∘ P.pt m) :=
  ⟨P.chart_form m h.1,P.chart_form m h.2.1,P.chart_form m h.2.2⟩

end Param
end PLStrip
end
end WeakSakuma
end
