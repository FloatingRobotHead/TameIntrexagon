module

public import ChartDegree

@[expose] public section

/-! Map an escape to the exact exterior predicate in Winding.lean.
Only the loop and its filling are transported to the chart. The rays
are straight in the original Euclidean coordinates before perturbation. -/
namespace Tame.Ray.Box
open Set Function Metric Topology WeakSakuma WeakSakuma.Radial
open scoped OnePoint
noncomputable section
variable {E : Type} [TopologicalSpace E] [T2Space E]
variable {K : Knot} {F : Domain → E} {e : Space ≃ₜ E} {ρ : ℝ}

/-- No alignment of the parametrizations, or choice of orientation, is imposed. -/
structure ChartOn (K : Knot) (e : Space ≃ₜ E) (F : Domain → E) : Prop where
  continuous : Continuous F
  injective : InjOn F DoubleTube
  interior : IsOpen (F '' OpenDouble)
  image : e '' range K.curve = core F

namespace ChartOn
variable (C : ChartOn K e F)
include C

omit [T2Space E] in
theorem center (t : ℝ) : ∃ s : T, F (s,0) = e (K.curve t) := by
  have h : e (K.curve t) ∈ core F :=
    C.image ▸ mem_image_of_mem e (mem_range_self t)
  obtain ⟨⟨s,v⟩,hv,eq⟩ := h
  change v = 0 at hv
  subst v
  exact ⟨s,eq⟩

/-- One tube radius serves all paths, perturbations, and equations. -/
theorem radius :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ MapsTo e (Ray.Tube K ρ) (F '' Radial.Tube) := by
  have sub : range K.curve ⊆ e ⁻¹' (F '' OpenTube) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨s,h⟩ := C.center t
    exact ⟨(s,0),by simp [OpenTube],h⟩
  obtain ⟨r,hr,near⟩ := (knot_compact K).exists_thickening_subset_open
    ((unit_open F C.continuous C.injective C.interior).preimage e.continuous) sub
  let ρ := min (r/2) (1/20)
  refine ⟨ρ,lt_min (by positivity) (by norm_num),lt_of_le_of_lt (min_le_right _ _)
    (by norm_num),?_⟩
  rintro x ⟨y,hy,d⟩
  have bound : ρ ≤ r/2 := min_le_left _ _
  obtain ⟨p,hp,eq⟩ := near (mem_thickening_iff.mpr ⟨y,hy,show dist x y < r by linarith⟩)
  exact ⟨p,(show ‖p.2‖ < 1 from hp).le,eq⟩

theorem decode (near : MapsTo e (Ray.Tube K ρ) (F '' Radial.Tube)) :
    ∃ D : Space → Domain, ContinuousOn D (Ray.Tube K ρ) ∧
      (∀ x, D x ∈ Radial.Tube) ∧ ∀ x ∈ Ray.Tube K ρ, F (D x) = e x := by
  classical
  letI : CompactSpace Radial.Tube := isCompact_iff_compactSpace.mp compact_tube
  letI : Nonempty Radial.Tube := ⟨⟨(0,0),by simp [Radial.Tube]⟩⟩
  let G : Radial.Tube → E := fun p => F p.val
  have inj : Injective G := fun p q eq => Subtype.ext (unit_inj F C.injective p.2 q.2 eq)
  have emb := (C.continuous.comp (continuous_subtype_val (p := fun x => x ∈ Radial.Tube))).isClosedEmbedding inj
  let D : Space → Radial.Tube := fun x => invFun G (e x)
  have back (x) (hx : x ∈ Ray.Tube K ρ) : G (D x) = e x := by
    obtain ⟨p,hp,eq⟩ := near hx
    have eq' : G ⟨p,hp⟩ = e x := eq
    change G (invFun G (e x)) = e x
    rw [← eq',leftInverse_invFun inj _]
  have cd : ContinuousOn D (Ray.Tube K ρ) := by
    apply emb.isEmbedding.isInducing.continuousOn_iff.mpr
    exact e.continuous.continuousOn.congr back
  exact ⟨fun x => (D x).val,continuous_subtype_val.comp_continuousOn cd,
    fun x => (D x).property,back⟩

omit [T2Space E] in
/-- Motion through the filled tube preserves the integer of a real lift.
The outward square gives an actual filling in the complement. -/
private theorem read_loop {D : Space → Domain}
    (cd : ContinuousOn D (Ray.Tube K ρ)) (mem : ∀ x, D x ∈ Radial.Tube)
    (back : ∀ x ∈ Ray.Tube K ρ, F (D x) = e x)
    {b : ℝ → ℝ} (cb : Continuous b)
    (lb : ∀ x, modOne (b x) = (D (K.curve x)).1)
    {d : ℤ} (period : ∀ x (n : ℤ), b (x+n) = b x + ↑(d*n))
    {n : ℤ} (esc : RayEscape K ρ n) :
    ExteriorWinding (OnePoint.some ∘ F) (d*n) := by
  obtain ⟨a,A,B,ca,ea,cA,cB,sA,sB,inside,away,start,join,finish⟩ := esc
  let L (p : I × I) := D (A (p.2,p.1))
  have cl : Continuous L := cd.comp_continuous (cA.comp continuous_swap) (fun p => inside _)
  have sl (s : I) : L (s,1) = L (s,0) := by simp only [L, sA]
  obtain ⟨w,cw,lw,ew⟩ := circle_lift_transport (fun p => (L p).1) cl.fst
    (fun s => congrArg Prod.fst (sl s)) (a := b ∘ a) (n := d*n) (cb.comp ca)
    (fun t => by change modOne (b (a t)) = (D (A (t,0))).1; rw [start,lb])
    (by simp only [comp_apply,ea,period])
  let u (x : I) := L (1,x)
  have link (x : I) : e.onePointCongr (B (x,0)) = (OnePoint.some ∘ F) (u x) := by
    rw [join]
    exact congrArg OnePoint.some (back _ (inside (x,1))).symm
  have avoid (p : I × I) : e.onePointCongr (B p) ∈ (core (OnePoint.some ∘ F))ᶜ := by
    rintro ⟨y,hy,eq⟩
    have coremem : F y ∈ e '' range K.curve := C.image.symm ▸ (show F y ∈ core F from ⟨y,hy,rfl⟩)
    obtain ⟨z,hz,h⟩ := coremem
    exact away p ⟨z,hz,e.onePointCongr.injective ((congrArg OnePoint.some h).trans eq)⟩
  let H (p : I × I) : ↥((core (OnePoint.some ∘ F))ᶜ) :=
    ⟨e.onePointCongr (B (p.2,p.1)),avoid _⟩
  have cH : Continuous H := (e.onePointCongr.continuous.comp
    (cB.comp continuous_swap)).subtype_mk _
  refine ⟨u,w,cl.comp (continuous_const.prodMk continuous_id),sl 1,?_,cw,lw,ew,
    fun t => H (0,t),link,H,cH,fun _ => rfl,?_,?_⟩
  · intro t
    refine ⟨norm_pos_iff.mpr ?_,mem _⟩
    intro zero
    exact avoid (t,0) ⟨u t,zero,(link t).symm⟩
  · intro t
    apply Subtype.ext
    simp only [H,finish]
  · intro t
    apply Subtype.ext
    simp only [H,sB]

theorem exterior_of_escape (pos : 0 < ρ)
    (near : MapsTo e (Ray.Tube K ρ) (F '' Radial.Tube))
    {n : ℤ} (esc : RayEscape K ρ n) : ExteriorWinding (OnePoint.some ∘ F) n := by
  obtain ⟨D,cd,mem,back⟩ := C.decode near
  have tube (x : ℝ) : K.curve x ∈ Ray.Tube K ρ :=
    ⟨_,mem_range_self x, by rw [dist_self]; positivity⟩
  let g (x : ℝ) := (D (K.curve x)).1
  have cg : Continuous g := (cd.comp_continuous K.continuous tube).fst
  have per : Periodic g 1 := fun x => by simp only [g,K.periodic x]
  have eq (x : ℝ) : F (g x,0) = e (K.curve x) := by
    obtain ⟨s,h⟩ := C.center x
    have iden : D (K.curve x) = (s,0) := unit_inj F C.injective (mem _)
      (by simp [Radial.Tube]) ((back _ (tube x)).trans h.symm)
    simpa only [g,iden] using h
  have sep (x y : ℝ) (l : x < y) (r : y < x+1) : g x ≠ g y := by
    intro h
    apply knot_distinct K l r
    apply e.injective
    rw [← eq,← eq,h]
  obtain ⟨b,d,unit,cb,lb,period⟩ := primitive_longitude g cg per sep
  rcases unit with rfl|rfl
  · simpa only [one_mul] using C.read_loop cd mem back cb lb period esc
  · simpa only [neg_one_mul,neg_neg] using C.read_loop cd mem back cb lb period (reverse_escape esc)

/-- Exactly the premise of the compactified winding-one theorem. -/
theorem total_of_escapes (pos : 0 < ρ)
    (near : MapsTo e (Ray.Tube K ρ) (F '' Radial.Tube))
    (total : Winding.Total (RayEscape K ρ) 1) : TotalOne (OnePoint.some ∘ F) := by
  obtain ⟨ns,w,one⟩ := total
  exact ⟨ns,fun n hn => C.exterior_of_escape pos near (w n hn),one⟩

end ChartOn
end
end Tame.Ray.Box
