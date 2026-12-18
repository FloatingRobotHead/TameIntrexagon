module

public import Tame.SixCompact
public import Tame.LineAndPlane

@[expose] public section

/-!
# A compact connected family of distinct six-secants

All lines are encoded by their distance functions with pointwise convergence.
No differentiability, isolation of contacts, or generic projection is required.
-/
namespace Tame
open Set Ray Ray.Box Ray.Split Lift
noncomputable section

/-- A continuum in the space of geometric lines, not a choice of
parametrizations of one line. -/
def SixSecantContinuum (K : Knot) : Prop :=
  ∃ T : Set (Space → ℝ), T ⊆ lineCode '' allSixLines K ∧
    IsCompact T ∧ IsConnected T ∧ ∃ f ∈ T, ∃ g ∈ T, f ≠ g

theorem small_line_piece {K : Knot} (no : ¬ SixSecantContinuum K)
    {S : Set (Space → ℝ)} (hc : IsCompact S) (sub : S ⊆ lineCode '' allSixLines K) :
    IsTotallyDisconnected S := by
  intro T ts conn x hx y hy
  by_contra ne
  apply no
  have cl : closure T ⊆ S := closure_minimal ts hc.isClosed
  exact ⟨closure T, cl.trans sub, hc.of_isClosed_subset isClosed_closure cl,
    ⟨⟨x,subset_closure hx⟩, conn.closure⟩, x, subset_closure hx, y, subset_closure hy, ne⟩

theorem six_line_empty {K : Knot} (thin : NoPlanarArc K)
    {L : Set Space} (mem : L ∈ allSixLines K) :
    IsClosed L ∧ L.Nonempty ∧ interior (K.curve ⁻¹' L) = ∅ := by
  obtain ⟨t,inj,_,_,rfl⟩ := mem
  refine ⟨axisLine_closed _ _, axisLine_nonempty _ _, thin _ _ ?_⟩
  have ne : t 1 - t 0 ≠ 0 := sub_ne_zero.mpr (inj.ne (by decide))
  intro full
  have dim := finrank_span_singleton (K := ℝ) ne
  rw [full] at dim
  norm_num [Space,finrank_euclideanSpace] at dim

theorem allSix_of_line {K : Knot} {t : Fin 6 → ℝ} (ord : StrictMono t)
    (width : t 5 < t 0 + 1) (line : OnLine K t) : recordLine K t ∈ allSixLines K := by
  have diff (i j : Fin 6) (ij : i < j) : K.curve (t i) ≠ K.curve (t j) := by
    refine knot_distinct K (ord ij) ?_
    have hi := ord.monotone (Fin.zero_le i)
    have hj := ord.monotone (show j ≤ 5 from Fin.le_last j)
    linarith
  refine ⟨K.curve ∘ t, ?_, fun i => ⟨t i,rfl⟩, line, rfl⟩
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (diff i j lt eq).elim
  · exact same
  · exact (diff j i gt eq.symm).elim

/-- Excluding a continuum of six-secants suffices. The set of lines itself
need not be closed, discrete, or even countable. -/
theorem intrexagon_of_no_sixSecantContinuum (K : Knot) (h : SignedTests K)
    (thin : NoPlanarArc K) (small : ¬ SixSecantContinuum K) :
    HasTrefoilHexagon K := by
  obtain ⟨S,hc,cover⟩ := six_line_cover K
  have sub (i) : S i ⊆ lineCode '' allSixLines K := cover ▸ subset_iUnion S i
  have hd (i) := small_line_piece small (hc i) (sub i)
  have empty (i) (A : Set Space) (ca : IsClosed A) (na : A.Nonempty)
      (mem : lineCode A ∈ S i) : interior (K.curve ⁻¹' A) = ∅ := by
    obtain ⟨B,hB,eq⟩ := sub i mem
    obtain ⟨cb,nb,free⟩ := six_line_empty thin hB
    rw [← lineCode_injective cb nb ca na eq]
    exact free
  obtain ⟨τ,σ,c,p,μ,κ,ν,H,ht,_,_,_,_,_,_,hv,hH,go⟩ := ordered_family K h
  obtain ⟨w,hw,hw',all⟩ := go H hH le_rfl
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  obtain ⟨C,cc,sc,bc,avoid⟩ := avoid_line_families K ht hw hw' hH S hc hd empty
    (fun P : Support.planes K => P.val) (fun P => listed_closed P.property)
  obtain ⟨x,a,b,r,s,g,_,good⟩ :=
    all (fun _ _ _ => 0) (fun _ => continuous_const) (fun _ _ _ => rfl)
      (fun _ _ _ _ => by simpa only [norm_zero] using hv)
      (fun _ => C) (fun _ => cc) (fun _ => sc) (fun _ => bc)
      (fun _ => H) (fun _ => ⟨le_rfl,le_rfl⟩)
  let t := orderedTimes hw hw' x a b
  have fit := good.fit
  obtain ⟨offLine,offPlane⟩ := avoid x (g false)
  rcases fit.alternative with yes|line|⟨P,hP,hits⟩
  · exact yes
  · have eq : through K (wz K hw hw' x) = recordLine K t :=
      (ordered_rearLine K hw hw' x a b).trans (common_line fit.order fit.width line)
    have mem : lineCode (recordLine K t) ∈ ⋃ i, S i := by
      rw [cover]
      exact mem_image_of_mem _ (allSix_of_line fit.order fit.width line)
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    rw [eq] at offLine
    exfalso
    apply offLine i hi
    intro j
    rw [← six_frame K hw hw' x a b j]
    exact line (frameIndex j)
  · exfalso
    apply offPlane ⟨P,hP⟩
    intro j
    rw [← six_frame K hw hw' x a b j]
    change K.curve (t (frameIndex j)) ∈ K.activeImage P
    rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hP),no_arc_plane thin hP]
    exact ⟨hits _,fun e => e⟩

theorem continuum_of_no_intrexagon (K : Knot) (h : SignedTests K)
    (thin : NoPlanarArc K) (no : ¬ HasTrefoilHexagon K) : SixSecantContinuum K :=
  by_contra fun b => no (intrexagon_of_no_sixSecantContinuum K h thin b)

/-- With rank one excluded by the rear multiplier, one can still use
the independent first multiplier to exclude fully active planar frames.
This argument allows arbitrary straight and planar intervals. -/
theorem planar_obstruction_of_no_continuum (K : Knot) (h : SignedTests K)
    (no : ¬ HasTrefoilHexagon K) (small : ¬ SixSecantContinuum K) :
    ∃ (t : Fin 6 → ℝ) (P : Set Space), HasFit K t ∧ ¬ OnLine K t ∧
      rearLine K t ∉ allSixLines K ∧
      (∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ rearLine K t) ∧
      P ∈ Support.planes K ∧ (∀ i, K.curve (t i) ∈ P) ∧
      ∃ j, t (frameIndex j) ∈ interior (K.curve ⁻¹' P) := by
  obtain ⟨S,hc,cover⟩ := six_line_cover K
  have sub (i) : S i ⊆ lineCode '' allSixLines K := cover ▸ subset_iUnion S i
  have hd (i) := small_line_piece small (hc i) (sub i)
  let D : ℕ ⊕ (ℚ × ℚ) → Set (Space → ℝ) := Sum.elim S
    (fun a => {lineCode (axisLine (K.curve a.1) (K.curve a.2 - K.curve a.1))})
  have cd (i) : IsCompact (D i) := by
    cases i with
    | inl i => exact hc i
    | inr i => exact isCompact_singleton
  have dd (i) : IsTotallyDisconnected (D i) := by
    cases i with
    | inl i => exact hd i
    | inr i => exact isTotallyDisconnected_singleton
  obtain ⟨τ,σ,c,p,μ,κ,ν,H,ht,_,_,_,_,_,_,hv,hH,go⟩ := ordered_family K h
  obtain ⟨w,hw,hw',all⟩ := go H hH le_rfl
  letI : Countable (Support.planes K) := (Support.countable_planes K).to_subtype
  obtain ⟨C,cc,sc,bc,avoid⟩ := avoid_active_frames K ht hw hw' hH
    (fun P : Support.planes K => P.val) (fun P => listed_closed P.property)
  obtain ⟨B,cb,sb,bb,off⟩ := avoid_rear_families K ht hw hw' hH D cd dd
  let W : Bool → FrameBase τ → ℝ := fun i => if i then B else C
  have cw (i) : Continuous (W i) := by cases i; exact cc; exact cb
  have sw (i) (d : Icc τ (1-τ)) (u : Bool → Time) :
      W i (topEdge d,u) = W i (bottom d,u) := by cases i; exact sc d u; exact sb d u
  have bw (i) (x) : W i x ∈ Icc (3/4 : ℝ) (5/4) := by cases i; exact bc x; exact bb x
  obtain ⟨x,a,b,r,s,g,_,fit⟩ :=
    all (fun _ _ _ => 0) (fun _ => continuous_const) (fun _ _ _ => rfl)
      (fun _ _ _ _ => by simpa only [norm_zero] using hv)
      W cw sw bw (fun _ => H) (fun _ => ⟨le_rfl,le_rfl⟩)
  let t := orderedTimes hw hw' x a b
  have free := off x (g true)
  have absent : rearLine K t ∉ allSixLines K := by
    rw [show rearLine K t = _ from (ordered_rearLine K hw hw' x a b).symm]
    intro hit
    have mem := mem_image_of_mem lineCode hit
    rw [← cover] at mem
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact free (.inl i) hi
  have high : ¬ OnLine K t := by
    intro line
    apply absent
    rw [common_line fit.fit.order fit.fit.width line]
    exact allSix_of_line fit.fit.order fit.fit.width line
  obtain ⟨P,hP,inc⟩ := (fit.fit.alternative.resolve_left no).resolve_left high
  refine ⟨t,P,⟨p,_,_,_,_,fit.fit⟩,high,absent,?_,hP,inc,?_⟩
  · intro u v lt
    rw [show rearLine K t = _ from (ordered_rearLine K hw hw' x a b).symm]
    by_contra! arc
    obtain ⟨j,e⟩ := rational_of_arc K _ lt arc
    exact free (.inr j) (congrArg lineCode e.symm)
  by_contra! outside
  apply avoid x (g false) ⟨P,hP⟩
  intro j
  rw [← six_frame K hw hw' x a b j]
  change K.curve (t (frameIndex j)) ∈ K.activeImage P
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hP)]
  exact ⟨inc _,outside j⟩

end
end Tame
