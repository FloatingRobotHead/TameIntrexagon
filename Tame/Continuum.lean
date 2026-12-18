module

public import Tame.ThinFrames
public import Tame.LineAvoid

@[expose] public section

/-!
# Simultaneous exclusion of disconnected families of lines

We code a line by its distance function with the pointwise topology.
A connected family of frames whose rear lines have codes in a totally
disconnected set has one fixed rear line. If the line carries no arc of
the knot, a connected family with all four vertices on that line is
constant. Compactness of families of codes permits countably many such
exclusions together with countably many active-contact exclusions.
-/
set_option maxHeartbeats 2000000

namespace Tame.Ray.Box
open Set
open scoped RealInnerProductSpace
noncomputable section

def lineCode (A : Set Space) : Space → ℝ := fun x => Metric.infDist x A

theorem lineCode_injective {A B : Set Space}
    (ca : IsClosed A) (na : A.Nonempty) (cb : IsClosed B) (nb : B.Nonempty)
    (eq : lineCode A = lineCode B) : A = B := by
  ext x
  rw [ca.mem_iff_infDist_zero na,cb.mem_iff_infDist_zero nb,
    show Metric.infDist x A = Metric.infDist x B from congrFun eq x]

theorem lineCode_eval_continuous {X : Type*} [TopologicalSpace X] {a v y : X → Space}
    (ca : Continuous a) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) (cy : Continuous y) :
    Continuous (fun x => lineCode (axisLine (a x) (v x)) (y x)) := by
  let n (x : X) := ‖v x‖⁻¹ • v x
  have cn : Continuous n := by
    have hh := (cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (nz x))).smul cv
    convert hh using 1
  have norm (x : X) : ‖n x‖ = 1 := by
    unfold n
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz x))]
  have same (x : X) : axisLine (a x) (n x) = axisLine (a x) (v x) := by
    unfold n axisLine
    rw [Submodule.span_singleton_smul_eq (inv_ne_zero (norm_ne_zero_iff.mpr (nz x))).isUnit]
  have dist (x : X) : lineCode (axisLine (a x) (v x)) (y x) =
      ‖y x - a x - ⟪y x - a x,n x⟫ • n x‖ := by
    rw [← same x]
    exact axis_distance _ _ _ (norm x)
  simp_rw [dist]
  have hh := ((cy.sub ca).sub (((cy.sub ca).inner (𝕜 := ℝ) cn).smul cn)).norm
  convert hh using 1

theorem lineCode_continuous {X : Type*} [TopologicalSpace X] {a v : X → Space}
    (ca : Continuous a) (cv : Continuous v) (nz : ∀ x, v x ≠ 0) :
    Continuous (fun x => lineCode (axisLine (a x) (v x))) := by
  apply continuous_pi
  intro y
  exact lineCode_eval_continuous ca cv nz (continuous_const : Continuous (fun _ : X => y))

variable (K : Knot) {τ w L : ℝ} {ι κ : Type*} [Countable ι] [Countable κ]

private def frameAxis (v : Fin 4 → Space) := axisLine (v 2) (v 3 - v 2)

private theorem thin_line_frames (τ : ℝ) (hw : 0 < w) (hs : w < 1/2)
    {S : Set (Space → ℝ)} (hc : IsCompact S) (hd : IsTotallyDisconnected S)
    (thin : ∀ A : Set Space, IsClosed A → A.Nonempty → lineCode A ∈ S →
      interior (K.curve ⁻¹' A) = ∅) :
    let F := {v : range (vertices K (τ := τ) w) |
      lineCode (frameAxis v.val) ∈ S ∧ ∀ j, v.val j ∈ frameAxis v.val}
    IsCompact F ∧ IsTotallyDisconnected F := by
  let B := range (vertices K (τ := τ) w)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_range (vertices_continuous K w))
  have ev (j : Fin 4) : Continuous (fun x : B => x.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have nz (x : B) : x.val 3 - x.val 2 ≠ 0 := by
    obtain ⟨p,ep⟩ := x.property
    rw [← ep]
    exact chord_ne K hw hs p
  let code (x : B) := lineCode (frameAxis x.val)
  have cc : Continuous code := lineCode_continuous (ev 2) ((ev 3).sub (ev 2)) nz
  have cm (j : Fin 4) : IsClosed {x : B | x.val j ∈ frameAxis x.val} := by
    have same : {x : B | x.val j ∈ frameAxis x.val} = {x : B | code x (x.val j) = 0} := by
      ext x
      exact (axisLine_closed _ _).mem_iff_infDist_zero (axisLine_nonempty _ _)
    rw [same]
    exact isClosed_eq (lineCode_eval_continuous (ev 2) ((ev 3).sub (ev 2)) nz (ev j))
      continuous_const
  constructor
  · change IsCompact {x : B | code x ∈ S ∧ ∀ j, x.val j ∈ frameAxis x.val}
    rw [setOf_and,setOf_forall]
    exact ((hc.isClosed.preimage cc).inter (isClosed_iInter cm)).isCompact
  intro T sub conn x hx y hy
  let A := frameAxis x.val
  have ca : IsClosed A := axisLine_closed _ _
  have na : A.Nonempty := axisLine_nonempty _ _
  have empty := thin A ca na (sub hx).1
  have inc : code '' T ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact (sub hz).1
  have fixed (z : B) (hz : z ∈ T) : frameAxis z.val = A := by
    apply lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _) ca na
    exact hd _ inc (conn.image code cc.continuousOn)
      (mem_image_of_mem code hz) (mem_image_of_mem code hx)
  have inside : T ⊆ {z : B | ∀ j, z.val j ∈ K.activeImage A} := by
    intro z hz j
    have on : z.val j ∈ A := by
      rw [← fixed z hz]
      exact (sub hz).2 j
    have mem : z.val j ∈ range K.curve := by
      obtain ⟨p,ep⟩ := z.property
      rw [← ep]
      exact vertices_mem K w p j
    obtain ⟨t,et⟩ := mem
    rw [← et,K.curve_mem_activeImage_iff,K.activeTimes_eq ca,empty]
    exact ⟨show K.curve t ∈ A from et.symm ▸ on,by simp⟩
  exact (thin_frames K τ w (K.activeImage_compact A)
    (K.activeImage_totallyDisconnected ca)).2 T inside conn hx hy

theorem avoid_line_families (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hL : 0 < L) (S : ι → Set (Space → ℝ)) (hc : ∀ i, IsCompact (S i))
    (hd : ∀ i, IsTotallyDisconnected (S i))
    (thin : ∀ i (A : Set Space), IsClosed A → A.Nonempty → lineCode A ∈ S i →
      interior (K.curve ⁻¹' A) = ∅)
    (P : κ → Set Space) (closed : ∀ i, IsClosed (P i)) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x false * C x = L →
        (∀ i, lineCode (through K (wz K hw hs x)) ∈ S i →
          ¬ ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) ∧
        (∀ i, ¬ ∀ j, vertices K w x j ∈ K.activeImage (P i)) := by
  obtain ⟨g,descend⟩ := growth_on_vertices K ht hw hs
  let B := range (vertices K (τ := τ) w)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_range (vertices_continuous K w))
  let F : ι ⊕ κ → Set B := Sum.elim
    (fun i => {v : B | lineCode (frameAxis v.val) ∈ S i ∧ ∀ j, v.val j ∈ frameAxis v.val})
    (fun i => {v : B | ∀ j, v.val j ∈ K.activeImage (P i)})
  have small (i) : IsCompact (F i) ∧ IsTotallyDisconnected (F i) := by
    cases i with
    | inl i => exact thin_line_frames K τ hw hs (hc i) (hd i) (thin i)
    | inr i =>
      exact thin_frames K τ w (K.activeImage_compact (P i))
        (K.activeImage_totallyDisconnected (closed i))
  obtain ⟨f,bounds,avoid⟩ := avoid_levels g g.continuous hL F
    (fun i => (small i).1) (fun i => (small i).2)
  let π : FrameBase τ → B := rangeFactorization (vertices K w)
  have cπ : Continuous π := (vertices_continuous K w).subtype_mk _
  refine ⟨f ∘ π, f.continuous.comp cπ, ?_, fun x => bounds (π x), ?_⟩
  · intro d u
    exact congrArg f (show π (topEdge d,u) = π (bottom d,u) from
      Subtype.ext (vertices_seam K w d u))
  intro x eq
  have miss (i) : π x ∉ F i := fun h => avoid i (π x) h
    ((congrArg (fun z => z * f (π x)) (descend x)).trans eq)
  constructor
  · intro i member on
    rw [wz_line] at member on
    exact miss (.inl i) ⟨member,on⟩
  exact fun i => miss (.inr i)


set_option maxHeartbeats 1200000 in
/-- The rear gap alone excludes any countable union of compact totally
disconnected families of lines. Unlike frame avoidance this remains true
when lines in the family contain straight subarcs. Fixing the line code
reduces the two remaining coordinates to the countable union in on_piece. -/
theorem avoid_rear_families (ht : 0 < τ) (hw : 0 < w) (hs : w < 1/2)
    (hL : 0 < L) (S : ι → Set (Space → ℝ)) (hc : ∀ i, IsCompact (S i))
    (hd : ∀ i, IsTotallyDisconnected (S i)) :
    ∃ C : FrameBase τ → ℝ, Continuous C ∧
      (∀ d u, C (topEdge d,u) = C (bottom d,u)) ∧
      (∀ x, C x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      ∀ x, growth K hw hs x true * C x = L →
        ∀ i, lineCode (through K (wz K hw hs x)) ∉ S i := by
  let key (x : FrameBase τ) := (lineCode (through K (wz K hw hs x)),
    K.curve (lineCoordinate K.curve (through K (wz K hw hs x)) (start x true)),
    growth K hw hs x true)
  have cl : Continuous (fun x : FrameBase τ => lineCode (through K (wz K hw hs x))) := by
    simp_rw [wz_line]
    exact lineCode_continuous (K.continuous.comp (start_continuous true))
      (chord_continuous K w) (chord_ne K hw hs)
  have ck : Continuous key := cl.prodMk
    ((K.continuous.comp (wz_coordinate_continuous K hw hs (start_continuous true))).prodMk
      (growth_continuous K hw hs true))
  let B := range key
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_range ck)
  let code (x : B) := x.val.1
  let pair (x : B) := x.val.2
  have cc : Continuous code := continuous_subtype_val.fst
  have cp : Continuous pair := continuous_subtype_val.snd
  let F (i : ι) := code ⁻¹' S i
  have cf (i) : IsCompact (F i) := ((hc i).isClosed.preimage cc).isCompact
  have df (i) : IsTotallyDisconnected (F i) := by
    apply Continuation.isTotallyDisconnected_of_image_fibers cc.continuousOn
    · exact fun T sub => hd i T (sub.trans (image_preimage_subset _ _))
    rintro _ ⟨z,hz,rfl⟩
    let G := F i ∩ code ⁻¹' {code z}
    have gc : IsCompact G := (cf i).inter_right (isClosed_singleton.preimage cc)
    obtain ⟨q,eq⟩ := z.property
    let l := wz K hw hs q
    have eql : lineCode (through K l) = code z := congrArg Prod.fst eq
    have small : IsTotallyDisconnected (pair '' G) := by
      apply Continuation.isTotallyDisconnected_of_countable_cover (gc.image cp)
        (piece K l) (fun n => (piece_small K l n).1.isClosed) (fun n => (piece_small K l n).2)
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨p,ep⟩ := x.property
      have ec : lineCode (through K (wz K hw hs p)) = code x := congrArg Prod.fst ep
      have same : through K (wz K hw hs p) = through K l :=
        lineCode_injective (axisLine_closed _ _) (axisLine_nonempty _ _)
          (axisLine_closed _ _) (axisLine_nonempty _ _) (ec.trans ((show code x = code z from hx.2).trans eql.symm))
      change ∃ n, x.val.2 ∈ piece K l n
      rw [← ep]
      exact on_piece K ht hw hs p l same
    intro T sub conn x hx y hy
    have ce : code x = code y := (show code x = code z from (sub hx).2).trans
      (show code y = code z from (sub hy).2).symm
    exact Subtype.ext (Prod.ext ce (small _ (image_mono sub)
      (conn.image pair cp.continuousOn) (mem_image_of_mem pair hx) (mem_image_of_mem pair hy)))
  obtain ⟨f,bound,avoid⟩ := avoid_levels (fun x : B => x.val.2.2)
    cp.snd hL F cf df
  let π : FrameBase τ → B := rangeFactorization key
  have cπ : Continuous π := ck.subtype_mk _
  refine ⟨f ∘ π,f.continuous.comp cπ,?_,fun x => bound (π x),?_⟩
  · intro d u
    apply congrArg f
    apply Subtype.ext
    change key (topEdge d,u) = key (bottom d,u)
    unfold key
    rw [growth_seam,wz_seam,start_seam,line_add_one,K.periodic]
  intro x hit i hi
  exact avoid i (π x) hi hit

end
end Tame.Ray.Box
