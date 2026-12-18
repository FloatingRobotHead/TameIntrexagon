module

public import Tame.RemoveCutoffs

@[expose] public section

/-!
# A single cutoff for all counted split records

We keep the direction of WZ as an independent variable in a compact
space. Including lines whose anchor is W, without imposing the further
constraint that Z lies on the line, avoids choosing any limiting
direction when Z tends to W.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section

variable {τ ρ σ : ℝ}

namespace Family
variable {X : Type*} [TopologicalSpace X] (K : Knot) (F : Family τ X)

/-- The closed margin conditions inherited from opposite counted hits. -/
def marginSet (ρ σ : ℝ) : Set X :=
  {x | K.curve (F.l x).1 = second K (F.z x) ∧
    Gaps (F.z x) (F.a x) (F.b x) σ ∧ σ ≤ |F.r x - F.s x| ∧
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) (F.z x) (F.r x) ∧
    ρ^2 / 2 ≤ progress (range K.curve) (secant K) (F.z x) (F.s x)}

theorem closed_marginSet (ht : 0 < τ) (ρ σ : ℝ) :
    IsClosed (F.marginSet K ρ σ) := by
  have closedGaps : IsClosed {x | Gaps (F.z x) (F.a x) (F.b x) σ} :=
    (isClosed_le continuous_const F.ca.subtype_val).inter
      ((isClosed_le continuous_const (F.cz.snd.subtype_val.sub F.ca.subtype_val)).inter
        ((isClosed_le continuous_const (F.cb.subtype_val.sub F.cz.snd.subtype_val)).inter
          (isClosed_le continuous_const (continuous_const.sub F.cb.subtype_val))))
  have cp := continuous_progress (K := range K.curve) (secant_continuous K ht)
  exact (isClosed_eq (K.continuous.comp F.cl.fst.subtype_val) (F.cW K)).inter
    (closedGaps.inter ((isClosed_le continuous_const (F.cr.sub F.cs).abs).inter
      ((isClosed_le continuous_const (cp.comp (F.cz.prodMk F.cr))).inter
        (isClosed_le continuous_const (cp.comp (F.cz.prodMk F.cs))))))

theorem valid_marginSet (ht : 0 < τ) (hp : 0 < ρ) (hs : 0 < σ)
    {x : X} (hx : x ∈ F.marginSet K ρ σ) : F.Valid K x := by
  obtain ⟨anchor,⟨a,b,c,d⟩,sep,hr,hb⟩ := hx
  constructor
  · change second K (F.z x) - K.curve (F.l x).1 ∈ Submodule.span ℝ {(F.l x).2.val}
    rw [anchor,sub_self]
    exact Submodule.zero_mem _
  rintro ⟨_,_,red,blue⟩
  refine ⟨ht,hs.trans_le a,by linarith,by linarith,by linarith,?_,red,blue,
    lt_of_lt_of_le (by positivity) hr,lt_of_lt_of_le (by positivity) hb⟩
  intro he
  simp [he,not_le.mpr hs] at sep

end Family

abbrev Controls := (ℝ × ℝ) × Point × Point
abbrev Angles (τ : ℝ) :=
  (Base τ × Time × Time) × (Time × Time) × LineParam × Time
abbrev Inputs (τ : ℝ) := Angles τ × (ℝ × ℝ) × Controls

def allSplits (τ : ℝ) : Family τ (Inputs τ) where
  z x := x.1.1.1
  a x := x.1.1.2.1
  b x := x.1.1.2.2
  h x := x.1.2.1.1
  j x := x.1.2.1.2
  l x := x.1.2.2.1
  κ x := x.1.2.2.2
  r x := x.2.1.1
  s x := x.2.1.2
  p x := x.2.2.1.1
  μ x := x.2.2.1.2
  e x := x.2.2.2.1
  f x := x.2.2.2.2
  cz := continuous_fst.fst.fst
  ca := continuous_fst.fst.snd.fst
  cb := continuous_fst.fst.snd.snd
  ch := continuous_fst.snd.fst.fst
  cj := continuous_fst.snd.fst.snd
  cl := continuous_fst.snd.snd.fst
  cκ := continuous_fst.snd.snd.snd
  cr := continuous_snd.fst.fst
  cs := continuous_snd.fst.snd
  cp := continuous_snd.snd.fst.fst
  cμ := continuous_snd.snd.fst.snd
  ce := continuous_snd.snd.snd.fst
  cf := continuous_snd.snd.snd.snd

def box (K : Knot) (τ : ℝ) : Set (Inputs τ) :=
  univ ×ˢ ((Icc 0 (lastStation K) ×ˢ Icc 0 (lastStation K)) ×ˢ closedBall 0 1)

theorem compact_box (K : Knot) (τ : ℝ) : IsCompact (box K τ) := by
  letI : CompactSpace (sphere (0 : Space) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact isCompact_univ.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _))

/-- The cutoff and the smallness threshold work for every choice of both
gap widths and every pair of model errors in the specified bounds. -/
theorem uniform_split (K : Knot) (ht : 0 < τ) (hp : 0 < ρ) (hs : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
    ∀ (z : Base τ) (a b h j : Time) (l : LineParam) (κ : Time) (r s p μ : ℝ) (e f : Point),
      K.curve l.1 = second K z → Gaps z a b σ → σ ≤ |r-s| →
      r ∈ Icc 0 (lastStation K) → s ∈ Icc 0 (lastStation K) →
      ρ^2 / 2 ≤ progress (range K.curve) (secant K) z r →
      ρ^2 / 2 ≤ progress (range K.curve) (secant K) z s →
      |increase K l z.1 h| < ε → |increase K l (z.1.val+z.2.val) j| < ε →
      |p| < ε → |μ| < ε → ‖e‖ < ε → ‖f‖ < ε →
      let A := first K z
      let U := travel K (z,h)
      let W := second K z
      let Z := K.curve (z.1.val+z.2.val+j.val)
      let u := direction K z
      change δ η A U W Z u (1-κ.val) 1 r p μ e = travel K (z,a) →
      change δ η A U W Z u κ.val (-1) s p μ f = travel K (z,b) →
      h.val < a.val ∧ z.2.val + j.val < b.val ∧
      2*δ < ahead A U W u (1-κ.val) ∧ 2*δ < ahead A U W u κ.val ∧
      sample δ A U W Z (1-κ.val) 1 r p μ e = travel K (z,a) ∧
      sample δ A U W Z κ.val (-1) s p μ f = travel K (z,b) := by
  let F := allSplits τ
  have com := (compact_box K τ).inter_right (F.closed_marginSet K ht ρ σ)
  obtain ⟨δ,hd,all⟩ := F.remove_cutoffs K ht com
    (fun _ hx => F.valid_marginSet K ht hp hs hx.2)
  refine ⟨δ,hd,fun η hη => ?_⟩
  obtain ⟨ε,he,near⟩ := all η hη
  refine ⟨min 1 ε,lt_min one_pos he,?_⟩
  intro z a b h j l κ r s p μ e f anchor gaps sep hr hs' gr gs ga gw pp pm ee ff
  dsimp only
  intro red blue
  let x : Inputs τ := (((z,a,b),(h,j),l,κ),(r,s),(p,μ),e,f)
  have np : ‖p‖ < min 1 ε := by rwa [Real.norm_eq_abs]
  have nm : ‖μ‖ < min 1 ε := by rwa [Real.norm_eq_abs]
  have bounds : ‖((p,μ),e,f)‖ < min 1 ε :=
    max_lt (max_lt np nm) (max_lt ee ff)
  have unit : ((p,μ),e,f) ∈ closedBall (0 : Controls) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (lt_min_iff.mp bounds).1.le
  have hx : x ∈ box K τ ∩ F.marginSet K ρ σ :=
    ⟨⟨mem_univ _,⟨hr,hs'⟩,unit⟩,anchor,gaps,sep,gr,gs⟩
  have na : ‖increase K l z.1 h‖ < ε := by
    rw [Real.norm_eq_abs]
    exact (lt_min_iff.mp ga).2
  have nw : ‖increase K l (z.1.val+z.2.val) j‖ < ε := by
    rw [Real.norm_eq_abs]
    exact (lt_min_iff.mp gw).2
  have small : ‖F.controls K x‖ < ε :=
    max_lt (max_lt na nw) (lt_min_iff.mp bounds).2
  obtain ⟨good,eq⟩ := near x hx ⟨red,blue⟩ small
  exact ⟨good.1,good.2.1,(lt_min_iff.mp good.2.2.1).1,
    (lt_min_iff.mp good.2.2.1).2,eq false,eq true⟩

end
end Tame.Ray.Split
