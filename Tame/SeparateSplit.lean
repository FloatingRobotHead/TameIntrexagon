module

public import Tame.LongSeparate
public import Tame.CompactSplit

@[expose] public section

/-!
# Ordered splits without straight triples

At the zero level every split has separated triples. The bad tuples form
a closed set, so a single smallness threshold excludes them throughout a
compact family of counted records. This also treats long split intervals.
-/

namespace Tame.Ray.Split
open Tame.Model Set Metric
noncomputable section
variable {τ ρ σ : ℝ}

namespace Family
variable {X : Type*} [TopologicalSpace X] (K : Knot) (F : Family τ X)

/-- Actual vertices in traversal order, with no model correction. -/
def points (x : X) : Fin 6 → Space :=
  ![F.A K x,F.U K x,F.contact K false x,F.W K x,F.Z K x,F.contact K true x]

theorem cPoints : Continuous (F.points K) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact F.cA K
  · exact F.cU K
  · exact F.cContact K false
  · exact F.cW K
  · exact F.cZ K
  · exact F.cContact K true

theorem separated_zero (ht : 0 < τ) {δ η : ℝ} (hd : 0 < δ) {x : X}
    (val : F.Valid K x) (hits : x ∈ F.records K δ η) (zero : F.controls K x = 0) :
    SeparatedTriples K (F.points K x) := by
  simp only [controls,Prod.mk_eq_zero] at zero
  obtain ⟨⟨g,t⟩,⟨p,μ⟩,e,f⟩ := zero
  have err0 (i) : F.err i x = 0 := by cases i; exact e; exact f
  have par (i) := parallel ht (F.z x) (h := F.h x) val.1 g (F.k i x)
  have hit (i) : secant K (F.z x) (F.radius i x) = F.contact K i x := by
    have back : F.changedHit K δ η i x = secant K (F.z x) (F.radius i x) := by
      rw [changedHit,p,μ,err0]
      exact change_zero hd _ _ _ (direction_norm K ht (F.z x)) (par i)
    rw [← back]
    cases i
    · exact hits.1
    · exact hits.2
  have ex : x ∈ F.exactSet K := ⟨g,t,hit false,hit true⟩
  exact (val.2 ex).long_separate (h := F.h x) (j := F.j x) val.1 g t

theorem separated_cutoffs (ht : 0 < τ) {δ : ℝ} (hd : 0 < δ) (η : ℝ)
    {E : Set X} (com : IsCompact E) (valid : ∀ x ∈ E, F.Valid K x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ E, x ∈ F.records K δ η → ‖F.controls K x‖ < ε →
      SeparatedTriples K (F.points K x) := by
  let B := (E ∩ F.records K δ η) ∩ {x | SeparatedTriples K (F.points K x)}ᶜ
  have cb : IsCompact B := (com.inter_right (F.closed_records K ht hd η)).inter_right
    ((isOpen_separatedTriples K).preimage (F.cPoints K)).isClosed_compl
  have avoid : 0 ∉ F.controls K '' B := by
    rintro ⟨x,⟨⟨hx,h⟩,bad⟩,hz⟩
    exact bad (F.separated_zero K ht hd (valid x hx) h hz)
  obtain ⟨ε,he,near⟩ := Metric.isOpen_iff.mp
    (cb.image (F.cControls K)).isClosed.isOpen_compl 0 avoid
  refine ⟨ε,he,?_⟩
  intro x hx hits small
  by_contra bad
  exact near (show F.controls K x ∈ Metric.ball 0 ε by simpa using small)
      ⟨x,⟨⟨hx,hits⟩,bad⟩,rfl⟩

end Family

/-- All sufficiently small actual splits have the exact model equations,
the correct time order and the separation needed by the planar argument. -/
theorem uniform_separated_split (K : Knot) (ht : 0 < τ) (hp : 0 < ρ) (hs : 0 < σ) :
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
      sample δ A U W Z κ.val (-1) s p μ f = travel K (z,b) ∧
      SeparatedTriples K ![A,U,travel K (z,a),W,Z,travel K (z,b)] := by
  let F := allSplits τ
  have com := (compact_box K τ).inter_right (F.closed_marginSet K ht ρ σ)
  obtain ⟨δ,hd,all⟩ := F.remove_cutoffs K ht com
    (fun _ hx => F.valid_marginSet K ht hp hs hx.2)
  refine ⟨δ,hd,fun η hη => ?_⟩
  obtain ⟨ε₁,he₁,near⟩ := all η hη
  obtain ⟨ε₂,he₂,sepAll⟩ := F.separated_cutoffs K ht hd η com
    (fun _ hx => F.valid_marginSet K ht hp hs hx.2)
  let ε := min ε₁ ε₂
  have he : 0 < ε := lt_min he₁ he₂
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
  obtain ⟨good,eq⟩ := near x hx ⟨red,blue⟩ (lt_min_iff.mp small).1
  exact ⟨good.1,good.2.1,(lt_min_iff.mp good.2.2.1).1,
    (lt_min_iff.mp good.2.2.1).2,eq false,eq true,
    sepAll x hx ⟨red,blue⟩ (lt_min_iff.mp small).2⟩

end
end Tame.Ray.Split
