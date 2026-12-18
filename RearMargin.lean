module

public import RowBounds

@[expose] public section

/-! A uniform gap from the rear tip to the blue hit. At zero controls a
counted hit cannot be the tip of an arc in a line. Compactness excludes
simultaneously small controls and small time gaps. -/
namespace Tame.Ray.Split
open Tame.Model Set Metric Box
noncomputable section

namespace Family
variable {τ : ℝ} {X : Type*} [TopologicalSpace X] (K : Knot) (F : Family τ X)

def blueGap (x : X) := (F.b x).val - ((F.z x).2.val + (F.j x).val)

theorem blueGap_pos (ht : 0 < τ) {δ η : ℝ} (hd : 0 < δ) {x : X}
    (val : F.Valid K x) (hits : x ∈ F.records K δ η) (zero : F.controls K x = 0) :
    0 < F.blueGap x := by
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
  exact sub_pos.mpr ((val.2 ex).split_order g t).2

theorem blueGap_margin (ht : 0 < τ) {δ : ℝ} (hd : 0 < δ) (η : ℝ)
    {E : Set X} (com : IsCompact E) (valid : ∀ x ∈ E, F.Valid K x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ E, x ∈ F.records K δ η → ‖F.controls K x‖ < ε →
      ε ≤ |F.blueGap x| := by
  have cx : Continuous (fun x => (F.controls K x,F.blueGap x)) :=
    (F.cControls K).prodMk (F.cb.subtype_val.sub (F.cz.snd.subtype_val.add F.cj.subtype_val))
  have cb := (com.inter_right (F.closed_records K ht hd η)).image cx
  have avoid : (0 : _ × ℝ) ∉ (fun x => (F.controls K x,F.blueGap x)) '' (E ∩ F.records K δ η) := by
    rintro ⟨x,⟨hx,h⟩,hz⟩
    rw [Prod.mk_eq_zero] at hz
    exact (F.blueGap_pos K ht hd (valid _ hx) h hz.1).ne' hz.2
  obtain ⟨ε,he,near⟩ := Metric.isOpen_iff.mp cb.isClosed.isOpen_compl 0 avoid
  refine ⟨ε,he,fun x hx hits small => le_of_not_gt fun bad => ?_⟩
  have sub : ‖(F.controls K x,F.blueGap x)‖ < ε :=
    max_lt small (by rwa [Real.norm_eq_abs])
  exact near (show (F.controls K x,F.blueGap x) ∈ Metric.ball 0 ε by simpa using sub)
    ⟨x,⟨hx,hits⟩,rfl⟩

end Family

def LateBlue (K : Knot) (τ ρ σ c η ε : ℝ) : Prop :=
  ∀ x ∈ box K τ ∩ (allSplits τ).marginSet K ρ σ,
    x ∈ (allSplits τ).records K c η → ‖(allSplits τ).controls K x‖ < ε →
      ε ≤ |(allSplits τ).blueGap x|

theorem lateBlue {K : Knot} {τ ρ σ c : ℝ} (ht : 0 < τ) (hp : 0 < ρ)
    (hs : 0 < σ) (hc : 0 < c) (η : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ LateBlue K τ ρ σ c η ε :=
  (allSplits τ).blueGap_margin K ht hc η
    ((compact_box K τ).inter_right ((allSplits τ).closed_marginSet K ht ρ σ))
    (fun _ hx => (allSplits τ).valid_marginSet K ht hp hs hx.2)

set_option maxHeartbeats 800000 in
theorem LateBlue.applies {K : Knot} {ε : ℝ} (D : ConeTest K)
    (late : LateBlue K D.τ D.ρ D.σ D.c D.η ε) (one : ε ≤ 1)
    (lev : ∀ i, D.level i ∈ Ioc 0 (ε/2)) (bc : ∀ i x, D.C i x ∈ Icc (3/4 : ℝ) (5/4))
    (pp : |D.p| < ε) (pm : |D.μ| < ε)
    (err : ∀ i x, ∀ r ∈ Icc 0 (lastStation K), ‖D.E i x r‖ < ε) (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    ε ≤ |t 5 - t 4| := by
  rcases z with ⟨⟨x,a,b,r,s⟩,levels,gaps,sep,hr,hs',red,blue,gr,gs⟩
  let h := offset D.hw D.hs x false
  let j := offset D.hw D.hs x true
  let u : Inputs D.τ := (((x.1,a,b),(h,j),wz K D.hw D.hs x,D.κ),(r,s),
    (D.p,D.μ),D.E false x r,D.E true x s)
  have bounds (i : Bool) : ‖growth K D.hw D.hs x i‖ < ε := by
    rw [Real.norm_eq_abs]
    exact small_increase (levels i) (bc i x) (lev i).1 (lev i).2
  have small : ‖((D.p,D.μ),D.E false x r,D.E true x s)‖ < ε :=
    max_lt (max_lt (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs]))
      (max_lt (err _ _ _ hr) (err _ _ _ hs'))
  have unit : ((D.p,D.μ),D.E false x r,D.E true x s) ∈ closedBall (0 : Controls) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact small.le.trans one
  have hu : u ∈ box K D.τ ∩ (allSplits D.τ).marginSet K D.ρ D.σ :=
    ⟨⟨mem_univ _,⟨hr,hs'⟩,unit⟩,anchor_wz K D.hw D.hs x,gaps,sep,gr,gs⟩
  have small' : ‖(allSplits D.τ).controls K u‖ < ε :=
    max_lt (max_lt (bounds false) (bounds true)) small
  have result := late u hu ⟨red,blue⟩ small'
  change ε ≤ |x.1.1.val + b.val - (x.1.1.val + x.1.2.val + j.val)|
  rw [add_assoc,add_sub_add_left_eq_sub]
  exact result

end
end Tame.Ray.Split

namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem blue_margin : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m in atTop, ∀ n, ∀ᶠ k in atTop,
    ∀ z : (A.test m n k).S, ε ≤ |A.clock6 z 5 - A.clock6 z 4| := by
  obtain ⟨δ,hd,late⟩ := lateBlue (K := K) (A.R 0).ht A.control.pos.2.2.1 A.control.pos.2.1
    (A.R 0).hc (A.R 0).η
  let ε := min 1 δ
  have he : 0 < ε := lt_min one_pos hd
  have blue : LateBlue K (A.R 0).τ (A.R 0).ρ (A.R 0).σ (A.R 0).c (A.R 0).η ε := by
    intro x hx h small
    exact (min_le_right _ _).trans (late x hx h (small.trans_le (min_le_right _ _)))
  refine ⟨ε,he,?_⟩
  filter_upwards [A.p_zero.eventually_lt_const he,
    (rate_tendsto A.H).eventually_lt_const (half_pos he)] with m hm rear
  intro n
  filter_upwards [A.errors_zero m n he,
    (pair_rate_tendsto A.H n).eventually_lt_const (half_pos he)] with k err front
  let D := A.test m n k
  have same : LateBlue K D.τ D.ρ D.σ D.c D.η ε := by
    obtain ⟨ht,hs,hp,hc,hη⟩ := A.control.common (cell m n k)
    unfold D test
    rw [ht,hs,hp,hc,hη]
    exact blue
  have lev : ∀ i, D.level i ∈ Ioc 0 (ε/2) := by
    intro i
    unfold D test
    rw [A.control.levels]
    refine ⟨(array_inside A.pos _ _).1,?_⟩
    cases i
    · simpa only [tripleLevels_first] using front.le
    · simpa only [tripleLevels_second] using rear.le
  obtain ⟨hp,hm',_⟩ := A.params m n k
  obtain ⟨p0,_,μ0,μp,_⟩ := A.sizes m n
  have pp : |D.p| < ε := by rw [show D.p = _ from hp, abs_of_pos p0]; exact hm
  have pm : |D.μ| < ε := by
    rw [show D.μ = _ from hm', abs_of_pos μ0]
    linarith only [hm,μp,μ0]
  exact fun z => same.applies D (min_le_left _ _) lev (A.control.marked _).bc pp pm err z

end
end Tame.Ray.Box.ScaleArray
