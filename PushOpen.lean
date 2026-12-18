module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Moving a finite set into an open target

An arbitrarily small displacement of a point in a ball is realized by
a homeomorphism supported there. Along a path to the target, the ability
to reach the target is locally constant, even if a closed subset of
the target must remain fixed. Apply this with the previously moved points.
-/
namespace Tame
open Set Topology Metric Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
private theorem perturb {u : E → E} {k : ℝ≥0} (hk : k < 1) (lip : LipschitzWith k u) :
    ∃ h : E ≃ₜ E, ∀ x, h x = x + u x := by
  let f (y x : E) := y - u x
  have c (y : E) : ContractingWith k (f y) := by
    refine ⟨hk,LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    dsimp only [f]
    rw [dist_sub_left]
    exact lip.dist_le_mul x z
  let g (y : E) := (c y).fixedPoint (f y)
  have e (y) : f y (g y) = g y := (c y).fixedPoint_isFixedPt
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ct : Continuous (fun z => dist (g y) (f z (g y)) / (1-(k:ℝ))) :=
      (continuous_const.dist (continuous_id.sub continuous_const)).div_const _
    have lt : dist (g y) (f y (g y)) / (1-(k:ℝ)) < ε := by simpa [e] using hε
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds lt)] with z hz
    rw [dist_comm]
    exact ((c z).dist_fixedPoint_le _).trans_lt hz
  have left (x) : g (x + u x) = x := by
    exact ((c _).fixedPoint_unique (show Function.IsFixedPt (f (x + u x)) x from
      add_sub_cancel_right _ _)).symm
  have right (y) : g y + u (g y) = y := (sub_eq_iff_eq_add.mp (e y)).symm
  exact ⟨⟨⟨fun x => x + u x,g,left,right⟩,continuous_id.add lip.continuous,cg⟩, fun _ => rfl⟩

private theorem local_move {K : Set E} (cl : IsClosed K) {x : E} (hx : x ∉ K) :
    ∀ᶠ y in 𝓝 x, ∃ h : E ≃ₜ E, EqOn h id K ∧ h x = y := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds hx)
  filter_upwards [ball_mem_nhds x hr] with y hy
  let w := r⁻¹ • (y - x)
  have small : ‖w‖₊ < 1 := by
    change ‖w‖ < 1
    rw [show w = r⁻¹ • (y-x) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_lt_iff₀ hr,mul_one,←dist_eq_norm]
    exact hy
  let d z := max (r - dist z x) 0
  have ld : LipschitzWith 1 d := by
    have l : LipschitzWith 1 (fun z => r - dist z x) := by
      apply LipschitzWith.of_dist_le_mul
      intro z t
      rw [dist_sub_left]
      exact (LipschitzWith.dist_left x).dist_le_mul z t
    exact l.max_const 0
  have l : LipschitzWith ‖w‖₊ (fun z => d z • w) := by
    apply LipschitzWith.of_dist_le_mul
    intro z t
    rw [dist_eq_norm,←sub_smul,norm_smul,←dist_eq_norm,mul_comm,coe_nnnorm]
    exact mul_le_mul_of_nonneg_left (by simpa using ld.dist_le_mul z t) (norm_nonneg _)
  obtain ⟨h,eh⟩ := perturb small l
  refine ⟨h,?_,?_⟩
  · intro z hz
    have le : r ≤ dist z x := le_of_not_gt fun lt => sub lt hz
    simp [eh,d,max_eq_right (sub_nonpos.mpr le)]
  rw [eh,show d x = r from by simp [d,hr.le]]
  simp [w,smul_inv_smul₀ hr.ne']

theorem push_to_open {K P U : Set E} (cl : IsClosed K) (cp : IsClosed P) (ou : IsOpen U)
    (sub : P ⊆ U) {x y : E} (path : JoinedIn Kᶜ x y) (hy : y ∈ U) :
    ∃ h : E ≃ₜ E, EqOn h id (K ∪ P) ∧ h x ∈ U := by
  let Q (z : E) := ∃ h : E ≃ₜ E, EqOn h id (K ∪ P) ∧ h z ∈ U
  have imm {z} (hz : z ∈ U) : Q z := ⟨Homeomorph.refl _, fun _ _ => rfl, hz⟩
  have step {z w} (g : E ≃ₜ E) (eg : EqOn g id (K ∪ P)) (gw : g z = w) :
      Q w → Q z := by
    rintro ⟨h,eh,hh⟩
    refine ⟨g.trans h,fun t ht => ?_,?_⟩
    · rw [Homeomorph.trans_apply,eg ht,id_eq]
      exact eh ht
    rwa [Homeomorph.trans_apply,gw]
  have local_iff (z : E) (hz : z ∉ K) : ∀ᶠ w in 𝓝 z, Q z ↔ Q w := by
    by_cases mem : z ∈ U
    · exact (ou.eventually_mem mem).mono fun w hw => iff_of_true (imm mem) (imm hw)
    filter_upwards [local_move (cl.union cp) (x := z)
      (fun h => Or.elim h hz (fun p => mem (sub p)))] with w hw
    obtain ⟨g,eg,gw⟩ := hw
    exact ⟨step g.symm (fun t ht => g.symm_apply_eq.mpr (eg ht).symm)
        (g.symm_apply_eq.mpr gw.symm),step g eg gw⟩
  obtain ⟨p,hp⟩ := path
  have e : Q (p 0) ↔ Q (p 1) :=
    PreconnectedSpace.induction₂' (fun s t => Q (p s) ↔ Q (p t))
      (fun s => ((p.continuous.tendsto s).eventually (local_iff (p s) (hp s))).mono
        (fun _ h => ⟨h,h.symm⟩)) ⟨fun _ _ _ h k => h.trans k⟩ 0 1
  rw [p.source,p.target] at e
  exact e.mpr (imm hy)

theorem push_finite_to_open {K U : Set E} (cl : IsClosed K) (ou : IsOpen U)
    (meets : ∀ x ∉ K, ∃ y ∈ U, JoinedIn Kᶜ x y)
    {Z : Set E} (hz : Z.Finite) (dis : Disjoint Z K) :
    ∃ h : E ≃ₜ E, EqOn h id K ∧ ∀ z ∈ Z, h z ∈ U := by
  induction Z, hz using Set.Finite.induction_on with
  | empty => exact ⟨Homeomorph.refl _,fun _ _ => rfl,by simp⟩
  | @insert x Z _ fin ih =>
    obtain ⟨g,eg,hg⟩ := ih (dis.mono_left (subset_insert _ _))
    have out : g x ∉ K := by
      intro h
      have e : g x = x := g.injective (eg h)
      exact disjoint_left.mp dis (mem_insert _ _) (e ▸ h)
    obtain ⟨y,hy,path⟩ := meets _ out
    obtain ⟨h,eh,hh⟩ := push_to_open cl (fin.image g).isClosed ou (image_subset_iff.mpr hg)
      path hy
    refine ⟨g.trans h,fun t ht => ?_,?_⟩
    · rw [Homeomorph.trans_apply,eg ht,id_eq]
      exact eh (.inl ht)
    rintro z (rfl|hz)
    · exact hh
    rw [Homeomorph.trans_apply,eh (.inr (mem_image_of_mem _ hz)),id_eq]
    exact hg _ hz

end Tame
