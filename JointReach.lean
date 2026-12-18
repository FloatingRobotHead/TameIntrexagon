module

public import UniversalCone
public import PathPick
public import ConeChart
public import JointGrid

@[expose] public section

/-! Joint continuation through universal components. For a locally
constant assignment of a marked time and a field, glue both changes
before solving the ray problem. Work in the space of time and physical
frames, so that distinct lifts cannot receive conflicting assignments. -/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

abbrev Tests (R : ℕ → ConeTest K) :=
  Σ n : ℕ, {g : Scalar (R n).B // ∀ i, Continuous (g i)}

def targetSet (R : ℕ → ConeTest K) (A : ∀ n, (R n).Planes) (a : Tests R) : Set FourPoints :=
  (fun x : (R a.1).S => ((R a.1).base x).val) ''
    {x | (R a.1).accepts (A a.1) x ((R a.1).seen a.2.val x)}

theorem target_closed (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular)
    (A : ∀ n, (R n).Planes) (a : Tests R) : IsClosed (targetSet R A a) := by
  letI : CompactSpace (R a.1).S := isCompact_iff_compactSpace.mp (R a.1).compact
  exact (((R a.1).accepts_closed (reg a.1) (A a.1) a.2.val a.2.property).isCompact.image
    (R a.1).base_cont.subtype_val).isClosed

theorem target_field (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular)
    (A : ∀ n, (R n).Planes) (a : Tests R) :
    ∃ F : Field, (∀ i, Continuous (F i)) ∧
    ∀ D : ConeTest K, Chart D (R a.1) → ∀ (x : D.S) (e : ℕ → ℝ) (z : ℕ → TestPoint D.τ),
      (∀ j, 0 < e j) → Tendsto z atTop (𝓝 x.val) → (∀ j, z j ∈ D.shifted F (e j)) →
      (D.base x).val ∈ targetSet R A a := by
  obtain ⟨F,cF,agree⟩ := (R a.1).realize_field (A a.1) a.2.val a.2.property
  refine ⟨F,cF,?_⟩
  intro D chart x e z he tz hit
  let y : (R a.1).S := ⟨chart.f x.val,chart.original _ x.property⟩
  refine ⟨y,?_,chart.vertices_eq _ x.property⟩
  change (R a.1).accepts (A a.1) y ((R a.1).seen a.2.val y)
  rw [← agree y]
  exact (R a.1).cone_of_shifted F cF ((A a.1).eqn ((R a.1).base y))
    ((reg a.1).real _ y.property) ((reg a.1).interior _ y.property)
    ((A a.1).on y) ((A a.1).sparse y) he ((chart.cf.tendsto _).comp tz)
    (fun j => chart.moved F _ _ (hit j))

set_option maxHeartbeats 800000 in
theorem path_targets {G : Time → PairLevel} (cg : Continuous G) (resp : D.PathResponse G)
    (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular)
    (A : ∀ n, (R n).Planes) (t : ℕ → Time) (ht : ∀ n, (t n).val ∈ Ioo (0:ℝ) 1)
    (chart : ∀ n, Nonempty (Chart (D.atLevel (G (t n))) (R n))) :
    ∃ V : Set FourPoints, IsCompact V ∧ IsConnected V ∧
      (∀ v ∈ V, ∃ u, v ∈ (D.atLevel (G u)).B) ∧ ∀ n, (V ∩ (R n).winners (A n)).Nonempty := by
  classical
  let X := D.frames G
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (D.frames_compact cg)
  letI : Nonempty (Tests R) := ⟨0,fun _ _ => 0,fun _ => continuous_const⟩
  let T := fun a : Tests R => {x : X | x.val.2 ∈ targetSet R A a}
  have cl : ∀ a, IsClosed (T a) := fun a =>
    (target_closed R reg A a).preimage continuous_subtype_val.snd
  choose F cF key using target_field R reg A
  have force : Continuation.Unavoidable T := by
    intro tag _ fibers
    have lc : IsLocallyConstant tag := IsLocallyConstant.iff_isOpen_fiber.mpr (fun i => (fibers i).isOpen)
    obtain ⟨a,x,ha,e,z,he,tz,hit⟩ :=
      D.path_pick resp tag lc cg (fun a => t a.1) (fun a => ht a.1) F cF
    let q : X := ⟨(t a.1,vertices K D.w x.val.1),((D.atLevel (G (t a.1))).base x).property⟩
    refine ⟨q,?_⟩
    rw [show tag q = a from ha]
    exact key a _ (Classical.choice (chart a.1)) x e z he tz hit
  obtain ⟨x,all⟩ := (Continuation.unavoidable_iff T cl).mp force
  let π := fun q : X => q.val.2
  have cp : Continuous π := continuous_subtype_val.snd
  let V := π '' connectedComponent x
  have cv : IsCompact V := isClosed_connectedComponent.isCompact.image cp
  refine ⟨V,cv,isConnected_connectedComponent.image π cp.continuousOn,?_,?_⟩
  · rintro _ ⟨q,_,rfl⟩
    exact ⟨q.val.1,q.property⟩
  intro n
  obtain ⟨b,bv,hb⟩ := (R n).works_in _ ((R n).accepts_closed (reg n) (A n))
    (Subtype.val ⁻¹' V) (cv.isClosed.preimage continuous_subtype_val) (by
      intro g h
      obtain ⟨q,hq,z,hz,ez⟩ := all ⟨n,g,h⟩
      exact ⟨z,⟨q,hq,ez.symm⟩,hz⟩)
  exact ⟨b.val,bv,b,hb,rfl⟩

theorem joint_reach {lo H : ℝ} {T : ℕ → PairLevel}
    (cross : ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.Crosses G)
    (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular) (A : ∀ n, (R n).Planes)
    (chart : ∀ n, Nonempty (Chart (D.atLevel (T n)) (R n))) :
    JointReach K D.w lo H (fun l => (D.atLevel l).S) T (fun n => (R n).winners (A n)) := by
  intro G cg levels t ht r eq
  apply D.path_targets cg (D.path_response cg (cross G cg levels))
    (R ∘ r) (fun n => reg (r n)) (fun n => A (r n)) t ht
  intro n
  rw [eq n]
  exact chart (r n)

end
end Tame.Ray.Box.ConeTest
