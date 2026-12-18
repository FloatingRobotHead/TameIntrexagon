module

public import ShapeLimit
public import JointReach

@[expose] public section

/-!
# Joint continuation when the model varies with the levels

On the space of time and physical frames, the glued scalar equation locks
each sufficiently late response to one marked time. This fixes the shape
and the error fields at the selected level before passing to its chart.
-/
namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section
variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

private theorem sweep_replace {F G : Field} {ε : ℝ} {z : TestPoint D.τ}
    (hz : z ∈ D.shifted F ε)
    (eq : ∀ i r, F i (vertices K D.w z.1,r) = G i (vertices K D.w z.1,r)) :
    z ∈ D.shifted G ε := by
  obtain ⟨lev,gap,sep,hr,hs,red,blue,prog⟩ := hz
  unfold moved at red blue
  rw [eq] at red blue
  exact ⟨lev,gap,sep,hr,hs,red,blue,prog⟩

theorem sweep_pick {L : Time → PairLevel} (resp : D.LimitMoves f L) {ι : Type*}
    (tag : ↥(D.sweep f L) → ι) (lc : IsLocallyConstant tag) (cl : Continuous L)
    (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → Field) (cf : ∀ a i, Continuous (F a i)) :
    ∃ (a : ι) (x : (D.vary f (L (t a))).S),
      tag ⟨(t a,vertices K D.w x.val.1), ((D.vary f (L (t a))).base x).property⟩ = a ∧
      ∃ (e : ℕ → ℝ) (z : ℕ → TestPoint D.τ), (∀ j, 0 < e j) ∧ Tendsto z atTop (𝓝 x.val) ∧
        ∀ j, z j ∈ (D.vary f (L (t a))).shifted (F a) (e j) := by
  obtain ⟨G,Q,cG,cQ,neg,pos,agree⟩ := glue_tags (D.sweep_compact f cl) tag lc t ht F cf
  obtain ⟨e,u,z,b,x,he,_,tu,tz,hz⟩ := resp G cG Q cQ neg pos
  let q : D.sweep f L := ⟨(b,vertices K D.w x.val.1), ((D.vary f (L b)).base x).property⟩
  have tq : Tendsto (fun j => (u j,vertices K D.w (z j).1)) atTop (𝓝 q.val) :=
    tu.prodMk_nhds (((vertices_continuous K D.w).tendsto x.val.1).comp tz.fst_nhds)
  have near := tq.eventually (agree q)
  generalize htag : tag q = a at near
  have locked : ∀ᶠ j in atTop, u j = t a ∧
      z j ∈ (D.vary f (L (t a))).shifted (F a) (e j) := by
    filter_upwards [near] with j hj
    have eq : u j = t a := Subtype.ext (sub_eq_zero.mp (hj.1.symm.trans (hz j).2))
    have hit : z j ∈ (D.vary f (L (u j))).shifted (F a) (e j) :=
      (D.vary f (L (u j))).sweep_replace (hz j).1 hj.2
    rw [eq] at hit
    exact ⟨eq,hit⟩
  have hb : b = t a := tendsto_nhds_unique tu
    (tendsto_const_nhds.congr' (locked.mono fun _ h => h.1.symm))
  subst b
  obtain ⟨N,hN⟩ := eventually_atTop.1 locked
  exact ⟨a,x,htag,fun j => e (j+N),fun j => z (j+N),fun j => he (j+N),
    tz.comp (tendsto_add_atTop_nat N),fun j => (hN (j+N) (Nat.le_add_left _ _)).2⟩


set_option maxHeartbeats 800000 in
theorem sweep_targets {G : Time → PairLevel} (cg : Continuous G) (resp : D.LimitMoves f G)
    (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular)
    (A : ∀ n, (R n).Planes) (t : ℕ → Time) (ht : ∀ n, (t n).val ∈ Ioo (0:ℝ) 1)
    (chart : ∀ n, Nonempty (Chart (D.vary f (G (t n))) (R n))) :
    ∃ V : Set FourPoints, IsCompact V ∧ IsConnected V ∧
      (∀ v ∈ V, ∃ u, v ∈ (D.vary f (G u)).B) ∧ ∀ n, (V ∩ (R n).winners (A n)).Nonempty := by
  classical
  let X := D.sweep f G
  letI : CompactSpace X := isCompact_iff_compactSpace.mp (D.sweep_compact f cg)
  letI : Nonempty (Tests R) := ⟨0,fun _ _ => 0,fun _ => continuous_const⟩
  let T := fun a : Tests R => {x : X | x.val.2 ∈ targetSet R A a}
  have cl : ∀ a, IsClosed (T a) := fun a =>
    (target_closed R reg A a).preimage continuous_subtype_val.snd
  choose F cF key using target_field R reg A
  have force : Continuation.Unavoidable T := by
    intro tag _ fibers
    have lc : IsLocallyConstant tag := IsLocallyConstant.iff_isOpen_fiber.mpr (fun i => (fibers i).isOpen)
    obtain ⟨a,x,ha,e,z,he,tz,hit⟩ :=
      D.sweep_pick f resp tag lc cg (fun a => t a.1) (fun a => ht a.1) F cF
    let q : X := ⟨(t a.1,vertices K D.w x.val.1),((D.vary f (G (t a.1))).base x).property⟩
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

theorem shape_reach {lo H : ℝ} {T : ℕ → PairLevel}
    (cross : ∀ G : Time → PairLevel, Continuous G → (∀ u i, G u i ∈ Icc lo H) → D.Moves f G)
    (R : ℕ → ConeTest K) (reg : ∀ n, (R n).Regular) (A : ∀ n, (R n).Planes)
    (chart : ∀ n, Nonempty (Chart (D.vary f (T n)) (R n))) :
    JointReach K D.w lo H (fun l => (D.vary f l).S) T (fun n => (R n).winners (A n)) := by
  intro G cg levels t ht r eq
  apply D.sweep_targets f cg (D.limit_moves f cg (cross G cg levels))
    (R ∘ r) (fun n => reg (r n)) (fun n => A (r n)) t ht
  intro n
  rw [eq n]
  exact chart (r n)

end
end Tame.Ray.Box.ConeTest
