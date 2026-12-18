module

public import ArrayEnds
public import ArrayLimits
public import ArrayRays

@[expose] public section

/-!
# An alternating quadrisecant in the pinned plane

Keep the middle index fixed and let the outer index go to infinity.
The limits of the two station factors are distinct and both exceed one.
The time gaps separate the first three points and the period seam.
The second ray identity then separates the last two times.

The first two spatial points belong to nontrivial connected components
of the planar section. At least one of the four points belongs to its
relative boundary on the curve.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

def BoundaryContact (K : Knot) (P : Set Space) (t : Fin 6 → ℝ) : Prop :=
  K.curve (t 0) ∈ K.activeImage P ∨ K.curve (t 2) ∈ K.activeImage P ∨
    K.curve (t 3) ∈ K.activeImage P ∨ K.curve (t 5) ∈ K.activeImage P

theorem boundary_closed (K : Knot) (P : Set Space) :
    IsClosed {t | BoundaryContact K P t} := by
  have h (i : Fin 6) : IsClosed {t : Fin 6 → ℝ | K.curve (t i) ∈ K.activeImage P} :=
    (K.activeImage_compact P).isClosed.preimage (K.continuous.comp (continuous_apply i))
  exact (h 0).union ((h 2).union ((h 3).union (h 5)))

/-- In cyclic order the points are E,Q,F,T. Along the line the order is
E,F,Q,T or E,F,T,Q. Both orders alternate, up to reversing traversal. -/
def SectionQuadrisecant (K : Knot) (P I J : Set Space) : Prop :=
  ∃ (e q f g : ℝ) (u v : ℝ),
    e < q ∧ q < f ∧ f < g ∧ g < e+1 ∧
    1 < u ∧ 1 < v ∧ u ≠ v ∧
    K.curve q = K.curve e + u • (K.curve f - K.curve e) ∧
    K.curve g = K.curve e + v • (K.curve f - K.curve e) ∧
    K.curve e ∈ I ∧ K.curve f ∈ J ∧
    K.curve e ∈ P ∧ K.curve q ∈ P ∧ K.curve f ∈ P ∧ K.curve g ∈ P ∧
    (K.curve e ∈ K.activeImage P ∨ K.curve q ∈ K.activeImage P ∨
      K.curve f ∈ K.activeImage P ∨ K.curve g ∈ K.activeImage P)

def PlanarQuadrisecant (K : Knot) : Prop :=
  ∃ P I J : Set Space, SpannedByArcs K P ∧ SectionInterval K P I ∧
    SectionInterval K P J ∧ SectionQuadrisecant K P I J

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}

theorem Cluster.boundary_contact {m n : ℕ} {E : PlaneEquation A.P} {a b : ℝ}
    (c : A.Cluster m n E a b) : BoundaryContact K A.P c.t := by
  obtain ⟨ij,si,sj⟩ := c.limiting_signs
  have pick : ∃ i : Fin 6, i ≠ 2 ∧ K.curve (c.t (modelToCyclic i)) ∈ K.activeImage A.P := by
    by_cases h : c.i = 2
    · exact ⟨c.j,fun hj => ij.ne (h.trans hj.symm),
        side_active (listed_closed A.pin.listed) E (c.on_plane _) sj⟩
    exact ⟨c.i,h,side_active (listed_closed A.pin.listed) E (c.on_plane _) si⟩
  obtain ⟨i,hi,act⟩ := pick
  unfold BoundaryContact
  fin_cases i <;> simp [modelToCyclic,c.collapse] at act hi <;> tauto

theorem section_quadrisecant (A : ScaleArray K L) : SectionQuadrisecant K A.P A.I A.J := by
  obtain ⟨E⟩ := plane_equation (K := K) ⟨A.P,A.pin.listed⟩
  let c (m : ℕ) := Classical.choice (A.cluster m 0 E 1 one_ne_zero)
  obtain ⟨φ,mono,t,u,v,ht,hu,hv,pu,pv,ne⟩ := A.array_limits c
  obtain ⟨red,blue⟩ := A.limit_rays c mono ht hu hv
  have ct := tendsto_pi_nhds.mp ht
  have pt (i) := (K.continuous.tendsto _).comp (ct i)
  have on (i) : K.curve (t i) ∈ A.P :=
    (listed_closed A.pin.listed).mem_of_tendsto (pt i)
      (Eventually.of_forall fun j => (c (φ j)).on_plane i)
  have e : K.curve (t 0) ∈ A.I := A.left_closed.mem_of_tendsto (pt 0)
    (Eventually.of_forall fun j => (c (φ j)).left_end)
  have f : K.curve (t 3) ∈ A.J := A.right_closed.mem_of_tendsto (pt 3)
    (Eventually.of_forall fun j => (c (φ j)).right_end)
  have act : BoundaryContact K A.P t := (boundary_closed K A.P).mem_of_tendsto ht
    (Eventually.of_forall fun j => (c (φ j)).boundary_contact)
  have pos := A.control.pos.2.1
  have a := ge_of_tendsto' ((ct 2).sub (ct 0)) (fun j => (c (φ j)).gap_bounds.1)
  have b := ge_of_tendsto' ((ct 3).sub (ct 2)) (fun j => (c (φ j)).gap_bounds.2.1)
  have d := ge_of_tendsto' (((ct 0).add tendsto_const_nhds).sub (ct 5))
    (fun j => (c (φ j)).gap_bounds.2.2)
  have w := le_of_tendsto_of_tendsto' (ct 3) (ct 5)
    (fun j => (c (φ j)).order.2.2.1.le.trans (c (φ j)).order.2.2.2.1)
  have sep : K.curve (t 0) ≠ K.curve (t 3) :=
    knot_distinct K (by linarith) (by linarith)
  have diff : t 3 ≠ t 5 := by
    intro eq
    rw [← eq] at blue
    have bad : (v-1) • (K.curve (t 3) - K.curve (t 0)) = 0 := by
      rw [sub_smul,one_smul,sub_eq_zero]
      exact (eq_sub_iff_add_eq'.mpr blue.symm)
    exact (smul_ne_zero (sub_ne_zero.mpr pv.ne') (sub_ne_zero.mpr sep.symm)) bad
  exact ⟨t 0,t 2,t 3,t 5,u,v,by linarith,by linarith,w.lt_of_ne diff,by linarith,
    pu,pv,ne,red,blue,e,f,on 0,on 2,on 3,on 5,act⟩

theorem planar_quadrisecant (A : ScaleArray K L) : PlanarQuadrisecant K :=
  ⟨A.P,A.I,A.J,A.pin.span,A.pin.left,A.pin.right,A.section_quadrisecant⟩

end ScaleArray
end
end Tame.Ray.Box
