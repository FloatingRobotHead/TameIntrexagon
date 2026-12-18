module

public import HitTargets
public import ArrayContact

@[expose] public section

/-!
# A quadrisecant through the selected contact

The two limits keep both the contact and which station is nearer. The
inner limit uses the positive gap of the original records. The outer
limit uses the separation of the two limiting affine factors.
-/
namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

/-- The cyclic order is E,Q,F,T. On the line the first two points are
E,F and the third is the prescribed point Y. -/
def PinnedQuadrisecant (K : Knot) (P I J : Set Space) (rev : Bool) (Y : Space) : Prop :=
  ∃ (e q f g : ℝ) (u v : ℝ),
    e < q ∧ q < f ∧ f < g ∧ g < e+1 ∧
    1 < u ∧ 1 < v ∧ u ≠ v ∧
    K.curve q = K.curve e + u • (K.curve f - K.curve e) ∧
    K.curve g = K.curve e + v • (K.curve f - K.curve e) ∧
    K.curve e ∈ I ∧ K.curve f ∈ J ∧
    K.curve e ∈ P ∧ K.curve q ∈ P ∧ K.curve f ∈ P ∧ K.curve g ∈ P ∧
    (K.curve e ∈ K.activeImage P ∨ K.curve q ∈ K.activeImage P ∨
      K.curve f ∈ K.activeImage P ∨ K.curve g ∈ K.activeImage P) ∧
    K.curve (if rev then g else q) = Y ∧ (if rev then v < u else u < v)

namespace ScaleArray
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)
    (E : PlaneEquation A.P) (rev : Bool) (Y : Space)

theorem contact_cluster (m n : ℕ) (u : ℝ)
    (pin : ∀ᶠ k in atTop, ∃ (z : (A.test m n k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev u i j z) :
    ∃ c : A.Cluster m n E (if rev then 1 else u) (if rev then u else 1),
      K.curve (c.t (if rev then 5 else 2)) = Y ∧ c.StationOrder rev := by
  let a : ℝ := if rev then 1 else u
  let b : ℝ := if rev then u else 1
  let good (k : ℕ) (z : (A.test m n k).S) : Prop :=
    A.hitPoint rev z = Y ∧ A.mark z rev + (A.R 0).σ ≤ A.mark z (!rev)
  by_contra fail
  have avoid : ∀ᶠ k in atTop, ∀ (i j : Fin 6) (z : (A.test m n k).S),
      A.Signed E a b i j z → ¬ good k z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    apply A.signed_tail m n E i j a b (fun k z => ¬ good k z)
    intro c _ _
    by_contra failGood
    have often : ∃ᶠ k in atTop, good (c.φ k) (c.z (c.φ k)) := failGood
    have near : c.r rev + (A.R 0).σ ≤ c.r (!rev) :=
      le_of_tendsto_of_tendsto_of_frequently ((c.cr rev).add_const _) (c.cr (!rev))
        (often.mono fun _ h => h.2)
    refine fail ⟨c,?_,c.station_order_iff.mpr ((lt_add_of_pos_right _ A.control.pos.2.1).trans_le near)⟩
    have conv := (K.continuous.tendsto _).comp (c.time_limit (if rev then 5 else 2))
    exact (isClosed_singleton (x := Y)).mem_of_frequently_of_tendsto
      (often.mono fun _ h => h.1) conv
  obtain ⟨k,⟨z,i,j,eq,h⟩,bad⟩ := (pin.and avoid).exists
  exact bad i j z h.1 ⟨eq,h.2.1⟩

theorem pinned_cluster (m n : ℕ)
    (pin : ∀ᶠ k in atTop, ∃ (z : (A.test m n k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev (-1) i j z) :
    ∃ c : A.Cluster m n E (if rev then 1 else -1) (-(if rev then 1 else -1)),
      K.curve (c.t (if rev then 5 else 2)) = Y ∧ c.StationOrder rev := by
  have eq : -(if rev then (1 : ℝ) else -1) = (if rev then -1 else 1) := by
    cases rev <;> norm_num
  rw [eq]
  exact A.contact_cluster E rev Y m n (-1) pin

theorem pinned_clusters
    (pin : ∀ᶠ m in atTop, ∀ᶠ k in atTop, ∃ (z : (A.test m 0 k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev (-1) i j z) :
    ∃ c : ∀ m, A.Cluster m 0 E (if rev then 1 else -1) (-(if rev then 1 else -1)),
      ∀ᶠ m in atTop, K.curve ((c m).t (if rev then 5 else 2)) = Y ∧ (c m).StationOrder rev := by
  let row (m : ℕ) := ∀ᶠ k in atTop, ∃ (z : (A.test m 0 k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev (-1) i j z
  have pick (m : ℕ) : ∃ c : A.Cluster m 0 E (if rev then 1 else -1) (-(if rev then 1 else -1)),
      row m → K.curve (c.t (if rev then 5 else 2)) = Y ∧ c.StationOrder rev := by
    by_cases h : row m
    · obtain ⟨c,hc⟩ := A.pinned_cluster E rev Y m 0 h
      exact ⟨c,fun _ => hc⟩
    obtain ⟨c⟩ := A.cluster m 0 E (if rev then 1 else -1) (by split <;> norm_num)
    exact ⟨c,fun hm => (h hm).elim⟩
  choose c hc using pick
  exact ⟨c,pin.mono fun m h => hc m h⟩

theorem quadrisecant_of_clusters {a : ℝ} {b : ℕ → ℝ}
    (c : ∀ m, A.Cluster m 0 E a (b m))
    (hc : ∀ᶠ m in atTop, K.curve ((c m).t (if rev then 5 else 2)) = Y ∧ (c m).StationOrder rev) :
    PinnedQuadrisecant K A.P A.I A.J rev Y := by
  obtain ⟨φ,mono,t,u,v,ht,hu,hv,pu,pv,ne⟩ := A.array_limits c
  have keep := mono.tendsto_atTop.eventually hc
  have point : K.curve (t (if rev then 5 else 2)) = Y := by
    have conv := (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp ht (if rev then 5 else 2))
    exact (isClosed_singleton (x := Y)).mem_of_tendsto conv (keep.mono fun _ h => h.1)
  have cmp : if rev then v < u else u < v := by
    cases rev
    · exact (le_of_tendsto_of_tendsto hu hv (keep.mono fun _ h => LT.lt.le h.2)).lt_of_ne ne
    · exact (le_of_tendsto_of_tendsto hv hu (keep.mono fun _ h => LT.lt.le h.2)).lt_of_ne ne.symm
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
    pu,pv,ne,red,blue,e,f,on 0,on 2,on 3,on 5,act,by cases rev <;> exact point,cmp⟩

theorem pinned_quadrisecant
    (pin : ∀ᶠ m in atTop, ∀ᶠ k in atTop, ∃ (z : (A.test m 0 k).S) (i j : Fin 6),
      A.hitPoint rev z = Y ∧ A.LateRecord E rev (-1) i j z) :
    PinnedQuadrisecant K A.P A.I A.J rev Y := by
  obtain ⟨c,hc⟩ := A.pinned_clusters E rev Y pin
  exact A.quadrisecant_of_clusters E rev Y c hc

end ScaleArray
end
end Tame.Ray.Box
