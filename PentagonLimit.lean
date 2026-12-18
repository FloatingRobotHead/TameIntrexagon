module

public import RearMargin

@[expose] public section

/-!
# The six times at a row limit

The first frame gap closes and the rear gap stays positive. The uniform
gaps in the ray problem preserve the strict inequalities involving the
two hits and the anchors. A separate compactness bound below separates the last hit from the rear tip.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem time_limit (i : Fin 6) :
    Tendsto (fun k => A.clock6 (c.z (c.φ k)) i) atTop (𝓝 (c.t i)) :=
  tendsto_pi_nhds.mp c.ct i

private theorem frame_gap (i : Bool) :
    c.t (if i then 4 else 1) - c.t (if i then 3 else 0) = (c.x.2 i).val := by
  have cv : Continuous (fun y : FrameBase (A.R 0).τ => (y.2 i).val) :=
    ((continuous_apply i).comp continuous_snd).subtype_val
  apply tendsto_nhds_unique ((c.time_limit _).sub (c.time_limit _))
  apply ((cv.tendsto c.x).comp c.cx).congr'
  apply Eventually.of_forall
  intro k
  simp only [Function.comp_apply,atZero_gap]
  cases i <;> exact (add_sub_cancel_left _ _).symm

theorem collapse : c.t 1 = c.t 0 :=
  sub_eq_zero.mp ((c.frame_gap false).trans c.front)

theorem rear_gap : c.t 4 - c.t 3 = (c.x.2 true).val :=
  c.frame_gap true

theorem on_plane (j : Fin 6) : K.curve (c.t j) ∈ A.P := by
  apply (listed_closed A.pin.listed).mem_of_tendsto
    ((K.continuous.tendsto _).comp (c.time_limit j))
  exact Eventually.of_forall fun k =>
    ((A.pin.universal (cell m n (c.φ k)) E).1 (c.z (c.φ k)) (c.signed k).1).1 j

private theorem gaps {D : ConeTest K} (reg : D.Regular) (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    D.σ ≤ t 2 - t 0 ∧ D.σ ≤ t 3 - t 2 ∧ D.σ ≤ t 0 + 1 - t 5 ∧ t 4 ≤ t 5 := by
  have r := reg.real _ z.property
  obtain ⟨h₁,h₂,_,h₄⟩ := r.gaps
  refine ⟨?_,?_,?_,(r.fit.order (show (4 : Fin 6) < 5 by decide)).le⟩ <;>
    dsimp [timesOf,orderedTimes,six] <;> linarith

theorem order :
    c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧
      c.t 4 ≤ c.t 5 ∧ c.t 5 < c.t 0 + 1 := by
  have g (k : ℕ) :
      let t := A.clock6 (c.z (c.φ k))
      (A.R 0).σ ≤ t 2 - t 0 ∧ (A.R 0).σ ≤ t 3 - t 2 ∧
        (A.R 0).σ ≤ t 0 + 1 - t 5 ∧ t 4 ≤ t 5 := by
    rw [← (A.control.common (cell m n (c.φ k))).2.1]
    exact gaps (A.control.marked _).reg (c.z (c.φ k))
  have hs := A.control.pos.2.1
  refine ⟨sub_pos.mp (hs.trans_le ?_),sub_pos.mp (hs.trans_le ?_),
    sub_pos.mp (c.rear_gap.symm ▸ c.rear.1),?_,sub_pos.mp (hs.trans_le ?_)⟩
  · exact ge_of_tendsto' ((c.time_limit 2).sub (c.time_limit 0)) fun k => (g k).1
  · exact ge_of_tendsto' ((c.time_limit 3).sub (c.time_limit 2)) fun k => (g k).2.1
  · exact le_of_tendsto_of_tendsto' (c.time_limit 4) (c.time_limit 5) fun k => (g k).2.2.2
  · exact ge_of_tendsto' (((c.time_limit 0).add tendsto_const_nhds).sub (c.time_limit 5))
      fun k => (g k).2.2.1

end
end Tame.Ray.Box.ScaleArray.Cluster

/-!
# Position of the collapsed front point relative to the rear chord

The limiting rear line contains the two rear vertices. If it also
contains the front point, all four frame vertices lie on that line,
so the boundary condition applies.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem frame_points (j : Fin 4) : vertices K 0 c.x j = K.curve (c.t (frameIndex j)) := by
  have cv : Continuous (fun x : FrameBase (A.R 0).τ => vertices K 0 x j) :=
    (continuous_apply j).comp (vertices_continuous K 0)
  apply tendsto_nhds_unique ((cv.tendsto _).comp c.cx)
  apply ((K.continuous.tendsto _).comp (c.time_limit (frameIndex j))).congr'
  apply Eventually.of_forall
  intro k
  simp only [Function.comp_apply,atZero_vertices]
  exact six_frame K (A.test m n (c.φ k)).hw (A.test m n (c.φ k)).hs
    (c.z (c.φ k)).val.1 (c.z (c.φ k)).val.2.1 (c.z (c.φ k)).val.2.2.1 j

theorem line_cases :
    (K.curve (c.t 0) ∈ through K c.l ∧ Rear.BoundaryStraddling K L c.x c.l) ∨
    (K.curve (c.t 4) ≠ K.curve (c.t 3) ∧
      K.curve (c.t 0) ∉ axisLine (K.curve (c.t 3)) (K.curve (c.t 4) - K.curve (c.t 3)) ∧
      K.curve (c.t 0) ∉ axisLine (K.curve (c.t 4)) (K.curve (c.t 3) - K.curve (c.t 4))) := by
  by_cases h : K.curve (c.t 0) ∈ through K c.l
  · refine Or.inl ⟨h,c.boundary ?_⟩
    intro j
    fin_cases j
    · rw [c.frame_points]
      exact h
    · rw [c.frame_points]
      change K.curve (c.t 1) ∈ through K c.l
      rw [c.collapse]
      exact h
    · exact c.W
    · exact c.Z
  obtain ⟨h02,h23,h34,h45,h50⟩ := c.order
  have ne := knot_distinct K h34 ((h45.trans_lt h50).trans
    (add_lt_add_left (h02.trans h23) _))
  have w : K.curve (c.t 3) ∈ through K c.l := (c.frame_points 2) ▸ c.W
  have z : K.curve (c.t 4) ∈ through K c.l := (c.frame_points 3) ▸ c.Z
  refine Or.inr ⟨ne.symm,?_,?_⟩
  · rw [chord_line (A := K.curve c.l.1) (V := c.l.2) w z ne]
    exact h
  · rw [chord_line (A := K.curve c.l.1) (V := c.l.2) z w ne.symm]
    exact h

end
end Tame.Ray.Box.ScaleArray.Cluster

/-! Along one row the front vertices coalesce. The two weighted starting
points then give the same denominator for the station conversion. -/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
  {m n : ℕ} {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem factors (i : Bool) :
    Tendsto (fun k => (A.test m n (c.φ k)).distAt i (c.z (c.φ k)).val)
      atTop (𝓝 (A.factor c.t (c.r i))) := by
  let w := if i then A.κ m n else 1 - A.κ m n
  let v (t : Fin 6 → ℝ) := vector (K.curve (t 0)) (K.curve (t 1)) (K.curve (t 3)) w
  have cv : Continuous v :=
    vector_cont (K.continuous.comp (continuous_apply 0))
      (K.continuous.comp (continuous_apply 1)) (K.continuous.comp (continuous_apply 3))
      continuous_const
  have endpt : v c.t = K.curve (c.t 3) - K.curve (c.t 0) := by
    unfold v vector
    rw [c.collapse, ← add_smul, sub_add_cancel, one_smul]
  have den := ((continuous_const (y := (A.R 0).c)).max cv.norm).tendsto c.t
  have pos : 0 < max (A.R 0).c ‖v c.t‖ :=
    (A.R 0).hc.trans_le (le_max_left _ _)
  unfold factor
  rw [← endpt]
  refine (tendsto_const_nhds.add ((c.cr i).div (den.comp c.ct) pos.ne')).congr' ?_
  apply Eventually.of_forall
  intro k
  have hc : (A.test m n (c.φ k)).c = (A.R 0).c :=
    (A.control.common (cell m n (c.φ k))).2.2.2.1
  have hk : (A.test m n (c.φ k)).κ.val = A.κ m n := (A.params m n (c.φ k)).2.2
  dsimp only [Function.comp_apply, Pi.div_apply]
  unfold ConeTest.distAt ConeTest.scale station leanU
  rw [hc, hk]
  rfl

end
end Tame.Ray.Box.ScaleArray.Cluster

/-!
# The limiting model after the front pair coalesces

The frame and both stations move with the records. The model parameters
are constant along the row, and the error budget tends to zero. At the
limit the third model coordinate multiplies the zero vector.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split Lift
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private def rowPoint (μ κ : ℝ) (i : Bool) : ℝ → Model.Point :=
  if i then Model.D μ κ else Model.V μ κ

private theorem error_limit (i : Bool) :
    Tendsto (fun k => (A.test m n (c.φ k)).E i (c.z (c.φ k)).val.1
      (A.mark (c.z (c.φ k)) i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [c.mono.tendsto_atTop.eventually (A.errors_zero m n he)] with k hk
  rw [dist_zero_right]
  exact hk i _ _ ((A.test m n (c.φ k)).stationOf i (c.z (c.φ k))).property

private theorem sample_limit (i : Bool) :
    Tendsto (fun k => (A.test m n (c.φ k)).sample i (c.z (c.φ k)).val) atTop
      (𝓝 (rowPoint (A.μ m n) (A.κ m n) i (A.factor c.t (c.r i)))) := by
  have cont : Continuous (rowPoint (A.μ m n) (A.κ m n) i) := by
    cases i
    · change Continuous (Model.V (A.μ m n) (A.κ m n))
      unfold Model.V Model.ξ
      fun_prop
    · change Continuous (Model.D (A.μ m n) (A.κ m n))
      unfold Model.D Model.ξ
      fun_prop
  have t := ((cont.tendsto _).comp (c.factors i)).add (c.error_limit i)
  rw [add_zero] at t
  refine t.congr' (Eventually.of_forall ?_)
  intro k
  simp only [Function.comp_apply]
  obtain ⟨_,hm,hk⟩ := A.params m n (c.φ k)
  rw [← hm,← hk]
  cases i <;> rfl

set_option maxHeartbeats 1200000 in
private theorem contact (i : Bool) :
    knotFrame K c.t (A.p m)
        (toSpace (rowPoint (A.μ m n) (A.κ m n) i (A.factor c.t (c.r i)))) =
      K.curve (c.t (if i then 5 else 2)) := by
  have cont : Continuous (fun z : (Fin 6 → ℝ) × Model.Point =>
      knotFrame K z.1 (A.p m) (toSpace z.2)) := by
    simp_rw [knotFrame,frameMap_apply]
    have h := K.continuous
    fun_prop
  have lim := (cont.tendsto _).comp (c.ct.prodMk_nhds (c.sample_limit i))
  refine tendsto_nhds_unique lim ?_
  refine ((K.continuous.tendsto _).comp (c.time_limit (if i then 5 else 2))).congr'
    (Eventually.of_forall ?_)
  intro k
  have r := (A.control.marked (cell m n (c.φ k))).reg.real _ (c.z (c.φ k)).property
  simp only [Function.comp_apply]
  rw [← (A.params m n (c.φ k)).1]
  cases i
  · exact r.fit.red.symm
  · exact r.fit.blue.symm

theorem red :
    K.curve (c.t 2) = K.curve (c.t 0) + A.factor c.t (c.r false) •
      ((1 - A.p m) • K.curve (c.t 3) + A.p m • K.curve (c.t 4) - K.curve (c.t 0)) +
      Model.ξ (A.μ m n) (A.factor c.t (c.r false)) • (K.curve (c.t 4) - K.curve (c.t 3)) := by
  have h := c.contact false
  simp only [rowPoint,Bool.false_eq_true,↓reduceIte,knotFrame,frameMap_apply,c.collapse,Model.V] at h
  refine h.symm.trans ?_
  module

theorem blue :
    K.curve (c.t 5) = K.curve (c.t 0) + A.factor c.t (c.r true) •
      ((1 - A.p m) • K.curve (c.t 3) + A.p m • K.curve (c.t 4) - K.curve (c.t 0)) -
      Model.ξ (A.μ m n) (A.factor c.t (c.r true)) • (K.curve (c.t 4) - K.curve (c.t 3)) := by
  have h := c.contact true
  simp only [rowPoint,↓reduceIte,knotFrame,frameMap_apply,c.collapse,Model.D] at h
  refine h.symm.trans ?_
  module

end
end Tame.Ray.Box.ScaleArray.Cluster

/-! Retain a single ordered pair of opposite signs while the six lifted
times, the two stations, the frame and the rear line all converge. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem six_bounds {τ : ℝ} (ht : 0 < τ) (z : Base τ) (a b h j : Time) (i : Fin 6) :
    six z a b h j i ∈ Icc (0:ℝ) 3 := by
  have x := z.1.property
  have y := z.2.property
  fin_cases i <;> simp [six,mem_Icc] <;> constructor <;>
    linarith only [ht,x.1,x.2,y.1,y.2,a.property.1,a.property.2,b.property.1,b.property.2,
      h.property.1,h.property.2,j.property.1,j.property.2]

theorem retain (K : Knot) (p : ℕ → Fin 6 × Fin 6) (t : ℕ → Fin 6 → ℝ)
    (r : ℕ → Bool → ℝ) (bt : ∀ k i, t k i ∈ Icc (0:ℝ) 3)
    (br : ∀ k i, r k i ∈ Icc 0 (lastStation K)) :
    ∃ (ψ : ℕ → ℕ) (b : Fin 6 × Fin 6) (u : Fin 6 → ℝ) (v : Bool → ℝ),
      StrictMono ψ ∧ (∀ k, p (ψ k) = b) ∧ Tendsto (t ∘ ψ) atTop (𝓝 u) ∧
      ∀ i, Tendsto (fun k => r (ψ k) i) atTop (𝓝 (v i)) := by
  let B : Set ((Fin 6 × Fin 6) × (Fin 6 → ℝ) × (Bool → ℝ)) :=
    univ ×ˢ Icc 0 (fun _ => 3) ×ˢ Icc 0 (fun _ => lastStation K)
  have compact : IsCompact B := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  have mem (k) : (p k,t k,r k) ∈ B :=
    ⟨mem_univ _,⟨fun i => (bt k i).1,fun i => (bt k i).2⟩,
      fun i => (br k i).1,fun i => (br k i).2⟩
  obtain ⟨⟨b,u,v⟩,_,φ,mono,conv⟩ :=
    compact.tendsto_subseq (x := fun k => (p k,t k,r k)) mem
  have ev : ∀ᶠ k in atTop, p (φ k) = b :=
    conv.fst_nhds.eventually ((isOpen_discrete ({b} : Set (Fin 6 × Fin 6))).mem_nhds rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  have tail : StrictMono (fun k : ℕ => N + k) := fun _ _ h => Nat.add_lt_add_left h N
  exact ⟨φ ∘ (fun k => N + k),b,u,v,mono.comp tail,fun k => hN _ (Nat.le_add_right _ _),
    conv.snd_nhds.fst_nhds.comp tail.tendsto_atTop,
    fun i => ((continuous_apply i).tendsto v).comp
      (conv.snd_nhds.snd_nhds.comp tail.tendsto_atTop)⟩

theorem cluster (m n : ℕ) (E : PlaneEquation A.P) (a : ℝ) (ha : a ≠ 0) :
    Nonempty (A.Cluster m n E a (-a)) := by
  have signed (k) : ∃ (z : (A.test m n k).S) (p : Fin 6 × Fin 6), A.Signed E a (-a) p.1 p.2 z := by
    obtain ⟨z,hz,i,j,ij,si,sj,_⟩ := A.both (cell m n k) E a ha
    exact ⟨z,(i,j),hz,ij,si,sj⟩
  choose z p hp using signed
  obtain ⟨φ,x,l,mono,cx,cl,front,rear,W,Z,boundary⟩ :=
    A.control.row_limit A.pos A.small m n z
  let t (k) := A.clock6 (z (φ k))
  let r (k) := A.mark (z (φ k))
  have bt (k i) : t k i ∈ Icc (0:ℝ) 3 := by
    unfold t clock6 timesOf orderedTimes
    exact six_bounds (A.test m n (φ k)).ht _ _ _ _ _ _
  have br (k i) : r k i ∈ Icc 0 (lastStation K) := by
    cases i
    · exact (z (φ k)).property.2.2.2.1
    · exact (z (φ k)).property.2.2.2.2.1
  obtain ⟨ψ,⟨i,j⟩,u,v,mon,e,ct,cr⟩ := retain K (p ∘ φ) t r bt br
  refine ⟨z,φ ∘ ψ,mono.comp mon,i,j,?_,u,v,ct,cr,x,l,cx.comp mon.tendsto_atTop,
    cl.comp mon.tendsto_atTop,front,rear,W,Z,boundary⟩
  intro k
  have h := hp (φ (ψ k))
  rw [show p (φ (ψ k)) = (i,j) from e k] at h
  exact h

end
end Tame.Ray.Box.ScaleArray

/-! Affine coordinates for the five points after the front vertices coincide. -/
namespace Tame.Ray.Box
noncomputable section

def pentagonMap (E F G : Space) (p : ℝ) (x : ℝ × ℝ) :=
  E + x.1 • ((1-p) • F + p • G - E) + x.2 • (G - F)

@[simp] theorem pentagonMap_zero (E F G : Space) (p : ℝ) :
    pentagonMap E F G p (0,0) = E := by
  simp [pentagonMap]

@[simp] theorem pentagonMap_left (E F G : Space) (p : ℝ) :
    pentagonMap E F G p (1,-p) = F := by
  dsimp [pentagonMap]
  module

@[simp] theorem pentagonMap_right (E F G : Space) (p : ℝ) :
    pentagonMap E F G p (1,1-p) = G := by
  dsimp [pentagonMap]
  module

theorem pentagonMap_injective {E F G : Space} (p : ℝ)
    (off : E ∉ axisLine F (G-F)) (ne : G ≠ F) : Function.Injective (pentagonMap E F G p) := by
  intro x y h
  have eq : ((x.1-y.1)*p + (x.2-y.2)) • (G-F) = (x.1-y.1) • (E-F) := by
    calc
      _ = (x.1-y.1) • (E-F) + (pentagonMap E F G p x - pentagonMap E F G p y) := by
        unfold pentagonMap
        module
      _ = _ := by rw [h, sub_self, add_zero]
  have fst : x.1 = y.1 := by
    by_contra hn
    apply off
    refine Submodule.mem_span_singleton.mpr
      ⟨(x.1-y.1)⁻¹ * ((x.1-y.1)*p + (x.2-y.2)), ?_⟩
    rw [mul_smul, eq, inv_smul_smul₀ (sub_ne_zero.mpr hn)]
  rw [fst, sub_self, zero_mul, zero_add, zero_smul] at eq
  exact Prod.ext fst (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne)))

theorem pentagonMap_mix (E F G : Space) (p : ℝ) (u v w : ℝ × ℝ) (a b c : ℝ)
    (sum : a+b+c=1) :
    pentagonMap E F G p (a • u + b • v + c • w) =
      a • pentagonMap E F G p u + b • pentagonMap E F G p v + c • pentagonMap E F G p w := by
  let x := a • u + b • v + c • w
  calc
    _ = (a+b+c) • E + x.1 • ((1-p) • F + p • G - E) + x.2 • (G - F) := by
      rw [sum, one_smul]
      rfl
    _ = _ := by
      simp only [x, pentagonMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      module

end
end Tame.Ray.Box

/-!
# The crossing and the strict triangle in the model plane

In cyclic order the projected vertices are E, Q, F, G, T. The chords FG
and ET cross at Y, and Q is strictly inside the triangle YGT.
-/

namespace Tame.Ray.Box
open Set Model
noncomputable section

/-- Y lies strictly between the respective endpoints of two segments.
The vertical edge YG is nonzero and T lies strictly to its right. -/
def StrictPentagon (b d p μ : ℝ) : Prop :=
  let E : ℝ × ℝ := (0,0)
  let Q := (b,ξ μ b)
  let F : ℝ × ℝ := (1,-p)
  let G : ℝ × ℝ := (1,1-p)
  let T := (d,-ξ μ d)
  let Y : ℝ × ℝ := (1,-X μ d)
  Y.2 < G.2 ∧ 1 < d ∧
    ∃ t u y g r : ℝ, t ∈ Ioo 0 1 ∧ u ∈ Ioo 0 1 ∧
      Y = (1-t) • F + t • G ∧ Y = (1-u) • E + u • T ∧
      0 < y ∧ 0 < g ∧ 0 < r ∧ y+g+r = 1 ∧ Q = y • Y + g • G + r • T

theorem strict_pentagon {b d p μ : ℝ} (hb : 1 < b) (hbd : b < d) (_hp : 0 < p)
    (hp' : p < 1) (hm : 0 < μ) (hmp : μ < p)
    (small : (d-1)*ξ μ b + (b-1)*ξ μ d < (d-b)*(1-p)) : StrictPentagon b d p μ := by
  have hd := hb.trans hbd
  have db : 0 < b := zero_lt_one.trans hb
  have dd : 0 < d := zero_lt_one.trans hd
  have xb : 0 < ξ μ b := by
    unfold ξ
    linarith only [mul_pos hm db,hm]
  have xd : 0 < X μ d := by linarith [(bounds_X hm hd).1]
  have scale : ξ μ d = d * X μ d := by rw [X,mul_div_cancel₀ _ dd.ne']
  have height : 0 < 1-p+X μ d := add_pos (sub_pos.mpr hp') xd
  let g := (ξ μ b + b*X μ d)/(1-p+X μ d)
  let r := (b-1)/(d-1)
  have gp : 0 < g := div_pos (add_pos xb (mul_pos db xd)) height
  have rp : 0 < r := div_pos (sub_pos.mpr hb) (sub_pos.mpr hd)
  have gy : g * (1-p+X μ d) = ξ μ b + b*X μ d := div_mul_cancel₀ _ height.ne'
  have rx : r * (d-1) = b-1 := div_mul_cancel₀ _ (sub_pos.mpr hd).ne'
  have low : g < (d-b)/(d-1) := by
    apply (div_lt_div_iff₀ height (sub_pos.mpr hd)).mpr
    rw [scale] at small
    linarith only [small]
  have yp : 0 < 1-g-r := by
    have sum : (d-b)/(d-1) + r = 1 := by
      rw [show r = (b-1)/(d-1) from rfl, ← add_div]
      exact (div_eq_one_iff_eq (sub_pos.mpr hd).ne').mpr (by ring)
    linarith only [sum,low]
  refine ⟨by dsimp; linarith,hd,p-X μ d,1/d,1-g-r,g,r,
    ⟨sub_pos.mpr ((bounds_X hm hd).2.trans hmp),by linarith⟩,
    ⟨one_div_pos.mpr dd,(div_lt_one dd).mpr hd⟩,?_,?_,yp,gp,rp,by ring,?_⟩
  · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring
  · apply Prod.ext
    · change 1 = _ * (0 : ℝ) + (1/d)*d
      rw [mul_zero,zero_add,div_mul_cancel₀ _ dd.ne']
    · change -X μ d = _ * (0 : ℝ) + (1/d)*(-ξ μ d)
      rw [mul_zero,zero_add,scale]
      ring_nf
      field_simp
  · apply Prod.ext
    · change b = (1-g-r)*1 + g*1 + r*d
      linarith only [rx]
    · change ξ μ b = (1-g-r)*(-X μ d) + g*(1-p) + r*(-ξ μ d)
      rw [scale]
      linarith only [gy,congrArg (fun z : ℝ => z * X μ d) rx]

end
end Tame.Ray.Box

/-! The strict pentagon inequalities are uniform in the middle
index. Both orders of the red and blue stations are included. -/
namespace Tame.Ray.Box.ScaleArray
open Set Filter Topology Model
noncomputable section

private theorem strict_of_margin {b d p u μ M e : ℝ}
    (hb : 1 < b) (hd : d ≤ M) (gap : e ≤ d-b) (he : 0 < e)
    (hp : 0 < p) (hu : p ≤ u) (hu' : p ≤ 1-u)
    (hm : 0 < μ) (mp : 2*μ < p) (sq : μ ≤ p^2)
    (small : 2*p*M^2 < e) : StrictPentagon b d u μ := by
  have bd : b < d := by linarith
  have mb : b ≤ M := bd.le.trans hd
  have bp : 0 < b := zero_lt_one.trans hb
  have dp : 0 < d := bp.trans bd
  have big : 0 < M := dp.trans_le hd
  apply strict_pentagon hb bd (by linarith) (by linarith) hm (by linarith)
  have bound {x y : ℝ} (lx : 1 < x) (ux : x ≤ M) (ly : 1 < y) (uy : y ≤ M) :
      (x-1)*ξ μ y ≤ M*(μ*M) := by
    have yy := (div_lt_iff₀ (zero_lt_one.trans ly)).mp (bounds_X hm ly).2
    apply le_trans (mul_le_mul_of_nonneg_left
      (yy.le.trans (mul_le_mul_of_nonneg_left uy hm.le)) (sub_nonneg.mpr lx.le))
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hm.le big.le)
  calc
    _ ≤ M*(μ*M) + M*(μ*M) :=
      add_le_add (bound (hb.trans bd) hd hb mb) (bound hb mb (hb.trans bd) hd)
    _ = 2*μ*M^2 := by ring
    _ ≤ 2*p^2*M^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (2*p*M^2)*p := by ring
    _ < e*p := mul_lt_mul_of_pos_right small hp
    _ ≤ (d-b)*(1-u) := mul_le_mul gap hu' hp.le (by linarith)

variable {K : Knot} {L : Set (Set Space)} (A : ScaleArray K L)

theorem models_strict :
    ∀ᶠ m in atTop, ∀ n, ∀ {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other),
    let r := A.factor c.t (c.r false)
    let s := A.factor c.t (c.r true)
    (r < s ∧ StrictPentagon r s (A.p m) (A.μ m n)) ∨
    (s < r ∧ StrictPentagon s r (1-A.p m) (A.μ m n)) := by
  have lim : Tendsto (fun m => 2 * A.p m * A.upper ^ 2) atTop (𝓝 0) := by
    simpa using (A.p_zero.const_mul 2).mul_const (A.upper ^ 2)
  filter_upwards [lim.eventually (gt_mem_nhds A.margin_pos)] with m low
  intro n E a other c r s
  have diff : A.margin ≤ |r - s| := c.apart
  have hr : r ∈ Icc (1+A.margin) A.upper := c.bound false
  have hs : s ∈ Icc (1+A.margin) A.upper := c.bound true
  have he := A.margin_pos
  obtain ⟨hp,hp',hm,hmp,_,_,sq⟩ := A.sizes m n
  rcases le_total r s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at diff
    exact Or.inl ⟨by linarith,strict_of_margin (by linarith [hr.1]) hs.2
      (by linarith) he hp le_rfl (by linarith) hm hmp sq low⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at diff
  exact Or.inr ⟨by linarith,strict_of_margin (by linarith [hs.1]) hr.2
    diff he hp (by linarith) (by linarith) hm hmp sq low⟩

end
end Tame.Ray.Box.ScaleArray

/-! The two chosen labels cannot be exactly the pair lost in the
front collapse. A signed height in the closure of a strict side
forces genuine activity at the corresponding point of the knot. -/
namespace Tame.Ray.Box
open Set Topology Filter
noncomputable section

theorem side_active {K : Knot} {P : Set Space} (hp : IsClosed P) (E : PlaneEquation P)
    {s t : ℝ} (on : K.curve t ∈ P)
    (sign : Displacement.upAt (fun u => s * (E.H (K.curve u) - E.d)) t) :
    K.curve t ∈ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp]
  refine ⟨on,?_⟩
  intro h
  obtain ⟨v,hv,gt⟩ := mem_closure_iff.mp sign _ isOpen_interior h
  have inside : K.curve v ∈ P := (interior_subset (s := K.curve ⁻¹' P)) hv
  rw [E.plane] at inside
  change 0 < s * (E.H (K.curve v) - E.d) at gt
  simp only [show E.H (K.curve v) = E.d from inside, sub_self, mul_zero,lt_self_iff_false] at gt

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

theorem not_front_pair
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) :
    ¬ (c.i = 1 ∧ c.j = 4) := by
  rintro ⟨ei,ej⟩
  obtain ⟨k,hk⟩ := ht.exists
  obtain ⟨inside,_,si,sj⟩ := c.signed k
  rw [ei] at si
  rw [ej] at sj
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact (hk _ inside).2.1
    ⟨side_active (listed_closed A.pin.listed) E (on 0) sj,
     side_active (listed_closed A.pin.listed) E (on 1) si⟩

theorem time_ne_of_order {t : Fin 6 → ℝ} {i j : Fin 6} (ij : i < j)
    (except : ¬ (i = 1 ∧ j = 4)) (eq : t 1 = t 0)
    (ord : t 0 < t 2 ∧ t 2 < t 3 ∧ t 3 < t 4 ∧ t 4 < t 5 ∧ t 5 < t 0 + 1) :
    t (modelToCyclic i) ≠ t (modelToCyclic j) := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ord
  fin_cases i <;> fin_cases j <;>
    simp [modelToCyclic] at ij except ⊢ <;> linarith

end ScaleArray.Cluster
end
end Tame.Ray.Box

/-! A strict pentagon in affine coordinates, with a separate
alternative for collapse onto a line. The two limiting station
orders use reverse traversals of the same five points. -/
namespace Tame.Ray.Box
open Set Filter Topology Model
noncomputable section

def Presented (u v p μ : ℝ) (A Q F G T : Space) : Prop :=
  1 < u ∧ u < v ∧ StrictPentagon u v p μ ∧
  pentagonMap A F G p (u,ξ μ u) = Q ∧ pentagonMap A F G p (v,-ξ μ v) = T

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def picture : Prop :=
  let X := K.curve ∘ c.t
  let r := A.factor c.t (c.r false)
  let s := A.factor c.t (c.r true)
  Presented r s (A.p m) (A.μ m n) (X 0) (X 2) (X 3) (X 4) (X 5) ∨
  Presented s r (1-A.p m) (A.μ m n) (X 0) (X 5) (X 4) (X 3) (X 2)

def independent : Prop :=
  let X := K.curve ∘ c.t
  Function.Injective (pentagonMap (X 0) (X 3) (X 4) (A.p m)) ∧
  Function.Injective (pentagonMap (X 0) (X 4) (X 3) (1-A.p m))

def exception : Prop :=
  K.curve (c.t 0) ∈ through K c.l ∧ Rear.BoundaryStraddling K L c.x c.l

theorem dichotomy : c.exception ∨ c.independent := by
  rcases c.line_cases with col | ⟨ne,fg,gf⟩
  · exact Or.inl col
  exact Or.inr ⟨pentagonMap_injective _ fg ne,pentagonMap_injective _ gf ne.symm⟩

theorem present
    (h : let r := A.factor c.t (c.r false)
         let s := A.factor c.t (c.r true)
         (r < s ∧ StrictPentagon r s (A.p m) (A.μ m n)) ∨
           (s < r ∧ StrictPentagon s r (1-A.p m) (A.μ m n))) : c.picture := by
  have gt (i) := (lt_add_of_pos_right (1 : ℝ) A.margin_pos).trans_le (c.bound i).1
  rcases h with ⟨lt,p⟩|⟨lt,p⟩
  · refine Or.inl ⟨gt false,lt,p,c.red.symm,?_⟩
    dsimp [pentagonMap]
    rw [c.blue]
    module
  refine Or.inr ⟨gt true,lt,p,?_,?_⟩
  · dsimp [pentagonMap]
    rw [c.blue]
    module
  dsimp [pentagonMap]
  rw [c.red]
  module

/-- In the noncollapsed case the rear tip and the blue hit cannot
coincide, since their first model coordinates are one and strictly above one. -/
theorem distinct_five (model : c.picture) (ind : c.independent) :
    c.t 0 < c.t 2 ∧ c.t 2 < c.t 3 ∧ c.t 3 < c.t 4 ∧ c.t 4 < c.t 5 ∧ c.t 5 < c.t 0 + 1 := by
  obtain ⟨h0,h2,h3,h4,h5⟩ := c.order
  refine ⟨h0,h2,h3,h4.lt_of_ne ?_,h5⟩
  intro e
  have h : (K.curve ∘ c.t) 5 = (K.curve ∘ c.t) 4 := congrArg K.curve e.symm
  rcases model with ⟨u,lt,_,_,blue⟩|⟨u,_,_,blue,_⟩
  · have bad := ind.1 (blue.trans (h.trans (pentagonMap_right _ _ _ _).symm))
    exact (u.trans lt).ne' (congrArg Prod.fst bad)
  have bad := ind.2 (blue.trans (h.trans (pentagonMap_left _ _ _ _).symm))
  exact u.ne' (congrArg Prod.fst bad)

theorem limiting_signs :
    c.i < c.j ∧
    Displacement.upAt (fun t => (a * orient c.i) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic c.i)) ∧
    Displacement.upAt (fun t => (other * orient c.j) * (E.H (K.curve t) - E.d))
      (c.t (modelToCyclic c.j)) :=
  ⟨(c.signed 0).2.1,
    isClosed_closure.mem_of_tendsto (c.time_limit _) (Eventually.of_forall fun k => (c.signed k).2.2.1),
    isClosed_closure.mem_of_tendsto (c.time_limit _) (Eventually.of_forall fun k => (c.signed k).2.2.2)⟩

end ScaleArray.Cluster
end
end Tame.Ray.Box
