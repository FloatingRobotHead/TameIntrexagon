module

public import ConeReduction

@[expose] public section

/-!
# Markers at the two ends of the collapsed front arc

An active endpoint of the front arc in a fixed interval has only
finitely many possible lifted parameters. The selected endpoint therefore
becomes constant along the converging subsequence. The planar arc forces
a strict departure to occur on the outward side.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private theorem section_closed {P I : Set Space} (hp : P ∈ Support.planes K)
    (hi : SectionInterval K P I) : IsClosed I := by
  obtain ⟨t,ht,_,eq,_⟩ := hi
  rw [eq,connectedComponentIn_eq_image (show K.curve t ∈ range K.curve ∩ P from
    ⟨mem_range_self _,ht⟩)]
  exact ((knot_compact K).isClosed.inter (listed_closed hp)).isClosedMap_subtype_val _
    isClosed_connectedComponent

private theorem section_sub {P I : Set Space} (hi : SectionInterval K P I) : I ⊆ P := by
  obtain ⟨t,_,_,eq,_⟩ := hi
  rw [eq]
  exact (connectedComponentIn_subset _ _).trans inter_subset_right

theorem limit_intervals :
    K.curve (c.t 0) ∈ A.I ∧ K.curve (c.t 3) ∈ A.J ∧ K.curve (c.t 4) ∈ A.J := by
  have ci := section_closed A.pin.listed A.pin.left
  have cj := section_closed A.pin.listed A.pin.right
  have ends (k) := A.pin.ends _ _ (c.signed k).1
  exact ⟨ci.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 0))
      (Eventually.of_forall fun k => (ends k).1),
    cj.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 3))
      (Eventually.of_forall fun k => (ends k).2.2.1),
    cj.mem_of_tendsto ((K.continuous.tendsto _).comp (c.time_limit 4))
      (Eventually.of_forall fun k => (ends k).2.2.2)⟩

private theorem stable_endpoint {f : ℕ → ℝ} {t : ℝ} {P I : Set Space}
    (hp : P ∈ Support.planes K) (hi : SectionInterval K P I) (conv : Tendsto f atTop (𝓝 t))
    (mem : ∀ k, f k ∈ Icc (0:ℝ) 3 ∧ K.curve (f k) ∈ I ∩ K.activeImage P) :
    ∀ᶠ k in atTop, f k = t := by
  let S := {x : ℝ | x ∈ Icc (0:ℝ) 3 ∧ K.curve x ∈ I ∩ K.activeImage P}
  have fin : S.Finite := section_times_finite hp hi
  have open' : IsOpen (S \ {t})ᶜ := (fin.diff (t := {t})).isClosed.isOpen_compl
  have loc : t ∈ (S \ {t})ᶜ := fun h => h.2 rfl
  filter_upwards [conv.eventually (open'.mem_nhds loc)] with k hk
  exact by_contra fun ne => hk ⟨mem k,ne⟩

private theorem front_bounds {D : ConeTest K} (z : D.S) :
    let t := timesOf D.hw D.hs z.val
    t 0 ∈ Icc (0:ℝ) 3 ∧ t 1 ∈ Icc (0:ℝ) 3 ∧ t 0 < t 1 := by
  obtain ⟨a₀,a₂⟩ := start_mem D.ht z.val.1 false
  obtain ⟨g₀,g₁⟩ := gap_mem D.hs z.val.1 false
  change start z.val.1 false ∈ Icc (0:ℝ) 3 ∧
    start z.val.1 false + gap D.w z.val.1 false ∈ Icc (0:ℝ) 3 ∧
    start z.val.1 false < start z.val.1 false + gap D.w z.val.1 false
  exact ⟨⟨a₀,by linarith⟩,⟨by linarith [D.hw],by linarith [D.hw]⟩,
    lt_add_of_pos_right _ (D.hw.trans_le g₀)⟩

private theorem front_arc (k : ℕ)
    (ht : Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k)))) :
    let t := A.clock6 (c.z (c.φ k))
    ∀ x ∈ Icc (t 0) (t 1), E.H (K.curve x) = E.d := by
  intro t x hx
  have inside := (ht _ (c.signed k).1).1 false x hx
  have h : K.curve x ∈ A.P := section_sub A.pin.left inside
  rw [E.plane] at h
  exact h

theorem stable_U (hi : c.i = 1) :
    ∀ᶠ k in atTop, A.clock6 (c.z (c.φ k)) 1 = c.t 0 := by
  rw [← c.collapse]
  apply stable_endpoint A.pin.listed A.pin.left (c.time_limit 1)
  intro k
  obtain ⟨inside,_,si,_⟩ := c.signed k
  rw [hi] at si
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact ⟨(front_bounds _).2.1,(A.pin.ends _ _ inside).2.1,
    side_active (listed_closed A.pin.listed) E (on 1) si⟩

theorem stable_A (hj : c.j = 4) :
    ∀ᶠ k in atTop, A.clock6 (c.z (c.φ k)) 0 = c.t 0 := by
  apply stable_endpoint A.pin.listed A.pin.left (c.time_limit 0)
  intro k
  obtain ⟨inside,_,_,sj⟩ := c.signed k
  rw [hj] at sj
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) inside).1
  exact ⟨(front_bounds _).1,(A.pin.ends _ _ inside).1,
    side_active (listed_closed A.pin.listed) E (on 0) sj⟩

theorem start_forward
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (hi : c.i = 1) :
    ∃ t ∈ Ioo (c.t 0) (c.t 3), 0 < -a * (E.H (K.curve t) - E.d) := by
  obtain ⟨k,hk,eq⟩ := (ht.and (c.stable_U hi)).exists
  have si := (c.signed k).2.2.1
  rw [hi,show Model.orient 1 = -1 from rfl,mul_neg_one] at si
  let t := A.clock6 (c.z (c.φ k))
  change Displacement.upAt (fun x => -a * (E.H (K.curve x) - E.d)) (t 1) at si
  change t 1 = c.t 0 at eq
  have lt : t 0 < c.t 0 := ((front_bounds (c.z (c.φ k))).2.2).trans_eq eq
  rw [eq] at si
  obtain ⟨x,hx,hpos⟩ := mem_closure_iff.mp si _ isOpen_Ioo
    (show c.t 0 ∈ Ioo (t 0) (c.t 3) from ⟨lt,c.order.1.trans c.order.2.1⟩)
  change 0 < -a * (E.H (K.curve x) - E.d) at hpos
  refine ⟨x,⟨lt_of_not_ge ?_,hx.2⟩,hpos⟩
  intro bad
  have zero := c.front_arc k hk x ⟨hx.1.le,bad.trans_eq eq.symm⟩
  simp only [zero,sub_self,mul_zero,lt_self_iff_false] at hpos

theorem start_reverse
    (ht : ∀ᶠ k in atTop, Trimmed (A.test m n (c.φ k)) A.P A.I A.J (A.b (cell m n (c.φ k))))
    (hj : c.j = 4) :
    ∃ t ∈ Ioo (c.t 4) (c.t 0 + 1), 0 < -other * (E.H (K.curve t) - E.d) := by
  obtain ⟨k,hk,eq⟩ := (ht.and (c.stable_A hj)).exists
  have sj := (c.signed k).2.2.2
  rw [hj,show Model.orient 4 = -1 from rfl,mul_neg_one] at sj
  let t := A.clock6 (c.z (c.φ k))
  change Displacement.upAt (fun x => -other * (E.H (K.curve x) - E.d)) (t 0) at sj
  change t 0 = c.t 0 at eq
  have lt : c.t 0 < t 1 := eq ▸ (show t 0 < t 1 from (front_bounds (c.z (c.φ k))).2.2)
  have last := c.order.2.2.2.1.trans_lt c.order.2.2.2.2
  rw [eq] at sj
  obtain ⟨x,hx,hpos⟩ := mem_closure_iff.mp sj _ isOpen_Ioo
    (show c.t 0 ∈ Ioo (c.t 4 - 1) (t 1) from ⟨by linarith,lt⟩)
  change 0 < -other * (E.H (K.curve x) - E.d) at hpos
  refine ⟨x+1,⟨by linarith [hx.1],add_lt_add_left (lt_of_not_ge ?_) _⟩,by rwa [K.periodic]⟩
  intro bad
  have zero := c.front_arc k hk x ⟨eq.trans_le bad,hx.2.le⟩
  simp only [zero,sub_self,mul_zero,lt_self_iff_false] at hpos

end
end Tame.Ray.Box.ScaleArray.Cluster
