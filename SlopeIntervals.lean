module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

/-!
In a chart missing the negative horizontal ray, opposite directions have equal
slopes x/y on opposite sides of y = 0.  We use the connected components only
to fill intervals of slopes.  This does not require a continuous angle lift.
-/

@[expose] public section
namespace Tame.Directions

open Set

theorem avoid_countable {a b : ℝ} (h : a < b) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ r, a < r ∧ r < b ∧ r ∉ Bad := by
  have hd : Dense (⋂ s ∈ Bad, ({s} : Set ℝ)ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ => isClosed_singleton.isOpen_compl)
      bad (fun s _ => dense_compl_singleton s)
  obtain ⟨r, ⟨ha, hb⟩, hr⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr h)
  exact ⟨r, ha, hb, fun hbad => (mem_iInter₂.mp hr r hbad) rfl⟩

variable {X : Type*}

/-- If every line has a point strictly to its left, some upper slope lies
strictly below a lower slope. Otherwise a supremum gives a supporting line. -/
private theorem crossing_slopes (x y : X → ℝ) (pos : ∀ t, y t = 0 → 0 < x t)
    (cross : ∀ r : ℝ, ∃ z, x z - r * y z < 0)
    (neg : ∃ z, y z < 0) (posY : ∃ z, 0 < y z) :
    ∃ u v, 0 < y u ∧ y v < 0 ∧ x u / y u < x v / y v := by
  by_contra h
  let L : Set ℝ := {r | ∃ z, y z < 0 ∧ x z / y z = r}
  have upper (u : X) (hu : 0 < y u) : x u / y u ∈ upperBounds L := by
    rintro _ ⟨z, hz, rfl⟩
    exact le_of_not_gt fun lt => h ⟨u, z, hu, hz, lt⟩
  obtain ⟨v, hv⟩ := neg
  obtain ⟨u, hu⟩ := posY
  have ne : L.Nonempty := ⟨_, v, hv, rfl⟩
  have bd : BddAbove L := ⟨_, upper u hu⟩
  obtain ⟨z, hz⟩ := cross (sSup L)
  apply (sub_lt_zero.mp hz).not_ge
  rcases lt_trichotomy (y z) 0 with hn | he | hp
  · exact (div_le_iff_of_neg hn).mp (le_csSup bd ⟨z, hn, rfl⟩)
  · simpa [he] using (pos z he).le
  · exact (le_div_iff₀ hp).mp (csSup_le ne (upper z hp))

variable [TopologicalSpace X]

/-- Before an upper point can reach the horizontal axis or a larger slope
in its component, every intermediate slope must occur on the upper side. -/
private theorem upper_between (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (pos : ∀ t, y t = 0 → 0 < x t) (t z : X) (conn : z ∈ connectedComponent t)
    (ht : 0 < y t) (r : ℝ) (lt : x t / y t < r) (hz : y z ≤ 0 ∨ r < x z / y z) :
    ∃ w, 0 < y w ∧ x w / y w = r := by
  by_contra h
  let A : Set X := {w | 0 < y w ∧ x w < r * y w}
  let B : Set X := {w | y w < 0 ∨ r * y w < x w}
  have cr : Continuous (fun w => r * y w) := continuous_const.mul cy
  have oa : IsOpen A := (isOpen_lt continuous_const cy).inter (isOpen_lt cx cr)
  have ob : IsOpen B := (isOpen_lt cy continuous_const).union (isOpen_lt cr cx)
  have below (w : X) (hw : y w ≤ 0) : w ∈ B := by
    rcases hw.eq_or_lt with he | hn
    · exact Or.inr (by simpa [he] using pos w he)
    · exact Or.inl hn
  have cover : connectedComponent t ⊆ A ∪ B := by
    intro w _
    rcases le_or_gt (y w) 0 with hn | hp
    · exact Or.inr (below w hn)
    rcases lt_trichotomy (x w) (r * y w) with hl | he | hg
    · exact Or.inl ⟨hp, hl⟩
    · exact (h ⟨w, hp, (div_eq_iff hp.ne').mpr he⟩).elim
    · exact Or.inr (Or.inr hg)
  have bz : z ∈ B := by
    rcases le_or_gt (y z) 0 with hn | hp
    · exact below z hn
    · exact Or.inr ((lt_div_iff₀ hp).mp (hz.resolve_left hp.not_ge))
  obtain ⟨w, _, ⟨hw, hw'⟩, hn | hg⟩ := isPreconnected_connectedComponent A B oa ob cover
    ⟨t, mem_connectedComponent, ht, (div_lt_iff₀ ht).mp lt⟩ ⟨z, conn, bz⟩
  · exact hw.asymm hn
  · exact hw'.asymm hg

/-- Vary an upper slope within a strict bound to avoid a countable set. -/
private theorem upper_avoid (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (pos : ∀ t, y t = 0 → 0 < x t)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (u : X) (hu : 0 < y u) (d : ℝ) (hd : x u / y u < d)
    {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ w, 0 < y w ∧ x w / y w < d ∧ x w / y w ∉ Bad := by
  obtain ⟨z, hz, diff⟩ := varies u (x u / y u)
  suffices ∃ r, r < d ∧ r ∉ Bad ∧ ∃ w, 0 < y w ∧ x w / y w = r by
    obtain ⟨_, hr, good, w, hw, rfl⟩ := this
    exact ⟨w, hw, hr, good⟩
  rcases le_or_gt (y z) 0 with hn | hp
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable hd bad
    exact ⟨r, hr', good, upper_between x y cx cy pos u z hz hu r hr (Or.inl hn)⟩
  have ne : x z / y z ≠ x u / y u := fun h => diff ((div_eq_iff hp.ne').mp h)
  rcases lt_or_gt_of_ne ne with lower | higher
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable lower bad
    have rev := connectedComponent_eq_iff_mem.mp (connectedComponent_eq_iff_mem.mpr hz).symm
    exact ⟨r, hr'.trans hd, good, upper_between x y cx cy pos z u rev hp r hr (Or.inr hr')⟩
  · obtain ⟨r, hr, hr', good⟩ := avoid_countable (lt_min hd higher) bad
    exact ⟨r, (lt_min_iff.mp hr').1, good, upper_between x y cx cy pos u z hz hu r hr
      (Or.inr (lt_min_iff.mp hr').2)⟩

/-- In a horizontal chart with at most two components, a strict crossing of
every line and variation on each component force opposite rays even after
discarding countably many slopes. -/
theorem opposite_slopes (x y : X → ℝ) (cx : Continuous x) (cy : Continuous y)
    (e : X) (ey : y e = 0) (pos : ∀ t, y t = 0 → 0 < x t)
    (few : ∀ u v : X, connectedComponent e = connectedComponent u ∨
      connectedComponent e = connectedComponent v ∨ connectedComponent u = connectedComponent v)
    (varies : ∀ t r, ∃ z ∈ connectedComponent t, x z ≠ r * y z)
    (cross : ∀ r : ℝ, ∃ z, x z - r * y z < 0)
    (neg : ∃ z, y z < 0) (posY : ∃ z, 0 < y z) {Bad : Set ℝ} (bad : Bad.Countable) :
    ∃ u v : X, 0 < y u ∧ y v < 0 ∧ x u / y u = x v / y v ∧ x u / y u ∉ Bad := by
  have pos' (t : X) (ht : -y t = 0) : 0 < x t := pos t (neg_eq_zero.mp ht)
  have varies' (t : X) (r : ℝ) : ∃ z ∈ connectedComponent t, x z ≠ r * -y z := by
    simpa only [mul_neg, neg_mul] using varies t (-r)
  obtain ⟨a, b, ha, hb, ab⟩ := crossing_slopes x y pos cross neg posY
  obtain ⟨u, hu, ub, goodU⟩ := upper_avoid x y cx cy pos varies a ha _ ab bad
  obtain ⟨v, hv, vu, goodV⟩ := upper_avoid x (fun i => -y i) cx cy.neg pos' varies'
    b (neg_pos.mpr hb) (-(x u / y u)) (by simpa only [div_neg] using neg_lt_neg ub)
    (bad.image (fun s => -s))
  rw [div_neg] at vu
  rcases few u v with eu | ev
  · obtain ⟨w, hw, eq⟩ := upper_between x y cx cy pos u e
      (connectedComponent_eq_iff_mem.mp eu) hu _ (neg_lt_neg_iff.mp vu) (Or.inl ey.le)
    refine ⟨w, v, hw, neg_pos.mp hv, eq, ?_⟩
    rw [eq]
    exact fun h => goodV ⟨_, h, (div_neg _).symm⟩
  · have witness : ∃ z ∈ connectedComponent v, 0 ≤ y z := by
      rcases ev with ev | uv
      · exact ⟨e, connectedComponent_eq_iff_mem.mp ev, ey.ge⟩
      · exact ⟨u, connectedComponent_eq_iff_mem.mp uv, hu.le⟩
    obtain ⟨z, hz, hz'⟩ := witness
    obtain ⟨w, hw, eq⟩ := upper_between x (fun i => -y i) cx cy.neg pos' v z hz hv
      (-(x u / y u)) (by rwa [div_neg]) (Or.inl (neg_nonpos.mpr hz'))
    rw [div_neg, neg_inj] at eq
    exact ⟨u, w, hu, neg_pos.mp hw, eq.symm, goodU⟩

end Tame.Directions
