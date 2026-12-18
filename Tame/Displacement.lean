module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normal displacements at a record

Sections 6 and 8 of *Inscribed trefoils on tame knots*.  Coordinates are the
two row values (red, blue). Each signed height multiplies a column of the
normalized matrix; columns include their original signs.

The argument works for arbitrary filters. It does not require bounds on
the heights divided by the displacement amplitude. Cramer's rule recovers
both coefficients continuously from the residual and the varying columns.
-/

open Filter Topology

noncomputable section

namespace Tame.Displacement

abbrev Vertex := Fin 6
abbrev Plane := ℝ × ℝ
abbrev Columns := Vertex → Plane
abbrev Heights := Vertex → ℝ

/-- A positive (negative) coefficient is allowed only from an admitted side.
If both signs occur, the two nonnegative contributions may be combined
into one signed coefficient. -/
def Allowed (up down : Prop) (a : ℝ) : Prop :=
  (0 < a → up) ∧ (a < 0 → down)

/-- The original pair of scalar equations, with the coefficient first. -/
def mix (r : Columns) (c : Heights) : Plane :=
  (∑ k, c k * (r k).1, ∑ k, c k * (r k).2)

def InCone (r : Columns) (up down : Vertex → Prop) (v : Plane) : Prop :=
  ∃ c : Heights, (∀ k, Allowed (up k) (down k) (c k)) ∧ mix r c = v

def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A pair covers all active indices. A dummy index may pad the pair
in the cases of one or zero active indices. -/
def Covers (up down : Vertex → Prop) (i j : Vertex) : Prop :=
  ∀ k, up k ∨ down k → k = i ∨ k = j

def TwoActive (up down : Vertex → Prop) : Prop :=
  ∃ i j : Vertex, i ≠ j ∧ Covers up down i j

def Independent (r : Columns) : Prop := ∀ i j, i ≠ j → det (r i) (r j) ≠ 0

def pairMix (u w : Plane) (a b : ℝ) : Plane :=
  (a * u.1 + b * w.1, a * u.2 + b * w.2)

theorem allowed_zero (p q : Prop) : Allowed p q 0 := by
  simp [Allowed]

theorem Allowed.div_pos {p q : Prop} {a δ : ℝ} (ha : Allowed p q a)
    (hδ : 0 < δ) : Allowed p q (a / δ) := by
  refine ⟨fun hp => ha.1 ((div_pos_iff_of_pos_right hδ).mp hp), fun hn => ha.2 ?_⟩
  simpa only [zero_mul] using (div_lt_iff₀ hδ).mp hn

theorem Allowed.mono {a : ℝ} {p q p' q' : Prop} (ha : Allowed p q a)
    (hp : p → p') (hq : q → q') : Allowed p' q' a :=
  ⟨fun ht => hp (ha.1 ht), fun ht => hq (ha.2 ht)⟩

theorem InCone.mono {r : Columns} {v : Plane} {p q p' q' : Vertex → Prop}
    (h : InCone r p q v) (hp : ∀ k, p k → p' k) (hq : ∀ k, q k → q' k) :
    InCone r p' q' v := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, fun k => (hc k).mono (hp k) (hq k), he⟩

private theorem sum_pair_reduction {i j : Vertex} (hij : i ≠ j)
    {c : Heights} (hzero : ∀ k, k ≠ i → k ≠ j → c k = 0)
    (f : Vertex → ℝ) :
    ∑ k, c k * f k = c i * f i + c j * f j := by
  rw [← Finset.sum_pair (f := fun k => c k * f k) hij]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [hzero k hk.1 hk.2, zero_mul]

theorem mix_eq_pair {up down : Vertex → Prop} {i j : Vertex} (hij : i ≠ j)
    (hs : Covers up down i j) (r : Columns) {c : Heights}
    (hc : ∀ k, Allowed (up k) (down k) (c k)) :
    mix r c = pairMix (r i) (r j) (c i) (c j) := by
  have hzero : ∀ k, k ≠ i → k ≠ j → c k = 0 := by
    intro k hi hj
    have hex : ¬(up k ∨ down k) := fun h => (hs k h).elim hi hj
    rcases lt_trichotomy (c k) 0 with h | h | h
    · exact False.elim (hex (.inr ((hc k).2 h)))
    · exact h
    · exact False.elim (hex (.inl ((hc k).1 h)))
  exact Prod.ext (sum_pair_reduction hij hzero (fun k => (r k).1))
    (sum_pair_reduction hij hzero (fun k => (r k).2))

theorem cramer_solve {u w : Plane} (v : Plane) (h : det u w ≠ 0) :
    pairMix u w (det v w / det u w) (det u v / det u w) = v := by
  apply Prod.ext <;> simp only [pairMix, div_mul_eq_mul_div, ← add_div]
    <;> apply (div_eq_iff h).2 <;> unfold det <;> ring

theorem cramer_unique {u w v : Plane} {a b : ℝ} (h : det u w ≠ 0)
    (he : pairMix u w a b = v) :
    det v w / det u w = a ∧ det u v / det u w = b := by
  subst v
  constructor <;> apply (div_eq_iff h).2 <;> simp only [det, pairMix] <;> ring

/-- A test for cone membership using precisely two signed scalar coordinates. -/
theorem inCone_iff_cramer {r : Columns} {up down : Vertex → Prop}
    {i j : Vertex} (hij : i ≠ j) (hs : Covers up down i j)
    (h : det (r i) (r j) ≠ 0) (v : Plane) :
    InCone r up down v ↔
      Allowed (up i) (down i) (det v (r j) / det (r i) (r j)) ∧
      Allowed (up j) (down j) (det (r i) v / det (r i) (r j)) := by
  constructor
  · rintro ⟨c, hc, he⟩
    rw [mix_eq_pair hij hs r hc] at he
    obtain ⟨h₁, h₂⟩ := cramer_unique h he
    rw [h₁, h₂]
    exact ⟨hc i, hc j⟩
  · rintro ⟨ha, hb⟩
    let a := det v (r j) / det (r i) (r j)
    let b := det (r i) v / det (r i) (r j)
    let c : Heights := fun k => if k = i then a else if k = j then b else 0
    have hc : ∀ k, Allowed (up k) (down k) (c k) := by
      intro k
      by_cases hi : k = i
      · subst k
        simpa only [c, if_true] using ha
      by_cases hj : k = j
      · subst k
        simpa only [c, if_neg hi, if_true] using hb
      simp only [c, if_neg hi, if_neg hj]
      exact allowed_zero _ _
    refine ⟨c, hc, ?_⟩
    rw [mix_eq_pair hij hs r hc]
    simpa only [c, if_true, if_neg (Ne.symm hij), a, b] using cramer_solve v h

section Limits

variable {α : Type*} {l : Filter α}

theorem det_tendsto {u w : α → Plane} {u₀ w₀ : Plane}
    (hu : Tendsto u l (𝓝 u₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun z => det (u z) (w z)) l (𝓝 (det u₀ w₀)) :=
  (hu.fst_nhds.mul hw.snd_nhds).sub (hu.snd_nhds.mul hw.fst_nhds)

theorem eventually_not_allowed {p q : Prop} {a : α → ℝ} {a₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (h : ¬Allowed p q a₀) :
    ∀ᶠ z in l, ¬Allowed p q (a z) := by
  rcases not_and_or.mp h with h | h
  · obtain ⟨ht, hp⟩ := Classical.not_imp.mp h
    exact (ha.eventually_const_lt ht).mono fun _ hz he => hp (he.1 hz)
  · obtain ⟨ht, hq⟩ := Classical.not_imp.mp h
    exact (ha.eventually_lt_const ht).mono fun _ hz he => hq (he.2 hz)

/-- Under the two-active bound, a displacement outside the limit cone
also avoids all sufficiently close systems with the same sign restrictions. -/
theorem eventually_not_inCone {r : α → Columns} {r₀ : Columns}
    {v : α → Plane} {v₀ : Plane} {up down : Vertex → Prop}
    (hr : ∀ k, Tendsto (fun z => r z k) l (𝓝 (r₀ k)))
    (hv : Tendsto v l (𝓝 v₀)) (ha : TwoActive up down)
    (hind : Independent r₀) (hout : ¬InCone r₀ up down v₀) :
    ∀ᶠ z in l, ¬InCone (r z) up down (v z) := by
  obtain ⟨i, j, hij, hs⟩ := ha
  have hdet := hind i j hij
  have hd := det_tendsto (hr i) (hr j)
  have hne := hd.eventually_ne hdet
  rw [inCone_iff_cramer hij hs hdet] at hout
  rcases not_and_or.mp hout with hl | hr'
  · have hl' := eventually_not_allowed ((det_tendsto hv (hr j)).div hd hdet) hl
    exact (hne.and hl').mono fun z hz hin =>
      hz.2 (((inCone_iff_cramer hij hs hz.1 (v z)).mp hin).1)
  · have hr'' := eventually_not_allowed ((det_tendsto (hr i) hv).div hd hdet) hr'
    exact (hne.and hr'').mono fun z hz hin =>
      hz.2 (((inCone_iff_cramer hij hs hz.1 (v z)).mp hin).2)

/-- The limit of the two scalar equations belongs to the admitted cone.
The amplitude may tend to zero arbitrarily fast. -/
theorem inCone_of_scaled_records [l.NeBot] {r : α → Columns} {r₀ : Columns}
    {v : α → Plane} {v₀ : Plane} {up down : Vertex → Prop}
    {h : α → Heights} {δ : α → ℝ}
    (hr : ∀ k, Tendsto (fun z => r z k) l (𝓝 (r₀ k)))
    (hv : Tendsto v l (𝓝 v₀)) (ha : TwoActive up down)
    (hind : Independent r₀)
    (hh : ∀ᶠ z in l, ∀ k, Allowed (up k) (down k) (h z k))
    (hδ : ∀ᶠ z in l, 0 < δ z)
    (he : ∀ᶠ z in l, mix (r z) (fun k => h z k / δ z) = v z) :
    InCone r₀ up down v₀ := by
  by_contra hout
  have hex := eventually_not_inCone hr hv ha hind hout
  obtain ⟨z, hz, hpos, hgt, heq⟩ := (hex.and (hh.and (hδ.and he))).exists
  exact hz ⟨_, fun k => (hpos k).div_pos hgt, heq⟩

end Limits

section Records

variable {X : Type*} [TopologicalSpace X]

/-- Membership in the positive or negative side of the fixed plane
is recorded by the closure of the corresponding strict sign set. -/
def upAt (height : X → ℝ) (x : X) : Prop := x ∈ closure {y | 0 < height y}
def downAt (height : X → ℝ) (x : X) : Prop := x ∈ closure {y | height y < 0}

theorem eventually_implies_of_closed {p : X → Prop} (hp : IsClosed {x | p x}) (x : X) :
    ∀ᶠ y in 𝓝 x, p y → p x := by
  by_cases hx : p x
  · exact Eventually.of_forall fun _ _ => hx
  · have h : ∀ᶠ y in 𝓝 x, ¬p y := hp.isOpen_compl.mem_nhds hx
    exact h.mono fun _ hy hy' => (hy hy').elim

theorem eventually_allowed_at (height : X → ℝ) (x : X) :
    ∀ᶠ y in 𝓝 x, Allowed (upAt height x) (downAt height x) (height y) := by
  have hu := eventually_implies_of_closed (p := upAt height) isClosed_closure x
  have hd := eventually_implies_of_closed (p := downAt height) isClosed_closure x
  exact (hu.and hd).mono fun _ hy =>
    ⟨fun hp => hy.1 (subset_closure hp), fun hn => hy.2 (subset_closure hn)⟩

/-- Local exclusion, as used in the normal displacement argument.
The record parameter maps converge to the limiting vertices. The heights
can oscillate without any differentiability or finite-order assumption. -/
theorem eventually_no_scaled_record {Y : Type*} [TopologicalSpace Y]
    {r : X → Columns} {v : X → Plane} {x : X} {t : X → Vertex → Y}
    (height : Y → ℝ)
    (hr : ∀ k, ContinuousAt (fun y => r y k) x)
    (hv : ContinuousAt v x)
    (ht : ∀ k, ContinuousAt (fun y => t y k) x)
    (ha : TwoActive (fun k => upAt height (t x k)) (fun k => downAt height (t x k)))
    (hind : Independent (r x))
    (hout : ¬InCone (r x) (fun k => upAt height (t x k))
      (fun k => downAt height (t x k)) (v x)) :
    ∀ᶠ y in 𝓝 x, ∀ δ : ℝ, 0 < δ →
      mix (r y) (fun k => height (t y k) / δ) ≠ v y := by
  have he := eventually_not_inCone (r := r) (v := v) (l := 𝓝 x) hr hv ha hind hout
  have hsign : ∀ᶠ y in 𝓝 x, ∀ k, Allowed (upAt height (t x k))
      (downAt height (t x k)) (height (t y k)) :=
    eventually_all.mpr fun k => (ht k).tendsto.eventually (eventually_allowed_at height _)
  exact (he.and hsign).mono fun _ hy δ hδ heq =>
    hy.1 ⟨_, fun k => (hy.2 k).div_pos hδ, heq⟩

/-- Closedness of cone membership on a record space, including records
where one of the active signs disappears on nearby records. -/
theorem isClosed_inCone {r : X → Columns} {v : X → Plane}
    {up down : X → Vertex → Prop}
    (hr : ∀ k, Continuous (fun x => r x k)) (hv : Continuous v)
    (hu : ∀ k, IsClosed {x | up x k}) (hd : ∀ k, IsClosed {x | down x k})
    (ha : ∀ x, TwoActive (up x) (down x))
    (hind : ∀ x, Independent (r x)) :
    IsClosed {x | InCone (r x) (up x) (down x) (v x)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h₁ := eventually_not_inCone (r := r) (v := v) (l := 𝓝 x)
    (fun k => (hr k).continuousAt) hv.continuousAt (ha x) (hind x) hx
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ k, up y k → up x k :=
    eventually_all.mpr fun k => eventually_implies_of_closed (hu k) x
  have h₃ : ∀ᶠ y in 𝓝 x, ∀ k, down y k → down x k :=
    eventually_all.mpr fun k => eventually_implies_of_closed (hd k) x
  exact (h₁.and (h₂.and h₃)).mono fun _ hy hin => hy.1 (InCone.mono hin hy.2.1 hy.2.2)

end Records

end Tame.Displacement
