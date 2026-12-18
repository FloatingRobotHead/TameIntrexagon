module
public import RegularPoint

/-!
# Propagating membership through an affine sign face

From a regular point, the segment to any point obeying the same weak
inequalities stays in the same unique plane and off the marked lines
until its far endpoint. Relative openness and closedness propagate
membership along the segment. A nearby regular point can be chosen
without changing any strict signs, which handles all remaining points.
-/
@[expose] public section
namespace WeakSakuma
open Set Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {P L : Set (AffineSubspace ℝ E)} {J : Type} {test : J → AffineTest E}

private theorem zero_on_half_segment {u v t : ℝ} (lo : 0 ≤ t) (hi : t < 1)
    (pos : 0 ≤ u → 0 ≤ v) (neg : u ≤ 0 → v ≤ 0) :
    (1-t)*u + t*v = 0 ↔ u = 0 := by
  rcases lt_trichotomy u 0 with h|h|h
  · have n := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) h)
      (mul_nonpos_of_nonneg_of_nonpos lo (neg h.le))
    exact iff_of_false n.ne h.ne
  · have z := le_antisymm (neg h.le) (pos h.ge)
    simp [z,h]
  · have p := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) h)
      (mul_nonneg lo (pos h.le))
    exact iff_of_false p.ne' h.ne'

private theorem regular_half_segment
    (tests : ∀ a ∈ P ∪ L, ∃ U : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ U, (test j).eval x = 0)
    {x y : E} {p : AffineSubspace ℝ E} (h : PlaneRegular P L x p)
    (pos : ∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y)
    (neg : ∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    PlaneRegular P L ((1-t) • x + t • y) p := by
  have same (a) (ha : a ∈ P ∪ L) : (1-t) • x + t • y ∈ a ↔ x ∈ a := by
    obtain ⟨U,eq⟩ := tests a ha
    rw [eq,eq]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    rw [AffineTest.eval_mix _ x y (sub_add_cancel _ _)]
    exact zero_on_half_segment ht.1 ht.2 (pos j) (neg j)
  obtain ⟨hp,hx,uniq,off⟩ := h
  exact ⟨hp,(same p (.inl hp)).mpr hx,
    fun q hq m => uniq q hq ((same q (.inl hq)).mp m),
    fun l hl m => off l hl ((same l (.inr hl)).mp m)⟩

private theorem regular_path_closed
    (closed : IsClosed S)
    (op : ∀ x ∈ S, ∀ p, PlaneRegular P L x p → S ∈ 𝓝[↑p] x)
    {p : AffineSubspace ℝ E} {f : ℝ → E} (cf : Continuous f) (start : f 0 ∈ S)
    (path : ∀ t ∈ Ico (0:ℝ) 1, PlaneRegular P L (f t) p) :
    f 1 ∈ S := by
  letI : PreconnectedSpace ↥(Ico (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  let g : ↥(Ico (0:ℝ) 1) → E := fun t => f t.val
  have cg : Continuous g := cf.comp continuous_subtype_val
  have inside (t : ↥(Ico (0:ℝ) 1)) : g t ∈ p :=
    (path t.val t.property).2.1
  have open' : IsOpen (g ⁻¹' S) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t h
    have tg : Tendsto g (𝓝 t) (𝓝[(↑p : Set E)] (g t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cg.continuousAt,Eventually.of_forall inside⟩
    exact tg (op _ h p (path t.val t.property))
  have all : g ⁻¹' S = univ :=
    IsClopen.eq_univ ⟨closed.preimage cg,open'⟩ ⟨⟨0,le_rfl,zero_lt_one⟩,start⟩
  have sub : Ico (0:ℝ) 1 ⊆ f ⁻¹' S := by
    intro t ht
    exact (show (⟨t,ht⟩ : ↥(Ico (0:ℝ) 1)) ∈ g ⁻¹' S by rw [all]; exact mem_univ _)
  have ext := closure_minimal sub (closed.preimage cf)
  rw [closure_Ico zero_ne_one] at ext
  exact ext ⟨zero_le_one,le_rfl⟩

theorem saturated_of_regular [FiniteDimensional ℝ E] [Fintype J]
    (closed : IsClosed S) (dense : S ⊆ closure {x ∈ S | ∃ p, PlaneRegular P L x p})
    (op : ∀ x ∈ S, ∀ p, PlaneRegular P L x p → S ∈ 𝓝[↑p] x)
    (tests : ∀ a ∈ P ∪ L, ∃ U : Set J, ∀ x, x ∈ a ↔ ∀ j ∈ U, (test j).eval x = 0) :
    ∀ x ∈ S, ∀ y : E,
      (∀ i, 0 ≤ (test i).eval x → 0 ≤ (test i).eval y) →
      (∀ i, (test i).eval x ≤ 0 → (test i).eval y ≤ 0) → y ∈ S := by
  intro x hx y pos neg
  have near : ∀ᶠ z in 𝓝 x, ∀ j,
      (0 ≤ (test j).eval z → 0 ≤ (test j).eval y) ∧
      ((test j).eval z ≤ 0 → (test j).eval y ≤ 0) := by
    apply eventually_all.mpr
    intro j
    have c := (test j).eval_cont.continuousAt (x := x)
    rcases lt_trichotomy ((test j).eval x) 0 with h|h|h
    · exact (c.eventually (gt_mem_nhds h)).mono fun _ g =>
        ⟨fun ge => (g.not_ge ge).elim,fun _ => neg j h.le⟩
    · exact Eventually.of_forall fun _ => ⟨fun _ => pos j h.ge,fun _ => neg j h.le⟩
    exact (c.eventually (lt_mem_nhds h)).mono fun _ g =>
      ⟨fun _ => pos j h.le,fun le => (g.not_ge le).elim⟩
  obtain ⟨z,hz,mem,p,reg⟩ := mem_closure_iff_nhds.mp (dense hx) _ near
  let f : ℝ → E := fun t => (1-t) • z + t • y
  have cf : Continuous f := by unfold f; fun_prop
  have start : f 0 ∈ S := by simpa [f] using mem
  have path : ∀ t ∈ Ico (0:ℝ) 1, PlaneRegular P L (f t) p :=
    regular_half_segment tests reg (fun j => (hz j).1) (fun j => (hz j).2)
  simpa [f] using regular_path_closed closed op cf start path

end
end WeakSakuma
end
