module
public import ArrInj

/-!
# The boundary is a full subcomplex of the sign-face triangulation

The directions from an interior point y toward points x satisfying
label x ⊆ label y retain the signs of x until they reach y. Thus the
entire open star of the face of y lies in the region. This proves
downward closure of the frontier and identifies it by its vertices.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Function Filter
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

theorem labels_near (x : R3) :
    ∀ᶠ z in 𝓝 x, A.label z ⊆ A.label x := by
  have weak : ∀ᶠ z in 𝓝 x, ∀ j : J,
      (0 ≤ (A.test j).eval z → 0 ≤ (A.test j).eval x) ∧
      ((A.test j).eval z ≤ 0 → (A.test j).eval x ≤ 0) := by
    apply eventually_all.mpr
    intro j
    rcases lt_trichotomy ((A.test j).eval x) 0 with h|h|h
    · have near : ∀ᶠ z in 𝓝 x, (A.test j).eval z < 0 :=
        (A.test j).eval_cont.continuousAt (isOpen_Iio.mem_nhds h)
      exact near.mono (fun _ hz => ⟨fun a => (hz.not_ge a).elim,fun _ => h.le⟩)
    · exact Eventually.of_forall (fun _ => ⟨fun _ => h.ge,fun _ => h.le⟩)
    have near : ∀ᶠ z in 𝓝 x, 0 < (A.test j).eval z :=
      (A.test j).eval_cont.continuousAt (isOpen_Ioi.mem_nhds h)
    exact near.mono (fun _ hz => ⟨fun _ => h.le,fun a => (hz.not_ge a).elim⟩)
  exact weak.mono (fun _ h => A.sub_iff.mpr ⟨fun j => (h j).1,fun j => (h j).2⟩)

theorem interior_star {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ A.region := by
  let f := fun t : ℝ => (1-t) • y + t • x
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ A.region :=
    c.continuousWithinAt (mem_interior_iff_mem_nhds.mp (by simpa [f] using inside))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,h,lo,hi⟩ := (near.and (pos.and small)).exists
  have ge := A.sub_iff.mp sub
  have eq (j) : (A.test j).eval (f t) =
      (1-t)*(A.test j).eval y + t*(A.test j).eval x :=
    (A.test j).eval_mix _ _ (by ring)
  apply A.saturated _ h
  · intro j p
    rw [eq] at p
    by_contra! n
    have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi.le) (ge.2 j n.le)
    exact (add_neg_of_nonpos_of_neg q (mul_neg_of_pos_of_neg lo n)).not_ge p
  intro j p
  rw [eq] at p
  by_contra! n
  have q := mul_nonneg (sub_nonneg.mpr hi.le) (ge.1 j n.le)
  exact (add_pos_of_nonneg_of_pos q (mul_pos lo n)).not_ge p

theorem interior_of_sub {x y : R3} (inside : y ∈ interior A.region)
    (sub : A.label x ⊆ A.label y) : x ∈ interior A.region :=
  mem_interior_iff_mem_nhds.mpr ((A.labels_near x).mono
    (fun _ h => A.interior_star inside (h.trans sub)))

theorem point_interior_iff {u : A.V → ℝ} (h : A.Coords u) :
    A.point u ∈ interior A.region ↔ ∃ i, u i ≠ 0 ∧ A.center i ∈ interior A.region := by
  obtain ⟨i,hi,m,s⟩ := A.point_label h
  constructor
  · intro a
    exact ⟨i,hi,A.interior_of_sub a (by rw [m,A.center_label])⟩
  rintro ⟨j,hj,a⟩
  exact A.interior_of_sub a (by rw [m,A.center_label]; exact s _ hj)

theorem boundary_faces (x y : ↥A.K.points)
    (hx : A.point x.val ∉ interior A.region)
    (sub : ∀ i, x.val i = 0 → y.val i = 0) :
    A.point y.val ∉ interior A.region := by
  intro hy
  obtain ⟨j,hj,a⟩ := (A.point_interior_iff (u := y.val) y.property).mp hy
  exact hx ((A.point_interior_iff (u := x.val) x.property).mpr ⟨j,mt (sub j) hj,a⟩)

end
end WeakSakuma.Arrangement
end
