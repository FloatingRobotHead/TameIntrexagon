module

public import ConeLimit

@[expose] public section

/-!
# Exact vanishing for reflected records

The neighborhood is uniform over all sign choices at all six positions.
Only the zero set of each height enters the proof.
-/
namespace Tame.Displacement
open Set Filter Topology
noncomputable section

theorem vanishing_pair {r : Columns} {i j : Vertex} {q : Heights} (ne : i ≠ j)
    (d : det (r i) (r j) ≠ 0) (support : ∀ k, q k ≠ 0 → k = i ∨ k = j)
    (zero : mix r q = 0) : ∀ k, q k = 0 := by
  let p (k : Vertex) := k = i ∨ k = j
  have cov : Covers p p i j := fun _ h => h.elim id id
  have al : ∀ k, Allowed (p k) (p k) (q k) :=
    fun k => ⟨fun a => support k a.ne',fun a => support k a.ne⟩
  rw [mix_eq_pair ne cov r al] at zero
  obtain ⟨qi,qj⟩ := cramer_unique d zero
  intro k
  by_contra nk
  rcases support k nk with rfl | rfl
  · exact nk (by simpa [det] using qi.symm)
  exact nk (by simpa [det] using qj.symm)

theorem nearby_vanishing {α : Type*} {l : Filter α} {r : α → Columns}
    {r₀ : Columns} {h : α → Heights} {up down : Vertex → Prop}
    (hr : ∀ k, Tendsto (fun y => r y k) l (𝓝 (r₀ k)))
    (ha : TwoActive up down) (ind : Independent r₀)
    (ah : ∀ᶠ y in l, ∀ k, Allowed (up k) (down k) (h y k)) :
    ∀ᶠ y in l, ∀ q : Heights, (∀ k, q k = 0 ↔ h y k = 0) →
      mix (r y) q = 0 → ∀ k, q k = 0 ∧ h y k = 0 := by
  obtain ⟨i,j,ne,cov⟩ := ha
  filter_upwards [ah, (det_tendsto (hr i) (hr j)).eventually_ne (ind i j ne)]
    with y allowed detne q zeros eq
  have supp (k) (nq : q k ≠ 0) : k = i ∨ k = j := by
    apply cov k
    have nh := mt (zeros k).mpr nq
    rcases lt_or_gt_of_ne nh with neg | pos
    · exact Or.inr ((allowed k).2 neg)
    exact Or.inl ((allowed k).1 pos)
  have v := vanishing_pair ne detne supp eq
  exact fun k => ⟨v k,(zeros k).mp (v k)⟩

end
end Tame.Displacement

namespace Tame.Ray.Box.ConeTest
open Displacement Filter Topology Set Split
noncomputable section
variable {K : Knot} (D : ConeTest K)

theorem reflect_vanish {P : Set Space} (A : PlaneEquation P) {x : D.S}
    (r : D.Real x.val) (on : ∀ i, K.curve (timesOf D.hw D.hs x.val i) ∈ P)
    (sp : SparseSix K (timesOf D.hw D.hs x.val) P) :
    ∀ᶠ z in 𝓝 x.val, ∀ q : Heights,
      (∀ k, |q k| = |A.H (K.curve (D.time z k)) - A.d|) →
      mix (D.cols z) q = 0 → ∀ k, q k = 0 ∧ K.curve (D.time z k) ∈ P := by
  let h (t : ℝ) := A.H (K.curve t) - A.d
  have good := nearby_vanishing (l := 𝓝 x.val) (r := D.cols) (r₀ := D.cols x.val)
    (h := fun z k => h (D.time z k)) (fun k => (D.cols_cont_at r k).tendsto)
    (cone_two_active A.plane on sp modelToCyclic modelToCyclic_injective)
    (D.cols_independent r) (eventually_all.mpr fun k =>
      ((D.time_cont k).tendsto x.val).eventually (eventually_allowed_at h _))
  filter_upwards [good] with z hz q absq eq k
  have zeros (i) : q i = 0 ↔ h (D.time z i) = 0 := by
    rw [← abs_eq_zero,absq i,abs_eq_zero]
  obtain ⟨zero,original⟩ := hz q zeros eq k
  exact ⟨zero,by rw [A.plane]; exact sub_eq_zero.mp original⟩

end
end Tame.Ray.Box.ConeTest
