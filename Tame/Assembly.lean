module

public import Tame.Lift
public import Tame.Realization

@[expose] public section

/-!
# From three signed columns to an inscribed trefoil

The input trefoil here is the *model*, prior to projection, and may be
independent of the knot. The planar knot points themselves do not have to
form an embedded polygon. Only the three signs used in the dependence
must occur arbitrarily close to their designated parameters.
-/
namespace Tame.Lift
open Model Filter Topology
noncomputable section

theorem Transverse.inPlane {P : Fin 6 → Space} {n : Space} {i j k : Fin 6}
    (span : Transverse P n i j k) {H : Space →ₗ[ℝ] ℝ} (hn : H n = 1)
    {a : ℝ} (hp : ∀ r, H (P r) = a) (l : Fin 6) : InPlane P i j k l := by
  unfold Transverse at span
  rw [Set.pair_comm (P k - P i) n, Set.insert_comm (P j - P i) n] at span
  have mem : P l - P i ∈ Submodule.span ℝ {n, P j - P i, P k - P i} := by
    rw [span]; exact Submodule.mem_top
  obtain ⟨c,z,hz,eq⟩ := Submodule.mem_span_insert.mp mem
  have hz' : H z = 0 := by
    obtain ⟨b,d,eq'⟩ := Submodule.mem_span_pair.mp hz
    rw [← eq']; simp [hp]
  have hc := congrArg H eq
  simp [hp,hn,hz'] at hc
  unfold InPlane
  rw [eq, ← hc, zero_smul, zero_add]
  exact hz

/-- Plane data for an affine projection of the model onto six points of K.
All labels except the traversal parameters t are in column order. -/
structure Record (K : Knot) (p : ℝ) (v w : Point) where
  t : Fin 6 → ℝ
  ord : StrictMono t
  width : t 5 < t 0 + 1
  P : Fin 6 → Space
  at_time : ∀ r, P (cyclicIndex r) = K.curve (t r)
  f : Space →ᵃ[ℝ] Space
  projection : ∀ r, f (modelSpaceVertex p v w r) = P r
  H : Space →ₗ[ℝ] ℝ
  a : ℝ
  n : Space
  unit : H n = 1
  plane : ∀ r, H (P r) = a

def ModelTrefoil (p : ℝ) (v w : Point) : Prop :=
  TrefoilHexagon (fun r => modelSpaceVertex p v w (cyclicIndex r))

namespace Record
variable {K : Knot} {p b d : ℝ} {v w : Point} (R : Record K p v w)

def Occurs (r : Fin 6) (s : ℝ) : Prop :=
  ∃ᶠ x in 𝓝 (R.t r), 0 < (R.H (K.curve x) - R.a) * s

theorem realize {h : Fin 6 → ℝ} (model : ModelTrefoil p v w)
    (hb : b ≠ 0) (hd : d ≠ 0) (ker : kernel (changed p b d v w) h)
    (signs : ∀ r, h (cyclicIndex r) ≠ 0 → R.Occurs r (h (cyclicIndex r)))
    {i j k l : Fin 6} (hi : h i = 0) (hj : h j = 0) (hk : h k = 0) (hl : h l ≠ 0)
    (span : Transverse R.P R.n i j k) : HasTrefoilHexagon K := by
  obtain ⟨e,he⟩ := of_kernel hb hd ker R.f R.n R.projection hi hj hk hl span
    (span.inPlane R.unit R.plane l)
  apply Realization.realize_lift K R.t R.ord R.width R.H R.a R.n R.unit
    (fun r => by rw [← R.at_time]; exact R.plane _) (h ∘ cyclicIndex) signs
  unfold ModelTrefoil at model
  simpa only [Function.comp_def,he,R.at_time] using model.affine e

/-- A signed dependence supported on three contacts, with a noncollinear
complement, suffices. No isolation assumption on any contact is needed. -/
theorem of_dependence (model : ModelTrefoil p v w) (hb : b ≠ 0) (hd : d ≠ 0)
    {sg : Fin 6 → ℝ} {u y z : Fin 6}
    (D : Dependence (changed p b d v w) sg u y z)
    (signs : ∀ r, cyclicIndex r ∈ ({u,y,z} : Set (Fin 6)) → R.Occurs r (sg (cyclicIndex r)))
    {i j k : Fin 6} (fixed : ∀ x ∈ ({i,j,k} : Set (Fin 6)), x ∉ ({u,y,z} : Set (Fin 6)))
    (span : Transverse R.P R.n i j k) : HasTrefoilHexagon K := by
  have zero (x : Fin 6) (hx : x ∉ ({u,y,z} : Set (Fin 6))) : D.height x = 0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
    exact D.support x hx.1 hx.2.1 hx.2.2
  refine R.realize model hb hd D.kernel ?_ (zero i (fixed i (by simp)))
    (zero j (fixed j (by simp))) (zero k (fixed k (by simp))) D.ne_u span
  intro r h
  obtain ⟨c,hc,e⟩ := D.same_sign _ h
  apply (signs r (by by_contra hf; exact h (zero _ hf))).mono
  intro s hs
  rw [e,mul_left_comm]
  exact mul_pos hc hs
end Record
end
end Tame.Lift
