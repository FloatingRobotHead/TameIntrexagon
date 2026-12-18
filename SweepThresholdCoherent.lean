module

public import SweepThresholdTopology
public import SweepRearDiagonal
public import SweepSequence
public import SweepLimitBehind

@[expose] public section

/-!
# Limiting rear arc and actual ordered records on the same subsequence

The further extraction keeps the original line estimates and all
admitted signs. The segment exclusion is uniform in the choice of
the rear blend. For transverse frames it puts every axial intersection
of the limiting rear arc strictly behind P.
-/
namespace Tame.Ray.Box.Mixed
open Set Filter Topology ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {x y s t : ℝ}

namespace Sweep

structure Coherent (A : ScaleArray K L) (E : PlaneEquation A.P) (rev : Bool) (P : Space)
    {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple} (r : Limit p rev μ z)
    (ψ : ℕ → ℕ) (v : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ) : Prop where
  hp : 0 < p
  hs : p < 1
  fixed : ∀ i, (z i).P = P
  planeP : P ∈ A.P
  anchors : ∀ i, (z i).A ∈ A.I
  on : ∀ i, (z i).V ∈ A.P ∧ (z i).G ∈ A.P
  pos : Access K E 1 P
  danger : ∀ i, Access K E (-1) (z i).V ∨ Access K E 1 (z i).G
  mono : StrictMono ψ
  cv : Tendsto v atTop (𝓝 u)
  ord : ∀ i, if rev then StrictMono (v i) ∧ v i 5 < v i 0+1
      else StrictAnti (v i) ∧ v i 0 < v i 5+1
  a : ∀ i, K.curve (v i 0) = (z (r.φ (ψ i))).A
  q : ∀ i, K.curve (v i 1) = (z (r.φ (ψ i))).V
  w : ∀ i, K.curve (v i 2) = if rev then (z (r.φ (ψ i))).W else (z (r.φ (ψ i))).Z
  z' : ∀ i, K.curve (v i 3) = if rev then (z (r.φ (ψ i))).Z else (z (r.φ (ψ i))).W
  g : ∀ i, K.curve (v i 4) = (z (r.φ (ψ i))).G
  t : ∀ i, K.curve (v i 5) = P
  rear : RearLimit K A.J u r.W r.Z P

theorem Coherent.behind {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {ψ : ℕ → ℕ} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    (c : Coherent A E rev P r ψ v u) {l X : Space →ₗ[ℝ] ℝ}
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < area l X (longitudinal r.A r.W r.Z p) (transverse r.W r.Z rev)) :
    ∀ F ∈ K.curve '' uIcc (u 2) (u 3), X (F-P) = 0 → l (F-P) < 0 := by
  have eq {Y : Space} (h : Y ∈ A.P) : E.H Y = E.d := by
    rw [E.plane] at h
    exact h
  have off : E.H (P + E.n) ≠ E.d := by
    rw [map_add,eq c.planeP,E.normalized]
    exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
  exact r.behind c.hp c.hs c.fixed off (eq c.planeP)
    (fun _ h => eq (A.pin.right.on_plane (c.rear.band.inside h))) c.rear.rear c.rear.tip
    hl ax hd c.rear.clear

end Sweep

open Sweep

theorem Persistent.coherent (h : Persistent A E rev x y s t) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, Sample A E rev t y (p n) (z n)) →
      ∀ r : Limit (A.p m) rev (A.μ m) (fun n => reading A rev (p n) (z n)),
      ∃ ψ v u, Coherent A E rev (point K rev t) r ψ v u := by
  have off : K.curve (orientTime rev t) ∉ A.J :=
    (h.arm.outside t ⟨h.interior.1.trans_le h.interior.2.1,h.interior.2.2⟩).2
  filter_upwards [A.rear_diagonal off] with m clear k p z sample r
  let P := point K rev t
  let Z : ℕ → Triple := fun n => reading A rev (p n) (z n)
  have fixed (i) : (Z i).P = P := (sample i).pair.fixed
  have plane : P ∈ A.P := by
    rw [← fixed 0]
    exact (A.hits_on rev ⟨p 0,(sample 0).pair.first,rfl⟩ E).2
  have on (i) : (Z i).V ∈ A.P ∧ (Z i).G ∈ A.P :=
    ⟨(A.hits_on (!rev) ⟨z i,(sample i).pair.last,rfl⟩ E).2,
      (A.hits_on rev ⟨z i,(sample i).pair.last,rfl⟩ E).2⟩
  have pos : Access K E 1 P := by
    rw [← fixed 0]
    exact (access_hit rev (p 0)).mpr (sample 0).pair.positive
  have danger (i) : Access K E (-1) (Z i).V ∨ Access K E 1 (Z i).G :=
    (sample i).pair.danger.imp (access_hit (!rev) (z i)).mpr (access_hit rev (z i)).mpr
  choose w lifts ha hv hw hz hg ht using fun n => (sample (r.φ n)).pair.lifted h
  obtain ⟨u,ψ,mono,cv,_⟩ := extract_turn w (fun n => (lifts n).bounds)
  let v := w ∘ ψ
  have data (i) : Sweep.Lifted A m rev P (v i) := lifts (ψ i)
  have ew (i) : K.curve (v i 2) =
      if rev then (Z (r.φ (ψ i))).W else (Z (r.φ (ψ i))).Z := by
    rw [show K.curve (v i 2) = _ from hw (ψ i)]
    cases rev <;> rfl
  have ez (i) : K.curve (v i 3) =
      if rev then (Z (r.φ (ψ i))).Z else (Z (r.φ (ψ i))).W := by
    rw [show K.curve (v i 3) = _ from hz (ψ i)]
    cases rev <;> rfl
  obtain ⟨diff,exclude⟩ := clear v u cv (fun i => (data i).bounds)
    (fun i => (data i).arc) (fun i => (data i).growth)
  obtain ⟨hp,hs,_⟩ := A.sizes m 0
  have small : A.p m < 1 := by linarith only [hs]
  refine ⟨ψ,v,u,hp,small,fixed,plane,fun i => (A.pin.ends _ _ (sample i).pair.last).1,
    on,pos,danger,mono,cv,fun i => (data i).ord,fun i => ha (ψ i),fun i => hv (ψ i),
    ew,ez,fun i => hg (ψ i),fun i => ht (ψ i),?_⟩
  exact rear_of_lifts r hp small fixed mono cv data (fun i => hv (ψ i)) ew ez
    (fun i => hg (ψ i)) diff exclude

end
end Tame.Ray.Box.Mixed
