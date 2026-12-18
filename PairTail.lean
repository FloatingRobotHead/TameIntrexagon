module

public import PairedExit

@[expose] public section

/-! A single choice of lifts for the whole row. Extracting later keeps
the same lifts, so compactness can control both members of a pair. -/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {x y s t : ℝ}

structure RowLifts (A : ScaleArray K L) (E : PlaneEquation A.P) (m : ℕ)
    (rev : Bool) (z : ℕ → Triple) (P : Space) (v : ℕ → Fin 6 → ℝ) : Prop where
  fixed : ∀ n, (z n).P = P
  planeP : P ∈ A.P
  on : ∀ n, (z n).V ∈ A.P ∧ (z n).G ∈ A.P
  pos : Access K E 1 P
  danger : ∀ n, Access K E (-1) (z n).V ∨ Access K E 1 (z n).G
  data : ∀ n, Lifted A m rev P (v n)
  a : ∀ n, K.curve (v n 0) = (z n).A
  q : ∀ n, K.curve (v n 1) = (z n).V
  w : ∀ n, K.curve (v n 2) = if rev then (z n).W else (z n).Z
  z' : ∀ n, K.curve (v n 3) = if rev then (z n).Z else (z n).W
  g : ∀ n, K.curve (v n 4) = (z n).G
  clear : ∀ (w : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ), Tendsto w atTop (𝓝 u) →
    (∀ n, Lifted A m rev P (w n)) → u 2 ≠ u 3 ∧
      ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
      ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F

theorem rows (h : Persistent A E rev x y s t) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, Sample A E rev t y (p n) (z n)) →
      ∃ v, RowLifts A E m rev (fun n => reading A rev (p n) (z n)) (point K rev t) v := by
  have off : K.curve (orientTime rev t) ∉ A.J :=
    (h.arm.outside t ⟨h.interior.1.trans_le h.interior.2.1,h.interior.2.2⟩).2
  filter_upwards [A.rear_diagonal off] with m clear k p z sample
  let Z : ℕ → Triple := fun n => reading A rev (p n) (z n)
  have fixed (i) : (Z i).P = point K rev t := (sample i).pair.fixed
  choose v data ha hv hw hz hg ht using fun n => (sample n).pair.lifted h
  refine ⟨v,fixed,?_,?_,?_,?_,data,ha,hv,?_,?_,hg,?_⟩
  · rw [←fixed 0]
    exact (A.hits_on rev ⟨p 0,(sample 0).pair.first,rfl⟩ E).2
  · exact fun i => ⟨(A.hits_on (!rev) ⟨z i,(sample i).pair.last,rfl⟩ E).2,
      (A.hits_on rev ⟨z i,(sample i).pair.last,rfl⟩ E).2⟩
  · rw [←fixed 0]
    exact (access_hit rev (p 0)).mpr (sample 0).pair.positive
  · exact fun i => (sample i).pair.danger.imp
      (access_hit (!rev) (z i)).mpr (access_hit rev (z i)).mpr
  · intro i
    rw [hw i]
    cases rev <;> rfl
  · intro i
    rw [hz i]
    cases rev <;> rfl
  exact fun w u cv d => clear w u cv (fun i => (d i).bounds) (fun i => (d i).arc)
    (fun i => (d i).growth)

theorem RowLifts.coherent (h : RowLifts A E m rev z P v) {k : ℕ → ℕ}
    (r : Limit (A.p m) rev (A.μ m ∘ k) (z ∘ k)) :
    ∃ ψ u, Coherent A E rev P r ψ (v ∘ k ∘ r.φ ∘ ψ) u := by
  obtain ⟨u,ψ,mono,cv,_⟩ := extract_turn (v ∘ k ∘ r.φ) (fun n => (h.data _).bounds)
  let w := v ∘ k ∘ r.φ ∘ ψ
  have data (i) : Lifted A m rev P (w i) := h.data _
  obtain ⟨diff,exclude⟩ := h.clear w u cv data
  obtain ⟨hp,hs,_⟩ := A.sizes m 0
  have small : A.p m < 1 := by linarith only [hs]
  have anchors (i) : (z (k i)).A ∈ A.I := (h.a _ ▸ (h.data (k i)).first)
  refine ⟨ψ,u,hp,small,fun i => h.fixed _,h.planeP,anchors,fun i => h.on _,h.pos,
    fun i => h.danger _,mono,cv,fun i => (data i).ord,fun i => h.a _,fun i => h.q _,
    fun i => h.w _,fun i => h.z' _,fun i => h.g _,fun i => (data i).last,?_⟩
  exact rear_of_lifts r hp small (fun i => h.fixed _) mono cv data (fun i => h.q _)
    (fun i => h.w _) (fun i => h.z' _) (fun i => h.g _) diff exclude

end
end Tame.Ray.Box.Mixed.Sweep
