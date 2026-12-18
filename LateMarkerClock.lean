module

public import FiveSample

@[expose] public section

/-!
# Five actual times before the front coalescence

When U is selected, retain U rather than A at the front. The two
selected indices cannot both occupy this position. Both signed
departures and all three planar neighborhoods are present in the
projected records themselves.
-/
namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section

def fiveProjection (i j : Fin 6) (b : Fin 6) : Fin 6 :=
  if b = 0 ∧ (i = 1 ∨ j = 1) then 1 else b

private theorem select_projection (i j : Fin 6) (rev : Bool)
    (ij : i < j) (ne : ¬(i = 1 ∧ j = 4)) :
    fiveProjection i j (fiveIdx rev (slot (readLabel rev i))) = modelToCyclic i ∧
    fiveProjection i j (fiveIdx rev (slot (readLabel rev j))) = modelToCyclic j := by
  revert ne ij rev j i
  decide

private theorem actual_side {K : Knot} {P : Set Space} (E : PlaneEquation P)
    {s t u : ℝ} (eq : u = t ∨ u = t+1)
    (h : Displacement.upAt (fun x => s * (E.H (K.curve x) - E.d)) t) :
    ∃ᶠ x in 𝓝 u, 0 < s * (E.H (K.curve x) - E.d) := by
  have freq : ∃ᶠ x in 𝓝 t, 0 < s * (E.H (K.curve x) - E.d) :=
    mem_closure_iff_frequently.mp h
  rcases eq with rfl|rfl
  · exact freq
  intro no
  have conv := (show Continuous (fun y : ℝ => y+1) by fun_prop).tendsto t
  obtain ⟨y,hy,contra⟩ := (freq.and_eventually (conv.eventually no)).exists
  change ¬ 0 < s * (E.H (K.curve (y+1)) - E.d) at contra
  rw [K.periodic y] at contra
  exact contra hy

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def actualFive (rev : Bool) (k : ℕ) :=
  fiveTimes (A.clock6 (c.z (c.φ k)) ∘ fiveProjection c.i c.j) rev

theorem actual_conv (rev : Bool) :
    Tendsto (c.actualFive rev) atTop (𝓝 (fiveTimes c.t rev)) := by
  have lim : Tendsto (fun k => A.clock6 (c.z (c.φ k)) ∘ fiveProjection c.i c.j)
      atTop (𝓝 c.t) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have e : c.t (fiveProjection c.i c.j i) = c.t i := by
      unfold fiveProjection
      split
      · next h => rw [h.1,c.collapse]
      · rfl
    exact e ▸ c.time_limit (fiveProjection c.i c.j i)
  exact ((fiveTimes_continuous rev).tendsto c.t).comp lim

theorem actual_plane (rev : Bool) (k : ℕ) (b : Fin 5) :
    E.H (K.curve (c.actualFive rev k b)) = E.d := by
  unfold actualFive
  rw [curve_fiveTimes]
  have on := ((A.pin.universal _ E).1 (c.z (c.φ k)) (c.signed k).1).1
    (fiveProjection c.i c.j (fiveIdx rev b))
  rw [E.plane] at on
  exact on

def Selected (rev : Bool) (k : ℕ) : Prop :=
  let q := c.actualFive rev k
  let t := A.clock6 (c.z (c.φ k))
  ∀ b, b = c.i ∨ b = c.j →
    q (slot (readLabel rev b)) = t (modelToCyclic b) ∨
      q (slot (readLabel rev b)) = t (modelToCyclic b) + 1

theorem selected (ht : c.lateTrim) (rev : Bool) (k : ℕ) : c.Selected rev k := by
  obtain ⟨l,r⟩ := select_projection c.i c.j rev c.limiting_signs.1 (c.not_front_pair ht)
  unfold Selected
  intro q t b hb
  have e : fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b))) = modelToCyclic b :=
    hb.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r)
  change t (fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b)))) +
    (if rev ∧ slot (readLabel rev b) = 0 then 1 else 0) = _ ∨
    t (fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b)))) +
    (if rev ∧ slot (readLabel rev b) = 0 then 1 else 0) = _
  rw [e]; split <;> simp

theorem selected_curve (ht : c.lateTrim) (rev : Bool) (k : ℕ)
    {b : Fin 6} (hb : b = c.i ∨ b = c.j) :
    K.curve (c.actualFive rev k (slot (readLabel rev b))) =
      K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic b)) := by
  rcases c.selected ht rev k b hb with eq|eq
  · rw [eq]
  · rw [eq,K.periodic]

def ActualSigns (rev : Bool) (k : ℕ) : Prop :=
  let q := c.actualFive rev k
  (∃ᶠ x in 𝓝 (q (slot (readLabel rev c.i))),
      0 < (a * Model.orient c.i) * (E.H (K.curve x) - E.d)) ∧
    (∃ᶠ x in 𝓝 (q (slot (readLabel rev c.j))),
      0 < (other * Model.orient c.j) * (E.H (K.curve x) - E.d))

theorem actual_signs (ht : c.lateTrim) (rev : Bool) (k : ℕ) : c.ActualSigns rev k := by
  obtain ⟨_,_,si,sj⟩ := c.signed k
  exact ⟨actual_side E (c.selected ht rev k _ (.inl rfl)) si,
    actual_side E (c.selected ht rev k _ (.inr rfl)) sj⟩

theorem actual_interiors (ht : c.lateTrim) (o : c.ordered) (rev : Bool) :
    ∀ᶠ k in atTop, ∀ b, b ≠ slot (readLabel rev c.i) → b ≠ slot (readLabel rev c.j) →
      c.actualFive rev k b ∈ interior (K.curve ⁻¹' A.P) := by
  filter_upwards [(c.actual_conv rev).eventually (fiveOrder o rev).stable] with k ord b bi bj
  let u := fiveProjection c.i c.j (fiveIdx rev b)
  have eq : K.curve (c.actualFive rev k b) = K.curve (A.clock6 (c.z (c.φ k)) u) :=
    curve_fiveTimes _ _ _ _
  have ui : u ≠ modelToCyclic c.i := by
    intro e
    apply bi
    apply ord.injective K
    simp only [Function.comp_apply,eq,c.selected_curve ht rev k (.inl rfl),e]
  have uj : u ≠ modelToCyclic c.j := by
    intro e
    apply bj
    apply ord.injective K
    simp only [Function.comp_apply,eq,c.selected_curve ht rev k (.inr rfl),e]
  obtain ⟨inside,ij,si,sj⟩ := c.signed k
  obtain ⟨on,sparse⟩ := (A.pin.universal _ E).1 (c.z (c.φ k)) inside
  have cp := listed_closed A.pin.listed
  have inactive : K.curve (c.actualFive rev k b) ∉ K.activeImage A.P := by
    rw [eq]
    exact sparse _ _ u (modelToCyclic_injective.ne ij.ne) ui.symm uj.symm
      (side_active cp E (on _) si) (side_active cp E (on _) sj)
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq cp] at inactive
  have mem : K.curve (c.actualFive rev k b) ∈ A.P := by rw [eq]; exact on _
  exact by_contra fun h => inactive ⟨mem,h⟩

end ScaleArray.Cluster
end
end Tame.Ray.Box
