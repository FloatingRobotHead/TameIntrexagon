module

public import Tame.Statement
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Keeping a compact part of the rear section in the six-point order

The rear endpoints may coalesce. Clamp a given limiting time to the
moving interval to keep all intermediate points in the closed section.
A strict buffer from the two adjacent contacts then lets the same
compact set serve every sufficiently close tuple.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology
noncomputable section
variable {K : Knot} {J : Set Space} {u : Fin 6 → ℝ} {v : ℕ → Fin 6 → ℝ}

/-- A fixed compact connected set, with a usable time lift between
the two contacts of every sufficiently close six-tuple. -/
structure RearBand (K : Knot) (J : Set Space) (u : Fin 6 → ℝ) (C : Set Space) : Prop where
  compact : IsCompact C
  connected : IsPreconnected C
  inside : C ⊆ J
  lift : ∀ᶠ w : Fin 6 → ℝ in 𝓝 u, ∀ F ∈ C, ∃ f ∈ uIoo (w 1) (w 4), K.curve f = F

theorem band_of_interval {a b : ℝ} (ha : a ∈ uIoo (u 1) (u 4))
    (hb : b ∈ uIoo (u 1) (u 4))
    (inside : ∀ f ∈ uIcc a b, K.curve f ∈ J) :
    RearBand K J u (K.curve '' uIcc a b) := by
  refine ⟨isCompact_uIcc.image K.continuous,
    isPreconnected_uIcc.image K.curve K.continuous.continuousOn,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact inside t ht
  have lo : Continuous (fun w : Fin 6 → ℝ => min (w 1) (w 4)) :=
    (continuous_apply _).min (continuous_apply _)
  have hi : Continuous (fun w : Fin 6 → ℝ => max (w 1) (w 4)) :=
    (continuous_apply _).max (continuous_apply _)
  have l := (lo.tendsto u).eventually_lt_const (lt_min ha.1 hb.1)
  have r := (hi.tendsto u).eventually_const_lt (max_lt ha.2 hb.2)
  filter_upwards [l,r] with w left right
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f,⟨lt_of_lt_of_le left hf.1,lt_of_le_of_lt hf.2 right⟩,rfl⟩

/-- Membership in the closed section persists on the entire limiting
arc, including endpoints and the case of a degenerate interval. -/
theorem rear_limit (cv : Tendsto v atTop (𝓝 u)) (closed : IsClosed J)
    (arc : ∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ J) :
    ∀ f ∈ uIcc (u 2) (u 3), K.curve f ∈ J := by
  intro f hf
  let clamp (w : Fin 6 → ℝ) := max (min (w 2) (w 3)) (min f (max (w 2) (w 3)))
  have cont : Continuous clamp := ((continuous_apply 2).min (continuous_apply 3)).max
    (continuous_const.min ((continuous_apply 2).max (continuous_apply 3)))
  have eq : clamp u = f := by
    unfold clamp
    rw [min_eq_left hf.2,max_eq_right hf.1]
  have lim := (K.continuous.comp cont).continuousAt.tendsto.comp cv
  have hit : K.curve (clamp u) ∈ J := closed.mem_of_tendsto lim (Eventually.of_forall fun n =>
    arc n _ ⟨le_max_left _ _,max_le min_le_max (min_le_right _ _)⟩)
  rwa [eq] at hit

theorem band_of_limit {rev : Bool} (cv : Tendsto v atTop (𝓝 u))
    (ord : ∀ n, if rev then StrictMono (v n) ∧ v n 5 < v n 0 + 1
      else StrictAnti (v n) ∧ v n 0 < v n 5 + 1)
    (closed : IsClosed J)
    (arc : ∀ n, ∀ f ∈ uIcc (v n 2) (v n 3), K.curve f ∈ J)
    (sep : ∀ F ∈ K.curve '' uIcc (u 2) (u 3), F ≠ K.curve (u 1) ∧ F ≠ K.curve (u 4)) :
    RearBand K J u (K.curve '' uIcc (u 2) (u 3)) := by
  have ct (i : Fin 6) := tendsto_pi_nhds.mp cv i
  have mid (i : Fin 6) (hi : i = 2 ∨ i = 3) : u i ∈ uIoo (u 1) (u 4) := by
    have li : (1:Fin 6) < i := by rcases hi with rfl|rfl <;> decide
    have ir : i < (4:Fin 6) := by rcases hi with rfl|rfl <;> decide
    have hi' : u i ∈ uIcc (u 2) (u 3) := by
      rcases hi with rfl|rfl
      · exact left_mem_uIcc
      exact right_mem_uIcc
    obtain ⟨l,r⟩ := sep _ (mem_image_of_mem _ hi')
    cases rev
    · have a := le_of_tendsto_of_tendsto (ct i) (ct 1)
        (Eventually.of_forall fun n => ((ord n).1 li).le)
      have b := le_of_tendsto_of_tendsto (ct 4) (ct i)
        (Eventually.of_forall fun n => ((ord n).1 ir).le)
      exact ⟨(min_le_right _ _).trans_lt (b.lt_of_ne (fun e => r (congrArg _ e.symm))),
        (a.lt_of_ne (fun e => l (congrArg _ e))).trans_le (le_max_left _ _)⟩
    have a := le_of_tendsto_of_tendsto (ct 1) (ct i)
      (Eventually.of_forall fun n => ((ord n).1 li).le)
    have b := le_of_tendsto_of_tendsto (ct i) (ct 4)
      (Eventually.of_forall fun n => ((ord n).1 ir).le)
    exact ⟨(min_le_left _ _).trans_lt (a.lt_of_ne (fun e => l (congrArg _ e.symm))),
      (b.lt_of_ne (fun e => r (congrArg _ e))).trans_le (le_max_right _ _)⟩
  exact band_of_interval (mid 2 (Or.inl rfl)) (mid 3 (Or.inr rfl)) (rear_limit cv closed arc)

/-- No normalization at the seam is needed after all six lifts have
been placed in a common compact interval. -/
theorem extract_turn (v : ℕ → Fin 6 → ℝ)
    (bounds : ∀ n i, v n i ∈ Icc (0:ℝ) 2) :
    ∃ (u : Fin 6 → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u) ∧
      ∀ i, u i ∈ Icc (0:ℝ) 2 := by
  have cmp : IsCompact (Icc (0 : Fin 6 → ℝ) (fun _ => 2)) := isCompact_Icc
  obtain ⟨u,hu,φ,mono,cv⟩ := cmp.tendsto_subseq (x := v)
    (fun n => ⟨fun i => (bounds n i).1,fun i => (bounds n i).2⟩)
  exact ⟨u,φ,mono,cv,fun i => ⟨hu.1 i,hu.2 i⟩⟩

end
end Tame.Ray.Box.Mixed.Sweep
