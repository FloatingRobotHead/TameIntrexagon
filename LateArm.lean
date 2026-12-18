module

public import LateMarker
public import MarkerIntervals

@[expose] public section

/-!
# Arm bounds at the moving parameters

A marker may approach either endpoint of its window. The only
departures from the plane at the five actual times are at the selected
contacts. If the reconstruction must use the limiting pair, these
departures still occur arbitrarily close to the limiting times.
-/
namespace Tame.Ray.Box.ScaleArray.Cluster
open Set Filter Topology Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

private theorem nearby_signs (R : ℝ → Prop) (p : Fin 5 → ℝ) :
    ∀ᶠ q in 𝓝 p, ∀ b, (∃ᶠ x in 𝓝 (q b), R x) → ∃ᶠ x in 𝓝 (p b), R x := by
  refine eventually_all.mpr fun b => ?_
  by_cases h : ∃ᶠ x in 𝓝 (p b), R x
  · exact Eventually.of_forall fun _ _ => h
  have ev : ∀ᶠ x in 𝓝 (p b), ¬ R x := not_frequently.mp h
  filter_upwards [((continuous_apply b).tendsto p).eventually
    (eventually_eventually_nhds.mpr ev)] with q qe fq
  exact (fq qe).elim

private theorem transfer_signs {b : Bool} {h : ℝ → ℝ} {d : ℝ} {q v : Fin 5 → ℝ}
    (lo : ∀ i, (∃ᶠ x in 𝓝 (q i), h x < d) → ∃ᶠ x in 𝓝 (v i), h x < d)
    (hi : ∀ i, (∃ᶠ x in 𝓝 (q i), d < h x) → ∃ᶠ x in 𝓝 (v i), d < h x)
    (t : TestSigns b h d q) : TestSigns b h d v := by
  rcases t with ⟨n,w⟩ | pair
  · refine Or.inl ⟨lo 1 n,?_⟩
    cases b <;> simp only [Partner,Bool.false_eq_true,if_false,if_true] at w ⊢
    · exact w.imp (hi 0) (Or.imp (lo 2) (Or.imp (lo 3) (hi 4)))
    · exact w.imp (lo 0) (Or.imp (hi 2) (Or.imp (hi 3) (lo 4)))
  · unfold Paired at pair
    exact Or.inr (pair.imp (And.imp (Or.imp (hi 2) (hi 3)) (Or.imp (hi 0) (hi 4)))
      (And.imp (lo 0) (hi 4)))

private theorem retain_signs {rev : Bool} {p q v : Fin 5 → ℝ}
    (ins : ∀ b, b ≠ slot (readLabel rev c.i) → b ≠ slot (readLabel rev c.j) →
      q b ∈ interior (K.curve ⁻¹' A.P))
    (saved : c.Keeps rev v q ∨ c.Keeps rev v p)
    (R : ℝ → Prop) (off : ∀ y, R y → K.curve y ∉ A.P)
    (close : ∀ i, (∃ᶠ x in 𝓝 (q i), R x) → ∃ᶠ x in 𝓝 (p i), R x) :
    ∀ i, (∃ᶠ x in 𝓝 (q i), R x) → ∃ᶠ x in 𝓝 (v i), R x := by
  intro i hi
  have ii : i = slot (readLabel rev c.i) ∨ i = slot (readLabel rev c.j) := by
    by_contra! no
    have ev : ∀ᶠ y in 𝓝 (q i), K.curve y ∈ A.P :=
      mem_interior_iff_mem_nhds.mp (ins i no.1 no.2)
    obtain ⟨y,hy,eq⟩ := (hi.and_eventually ev).exists
    exact off y hy eq
  rcases saved with sv | sv
  · have eq : v i = q i := ii.elim (fun h => h.symm ▸ sv.1) (fun h => h.symm ▸ sv.2)
    rwa [eq]
  · have eq : v i = p i := ii.elim (fun h => h.symm ▸ sv.1) (fun h => h.symm ▸ sv.2)
    rw [eq]
    exact close i hi

theorem late_arm (ht : c.lateTrim) (o : c.ordered) (rev : Bool)
    (recov : c.Recovered rev) (no : ¬ HasTrefoilHexagon K) (F : PlaneEquation A.P) :
    ∀ᶠ k in atTop, ∀ b : Bool, TestSigns b (fun x => F.H (K.curve x)) F.d (c.actualFive rev k) →
      ∀ x ∈ Window b (c.actualFive rev k), F.H (K.curve x) ≤ F.d := by
  have neg (y) (hy : F.H (K.curve y) < F.d) : K.curve y ∉ A.P := by
    rw [F.plane]
    exact hy.ne
  have pos (y) (hy : F.d < F.H (K.curve y)) : K.curve y ∉ A.P := by
    rw [F.plane]
    exact hy.ne'
  filter_upwards [recov.marker univ univ_mem, c.actual_interiors ht o rev,
    recov.conv.eventually (nearby_signs (fun y => F.H (K.curve y) < F.d) _),
    recov.conv.eventually (nearby_signs (fun y => F.d < F.H (K.curve y)) _)]
    with k recover ins lo hi b test x win
  by_contra! above
  have out := pos x above
  rw [E.plane] at out
  obtain ⟨v,_,save,left,right,ord,plane,pent⟩ := recover x out
  have both (i j : Fin 5) :
      x ∈ uIoo (v i) (v j) ↔ x ∈ uIoo (c.actualFive rev k i) (c.actualFive rev k j) := by
    simp only [uIoo_eq_union,mem_union,mem_Ioo,left,right]
  have inserted : Inserted b x v := by
    cases b
    · exact ord.1.marked ((both 1 2).mpr win)
    · exact ord.1.before ((both 0 1).mpr win)
  have pl (j) : F.H (K.curve (v j)) = F.d := by
    have h : K.curve (v j) ∈ A.P := by rw [E.plane]; exact plane j
    rw [F.plane] at h
    exact h
  exact no ((pent _ out).trefoil inserted pl above (transfer_signs
    (c.retain_signs ins save _ neg lo) (c.retain_signs ins save _ pos hi) test))

end
end Tame.Ray.Box.ScaleArray.Cluster
