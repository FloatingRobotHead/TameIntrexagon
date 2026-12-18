module

public import FullCover
public import RearPlanePieces

@[expose] public section

/-! A level test selects a real frame on the knot. Rank one forces
all four parameters into planar neighborhoods, with no straight arc on
the line. At rank two, at least two parameters have planar neighborhoods. -/
namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section
variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

def CollinearFrame (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) :=
  ∀ j, vertices K w x j ∈ through K (wz K hw hs x)

def Selected (K : Knot) (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) : Prop :=
  GoodRear K hw hs x ∧ (CompletedForward K hw hs x → FlatFrame K w x) ∧
    (¬ CollinearFrame K hw hs x → ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
      ∃ P ∈ withGrid K (Support.planes K), vertices K w x k ∈ K.activeImage P)

theorem selection_pieces (K : Knot) (hw : 0 < w) (hs : w < 1/2)
    (no : ¬ OpenPairs K) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ A ∈ C, IsCompact A ∧ RearCuttable K hw hs A) ∧
      ∀ x : FrameBase τ, GoodRear K hw hs x → (∀ i ∈ C, x ∉ i) → Selected K hw hs x := by
  obtain ⟨C,cc,hc,cov⟩ := all_collinear_pieces (τ := τ) K hw hs no
  obtain ⟨D,cd,hd,thin⟩ := rear_sparse_pieces (τ := τ) K hw hs _
    (Support.countable_planes K) (fun _ => listed_closed)
  refine ⟨C ∪ D,cc.union cd,fun A h => h.elim (hc A) (hd A),?_⟩
  intro x g avoid
  refine ⟨g,?_,?_⟩
  · intro comp
    have on (j) : vertices K w x j ∈ through K (wz K hw hs x) := by
      obtain ⟨a,b,_,_,_,h,_⟩ := comp
      rw [← six_frame K hw hs x a b j]
      exact h _
    have free : ∀ a b : ℝ, a < b → ∃ u ∈ Icc a b, K.curve u ∉ through K (wz K hw hs x) := by
      intro a b ab
      by_contra! bad
      exact g on (rational_of_arc K _ ab bad)
    by_contra flat
    obtain ⟨i,hi,xi⟩ := mem_sUnion.mp (cov x comp
      (fun j => active_of_thin K (axisLine_closed _ _) free (vertices_mem K w x j) (on j)) flat)
    exact avoid i (Or.inl hi) xi
  · intro off
    have m : x ∉ ⋃₀ D := by
      intro h
      obtain ⟨A,hA,hx⟩ := mem_sUnion.mp h
      exact avoid A (Or.inr hA) hx
    exact thin {x} (by rintro _ rfl; exact off) (by rintro _ rfl; exact m) x rfl

theorem frame_clock (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ)
    (a b : Time) (j : Fin 4) :
    orderedTimes hw hs x a b (frameIndex j) = clock w x j := by fin_cases j <;> rfl

private theorem frame_span {A U W Z P V : Space} {p : ℝ}
    (a : A ∈ axisLine P V) (u : U ∈ axisLine P V)
    (w : W ∈ axisLine P V) (z : Z ∈ axisLine P V) (q : Point) :
    frameMap A U W Z p (toSpace q) ∈ axisLine P V := by
  let M := Submodule.span ℝ {V}
  change A - P ∈ M at a
  change U - P ∈ M at u
  change W - P ∈ M at w
  change Z - P ∈ M at z
  change _ - P ∈ M
  have e : frameMap A U W Z p (toSpace q) - P =
      ((1-q.1+q.2.2)/2) • (A-P) + ((1-q.1-q.2.2)/2) • (U-P) +
      ((1-p)*q.1-q.2.1) • (W-P) + (p*q.1+q.2.1) • (Z-P) := by
    rw [frameMap_apply]
    module
  rw [e]
  exact M.add_mem (M.add_mem (M.add_mem (M.smul_mem _ a) (M.smul_mem _ u))
    (M.smul_mem _ w)) (M.smul_mem _ z)

variable {a b : Time} {p u v : ℝ} {X Y : Point}

theorem all_on_frame_line (fit : Fit K (orderedTimes hw hs x a b) p u v X Y)
    (line : CollinearFrame K hw hs x) :
    ∀ i, K.curve (orderedTimes hw hs x a b i) ∈ through K (wz K hw hs x) := by
  intro i
  fin_cases i
  · exact line 0
  · exact line 1
  · change K.curve (orderedTimes hw hs x a b 2) ∈ _
    rw [← fit.red]
    exact frame_span (line 0) (line 1) (line 2) (line 3) X
  · exact line 2
  · exact line 3
  · change K.curve (orderedTimes hw hs x a b 5) ∈ _
    rw [← fit.blue]
    exact frame_span (line 0) (line 1) (line 2) (line 3) Y

def PlanarPair (K : Knot) (t : Fin 6 → ℝ) : Prop :=
  ∃ (H : Space →ₗ[ℝ] ℝ) (d : ℝ), H ≠ 0 ∧ (∀ i, H (K.curve (t i)) = d) ∧
    ∃ i j : Fin 4, i ≠ j ∧ t (frameIndex i) ∈ interior (K.curve ⁻¹' {y | H y = d}) ∧
      t (frameIndex j) ∈ interior (K.curve ⁻¹' {y | H y = d})

theorem Selected.planar (sel : Selected K hw hs x)
    (fit : Fit K (orderedTimes hw hs x a b) p u v X Y) (ahead : AheadHits K x a b)
    (no : ¬ HasTrefoilHexagon K) :
    PlanarPair K (orderedTimes hw hs x a b) := by
  let t := orderedTimes hw hs x a b
  by_cases cf : CollinearFrame K hw hs x
  · obtain ⟨H,d,hn,inside⟩ := sel.2.1
      ⟨a,b,fit.order,fit.width,fit.separated,all_on_frame_line fit cf,ahead⟩
    have e (j : Fin 4) : H (vertices K w x j) = d := by
      rw [← clock_vertices]
      exact (show clock w x j ∈ K.curve ⁻¹' {y | H y = d} from interior_subset (inside j))
    refine ⟨H,d,hn,?_,0,1,by decide,?_,?_⟩
    · intro i
      fin_cases i
      · exact e 0
      · exact e 1
      · change H (K.curve (orderedTimes hw hs x a b 2)) = _
        rw [← fit.red]
        exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) X
      · exact e 2
      · exact e 3
      · change H (K.curve (orderedTimes hw hs x a b 5)) = _
        rw [← fit.blue]
        exact frameMap_plane _ _ _ _ _ (e 0) (e 1) (e 2) (e 3) Y
    · rw [frame_clock]; exact inside _
    · rw [frame_clock]; exact inside _
  have nl : ¬ OnLine K t := by
    intro line
    apply cf
    intro j
    rw [ordered_rearLine K hw hs x a b, common_line fit.order fit.width line,
      ← six_frame K hw hs x a b j]
    exact line _
  obtain ⟨P,hp,on⟩ := (fit.alternative.resolve_left no).resolve_left nl
  have many (i : Fin 4) : ∃ j, j ≠ i ∧ t (frameIndex j) ∈ interior (K.curve ⁻¹' P) := by
    by_contra! h
    apply sel.2.2 cf i
    intro j ne
    refine ⟨P,Or.inl hp,?_⟩
    rw [← six_frame K hw hs x a b j,K.curve_mem_activeImage_iff,K.activeTimes_eq (listed_closed hp)]
    exact ⟨on _,h j ne⟩
  obtain ⟨j,_,hj⟩ := many 0
  obtain ⟨k,ne,hk⟩ := many j
  obtain ⟨H,d,s,n,rfl,hn,_⟩ := hp
  refine ⟨H.toLinearMap,d,?_,on,k,j,ne,hk,hj⟩
  intro h
  have hn' : H.toLinearMap n = 1 := hn
  simp [h] at hn'

end
end Tame.Ray.Box
