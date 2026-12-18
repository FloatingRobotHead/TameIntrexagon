module

public import PairedBrackets
public import SelectCenter
public import TransverseFrame

@[expose] public section

/-!
# Opposite brackets on a continuous path in an affine plane

The candidate centers range over an open set of times whose image has no
subinterval on a line. A countable dense set, together with the countably
many branching centers, determines all planes that must be avoided.
-/
namespace Tame.Directions
open Set
noncomputable section

theorem projected_path {a b : ℝ} {V : Set ℝ} (oV : IsOpen V) (neV : V.Nonempty)
    (sub : V ⊆ Icc a b) (f : ℝ → Space) (cf : ContinuousOn f (Icc a b))
    (L : Space →ₗ[ℝ] ℝ) (hL : ∀ t ∈ Icc a b, L (f t) = 1)
    (gen : ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ¬ ∀ t ∈ Z, H (f t) = 0)
    (sur : ∀ t ∈ V, ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → H (f t) = 0 →
      ∃ z ∈ Icc a b, H (f z) < 0) :
    ∃ t ∈ V, ∃ G H : Space →ₗ[ℝ] ℝ, G (f t) = 0 ∧ H (f t) = 0 ∧
      (∀ i j : ℝ, i ≠ 0 ∨ j ≠ 0 → i • G + j • H ≠ 0) ∧
      Bracket (Icc a b) (fun z => G (f z)) (fun z => H (f z)) ∧
      Bracket (Icc a b) (fun z => -G (f z)) (fun z => H (f z)) := by
  let F : Icc a b → Space := fun t => f t.val
  have cF : Continuous F := continuousOn_iff_continuous_domRestrict.mp cf
  let P := range F
  have mem (z) (hz : z ∈ Icc a b) : f z ∈ P := ⟨⟨z,hz⟩,rfl⟩
  have hP (p) (hp : p ∈ P) : L p = 1 := by
    obtain ⟨s,rfl⟩ := hp
    exact hL s s.property
  obtain ⟨t₀,ht₀⟩ := neV
  letI : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.mp (isConnected_Icc ((sub ht₀).1.trans (sub ht₀).2))
  letI : ConnectedSpace P := isConnected_iff_connectedSpace.mp (isConnected_range cF)
  letI : LocallyConnectedSpace P := path_locallyConnected cF
  obtain ⟨t,ht,d,ed,few,nonflat⟩ := select_center (P := P) oV ⟨t₀,ht₀⟩ f (cf.mono sub)
    (fun z hz => mem z (sub hz)) gen L hP
  obtain ⟨X,Y,hx,hy,ind,uniq⟩ := transverse_frame d L (hP _ d.property)
  let Q := ↥({d}ᶜ : Set P)
  let val : Q → Space := fun p => p.val.val
  have cv : Continuous val := continuous_subtype_val.comp continuous_subtype_val
  have cX := X.continuous_of_finiteDimensional
  have cY := Y.continuous_of_finiteDimensional
  have hit (p : Q) : ∃ z ∈ Icc a b, X (f z) = X (val p) ∧ Y (f z) = Y (val p) := by
    obtain ⟨s,hs⟩ := p.val.property
    exact ⟨s,s.property,congrArg X hs,congrArg Y hs⟩
  have nz (p : Q) (h : Y (val p) = 0) (g : X (val p) = 0) : False :=
    p.property (Subtype.ext (uniq _ (hP _ p.val.property) h g))
  have kills (i j : ℝ) : (i • X + j • Y) d.val = 0 := by simp [hx,hy]
  have varies (p : Q) (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) :
      ∃ q ∈ connectedComponent p, i*X (val q) + j*Y (val q) ≠ 0 :=
    nonflat p _ (ind i j ij) (kills i j)
  have both (i j : ℝ) (ij : i ≠ 0 ∨ j ≠ 0) :
      ∃ q : Q, i*X (val q) + j*Y (val q) < 0 := by
    obtain ⟨z,hz,neg⟩ := sur t ht _ (ind i j ij) (ed ▸ kills i j)
    have ne : (⟨f z,mem z hz⟩ : P) ≠ d := by
      intro eq
      exact neg.ne ((congrArg (fun p : P => (i • X + j • Y) p.val) eq).trans (kills i j))
    exact ⟨⟨⟨f z,mem z hz⟩,ne⟩,neg⟩
  obtain ⟨i,j,k,l,det,bp,bn⟩ := paired_brackets
    (x := fun s => X (f s)) (y := fun s => Y (f s))
    (u := fun p => X (val p)) (v := fun p => Y (val p))
    (cX.comp_continuousOn cf) (cY.comp_continuousOn cf)
    (cX.comp cv) (cY.comp cv) hit nz few varies both
  obtain ⟨hg,hh,lin,_⟩ := transverse_reframe hx hy ind uniq det
  exact ⟨t,ht,_,_,ed ▸ hg,ed ▸ hh,lin,bp,bn⟩

end
end Tame.Directions
