module
public import TerminalFlatPush
public import FlatDescent
public import FlatLoose

/-!
# Winding one in a supplied PL tube

A finite list of loops in the punctured tube, each contractible in
the complement of its core in the one-point compactification, has
total longitudinal degree one. A slope bounds a proper embedded
piecewise linear disk. The core bounds an embedded piecewise linear
disk and is ambiently isotopic to the round circle.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Tower Position Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3} {R : ℝ}
  {P : Presentation F R} {H : P.Rise f}

theorem Presentation.Rise.TerminalResult.flat_exterior (top : H.TerminalResult m)
    (cf : Continuous F) (pl : ChartFormulas F) (h : ProperMap F m f)
    (em : IsClosedEmbedding (slope F m)) (ad : P.Adapted m) :
    FlatSpan id (slope F m) (F '' Tube)ᶜ :=
  H.flat_tower cf pl h em (fun D => flat_step D) (top.flat_top cf ad)

theorem winding_one_flat (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) :
    ∃ m : ℤ, FlatSpan id (slope F m) (F '' Tube)ᶜ := by
  obtain ⟨m,f,h,em,R,r⟩ := winding_one_terminal cf hi ho pl total
  obtain ⟨_,_,P,ad,⟨H⟩,t⟩ := r R le_rfl
  exact ⟨m,(t H).flat_exterior cf pl h em ad⟩

/-- The winding-one theorem with exactly the chart and loop hypotheses. -/
theorem winding_one (cf : Continuous F) (hi : InjOn F DoubleTube)
    (ho : IsOpen (F '' OpenDouble)) (pl : ChartFormulas F)
    (total : TotalOne (OnePoint.some ∘ F)) : Conclusion F := by
  obtain ⟨m,d⟩ := winding_one_flat cf hi ho pl total
  exact (conclusion_iff_loose cf hi pl).mpr ⟨m,d.loose (slope_hulls cf pl m)⟩

/-- The target defined in Statement.lean. -/
theorem winding_one_pl : WindingOnePL := fun _ cf hi ho pl total => winding_one cf hi ho pl total

end
end WeakSakuma
end
