module

public import TubeFrame
public import TubeGlue
public import TubeRules
public import AmbientTransfer

@[expose] public section

/-!
# The polygonal tube from the definition of tameness

Choose a direction transverse to every pair of successive nonparallel
edges, and miter the transverse planes at each vertex. An explicit
piecewise affine shear interpolates the two endpoint frames of each
edge. Openness across a vertex uses the orientation inequalities for
the frame there. Compactness gives a single transverse radius. The
core is the polygon itself as a set. The homeomorphism in IsTame
carries the original curve to this core without any reparametrization
or smoothness assumptions.
-/
namespace Tame
open Set Function WeakSakuma WeakSakuma.Radial Tubular
noncomputable section

theorem polygon_chart {n : ℕ} (v : Fin (n+3) → Space) (H : Space ≃ₜ Space) {K : Knot}
    (inj : Function.Injective (polygonMap v)) (im : H '' Set.range K.curve = Set.range (polygonMap v)) :
    ∃ F : WeakSakuma.Radial.Domain → WeakSakuma.R3,
      Ray.Box.ChartOn K (H.trans toR3) F ∧ WeakSakuma.ChartFormulas F := by
  obtain ⟨u,w,a,b,e,c,d,o⟩ := frames inj (by omega)
  let D : Framing v := ⟨u,w,a,b,e,c,d,o⟩
  obtain ⟨r,hr,good⟩ := D.thin inj
  let f : ↥DoubleTube → R3 := toR3 ∘ DoubleTube.domRestrict (D.raw r)
  let F := extendChart f
  have eq (x : Domain) (hx : x ∈ DoubleTube) : F x = toR3 (D.raw r x) :=
    extendChart_eq f hx
  have image (S : Set Domain) (h : S ⊆ DoubleTube) :
      F '' S = toR3 '' (D.raw r '' S) := by
    rw [image_image]
    exact image_congr (fun x hx => eq x (h hx))
  refine ⟨F,⟨extendChart_continuous f (toR3.continuous.comp (D.continuous_raw hr good)),?_,?_,?_⟩,
    formulas D toR3L.toLinearEquiv (r/2) F ?_⟩
  · intro x hx y hy h
    rw [eq x hx,eq y hy] at h
    exact D.raw_injective hr good hx hy (toR3.injective h)
  · rw [image OpenDouble (fun _ h => (show ‖_‖ < (2:ℝ) from h).le)]
    exact toR3.isOpenMap _ (D.raw_open hr good)
  · rw [core, image _ (by
      intro x hx
      change x.2 = 0 at hx
      simp [DoubleTube,hx])]
    change (toR3 ∘ H) '' range K.curve = toR3 '' core (D.raw r)
    rw [image_comp,im,D.raw_core]
  · intro i s hs p hp
    change F (station i s,p) = toR3 (D.chart i (s,(r/2) • p))
    rw [eq _ hp,D.raw_closed hr good i s hs p hp]

theorem IsTame.chart {K : Knot} (h : IsTame K) :
    ∃ (H : Space ≃ₜ Space) (F : Domain → R3),
      Ray.Box.ChartOn K (H.trans toR3) F ∧ ChartFormulas F := by
  obtain ⟨_,v,H,inj,im⟩ := h
  exact ⟨H, polygon_chart v H inj im⟩

end
end Tame

