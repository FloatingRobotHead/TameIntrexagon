module

public import AcrossPlanes

@[expose] public section

/-! Collinear projections give six ordered contacts on the actual knot.
The parameter base need not be uniquely determined by its four vertices. -/
namespace Tame.Ray.Box
open Split Lift
noncomputable section

private theorem line_through_first {K : Knot} {t : Fin 6 → ℝ} {l : LineParam}
    (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (on : ∀ i, K.curve (t i) ∈ through K l) : OnLine K t := by
  have ne := knot_distinct K (ord (show (0 : Fin 6) < 1 by decide))
    ((ord (show (1 : Fin 6) < 5 by decide)).trans width)
  have eq := chord_line (A := K.curve l.1) (V := l.2) (on 0) (on 1) ne
  intro i
  change K.curve (t i) ∈ axisLine (K.curve (t 0)) (K.curve (t 1) - K.curve (t 0))
  rw [eq]
  exact on i

theorem collapsed_fit {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2}
    {x y : FrameBase τ} {a b : Time} (eq : vertices K w x = vertices K w y)
    (cf : CollinearFrame K hw hs x) (fit : HasFit K (orderedTimes hw hs y a b)) :
    OnLine K (orderedTimes hw hs y a b) := by
  have cy : CollinearFrame K hw hs y := by
    intro i
    rw [wz_line]
    change vertices K w y i ∈ axisLine (vertices K w y 2) (vertices K w y 3 - vertices K w y 2)
    rw [← eq]
    have h := cf i
    rw [wz_line] at h
    exact h
  obtain ⟨p,u,v,X,Y,h⟩ := fit
  exact line_through_first h.order h.width (all_on_frame_line h cy)

theorem OpenPairs.has_six {K : Knot} (o : OpenPairs K) :
    ∃ t, StrictMono t ∧ t 5 < t 0 + 1 ∧ SeparatedTriples K (K.curve ∘ t) ∧ OnLine K t := by
  obtain ⟨τ,w,hw,hs,S,R⟩ := o
  obtain ⟨z,hz⟩ := R.nonempty
  obtain ⟨ord,width,sep,on,_⟩ := R.complete z hz
  exact ⟨orderedTimes hw hs z.1 z.2.1 z.2.2,ord,width,sep,line_through_first ord width on⟩

end
end Tame.Ray.Box

