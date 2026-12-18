module

public import SweepRemaining
public import ArcLimit
public import MixedMarker

@[expose] public section

/-!
# Testing the actual cross-scale pairs from a straight row

The paired limit gives a strict slice automatically. Its limiting line
only has to cross a suitable rear interval, and the original curve must
put the chosen contacts and the marker in the required order. This
criterion permits the two tuple limits to differ.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Filter Set Topology ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {J : Set (Set Space)} {A : ScaleArray K J}
  {E : PlaneEquation A.P} {rev : Bool} {m : ℕ} {z : ℕ → Triple} {P : Space}

def Usable (A : ScaleArray K J) (E : PlaneEquation A.P) (P : Space)
    (l x : Space →ₗ[ℝ] ℝ) (V : ℝ) (Q G : ℕ → Space) : Prop :=
  ∃ (w g e p : ℝ), K.curve p = P ∧ l (K.curve e - P) = V ∧ x (K.curve e - P) = 0 ∧
    AxisContact K.curve l x P w g V ∧ Access K E 1 P ∧
    (∀ f ∈ uIcc w g, K.curve f ∈ A.J) ∧
    ∃ᶠ n in atTop, ∃ a b : ℝ, K.curve a = Q n ∧ K.curve b = G n ∧
      (Access K E (-1) (Q n) ∨ (Access K E 1 (G n) ∧ (K.curve e ∉ A.J ∨ Q n ∉ A.J))) ∧
      ∀ f ∈ uIcc w g, FiveOrder ![e,a,f,b,p] ∧
        ∀ j, E.H (K.curve (![e,a,f,b,p] j)) = E.d

theorem paired_exit {α : Type*} {color : ℕ → α} {i k : ℕ → ℕ} {c : α} {g : ℕ}
    {l x : Space →ₗ[ℝ] ℝ} {d V T : ℝ} (mix : MixedEnds A E rev)
    (sp : SpacedPairs color (A.μ m) (fun n => slope l x P (z n).V)
        (fun n => slope l x P (z n).G) i k c g d)
    (hV : 0 < V) (hT : V < T)
    (cv : Tendsto (fun n => l ((z (k n)).V-P)) atTop (𝓝 V))
    (ct : Tendsto (fun n => l ((z (i n)).G-P)) atTop (𝓝 T))
    (cx : Tendsto (fun n => x ((z (i n)).G-P)) atTop (𝓝 0))
    (use : Usable A E P l x V (fun n => (z (k n)).V) (fun n => (z (i n)).G)) :
    HasTrefoilHexagon K := by
  obtain ⟨w,r,e,p,eq,le,xe,axis,hp,rear,hits⟩ := use
  subst P
  let v := fun n => l ((z n).V - K.curve p)
  let t := fun n => l ((z n).G - K.curve p)
  have cr : Tendsto (fun n => slope l x (K.curve p) (z (i n)).G) atTop (𝓝 0) := by
    have hh := cx.div ct (hV.trans hT).ne'
    change Tendsto (fun n => slope l x (K.curve p) (z (i n)).G) atTop (𝓝 (0/T)) at hh
    simpa only [zero_div] using hh
  obtain ⟨y,cy,ly,late⟩ := sp.slice (v := v) (t := t) hV hT cv ct
  have cuts := axis.cuts K.continuous cy (tendsto_const_nhds (x := (0:ℝ))) ct cr hT
  obtain ⟨n,⟨a,b,ea,eb,signs,ord⟩,⟨pos,hy,hv,ht,slice⟩,cut⟩ :=
    (hits.and_eventually (late.and cuts)).exists
  have sample : ArcSample K E.H l x E.d w r e p a b (v (k n)) (t (i n))
      (slope l x (K.curve p) (z (k n)).V) (slope l x (K.curve p) (z (i n)).G) := by
    refine ⟨by rw [ea],?_,by rw [eb],?_,?_⟩
    · rw [ea]
      exact (div_mul_cancel₀ _ hv.ne').symm
    · rw [eb]
      exact (div_mul_cancel₀ _ (hv.trans ht).ne').symm
    intro f hf
    rw [←ea,←eb] at signs
    exact mix.signed_five (ord f hf).1 (rear f hf) (ord f hf).2 hp signs
  exact sample.trefoil (u := y n / V) ⟨div_pos pos hV,(div_lt_one hV).mpr (ly n)⟩
    (by rw [le,div_mul_cancel₀ _ hV.ne']) (by rw [xe,mul_zero]) cut hy hv ht slice

end
end Tame.Ray.Box.Mixed.Sweep
