module

public import Tame.KnotRay

@[expose] public section

/-!
# A common station gap for independently chosen hits

A gap in a recorded pair is insufficient for interchanging hits from two
pairs. Progress keeps each counted hit away from both ends of the chord.
Separate the two resulting closed arcs before choosing the ray tolerance.
-/
namespace Tame.Ray
open Set
noncomputable section

def CrossSpacing (K : Knot) (ρ τ σ η : ℝ) : Prop :=
  ∀ (z : Base τ) (a b : Time) (r s : ℝ), Gaps z a b σ →
    0 ≤ r → 0 ≤ s →
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z r →
    ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z s →
    dist (travel K (z,a)) (secant K z r) ≤ 2*η →
    dist (travel K (z,b)) (secant K z s) ≤ 2*η →
    σ ≤ |r-s|

theorem cross_spacing (K : Knot) {ρ τ : ℝ} (hp : 0 < ρ) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ η, 0 < σ → σ ≤ δ → 2*η ≤ δ → CrossSpacing K ρ τ σ η := by
  let C : Set (Base τ × Time) := {p |
      ρ/2 ≤ dist (travel K p) (first K p.1) ∧
      ρ/2 ≤ dist (travel K p) (second K p.1)}
  have hC : IsClosed C :=
    (isClosed_le continuous_const ((travel_continuous K).dist
      (K.continuous.comp continuous_fst.fst.subtype_val))).inter
      (isClosed_le continuous_const ((travel_continuous K).dist
        (K.continuous.comp (continuous_fst.fst.subtype_val.add continuous_fst.snd.subtype_val))))
  let A := C ∩ {p | p.2.val ≤ p.1.2.val}
  let B := C ∩ {p | p.1.2.val ≤ p.2.val}
  have hA : IsClosed A :=
    hC.inter (isClosed_le continuous_snd.subtype_val continuous_fst.snd.subtype_val)
  have hB : IsClosed B :=
    hC.inter (isClosed_le continuous_fst.snd.subtype_val continuous_snd.subtype_val)
  have ne (z : Base τ) (a b : Time) (ha : (z,a) ∈ A) (hb : (z,b) ∈ B) :
      travel K (z,a) ≠ travel K (z,b) := by
    have aa : 0 < a.val := by
      by_contra! bad
      have eq : travel K (z,a) = first K z := by
        change K.curve (z.1.val+a.val) = K.curve z.1.val
        rw [le_antisymm bad a.property.1, add_zero]
      exact (half_pos hp).not_ge ((show ρ/2 ≤ dist (travel K (z,a)) (first K z)
        from ha.1.1).trans (by rw [eq,dist_self]))
    have az : a.val < z.2.val := by
      refine lt_of_le_of_ne ha.2 ?_
      intro bad
      have eq : travel K (z,a) = second K z := by
        change K.curve (z.1.val+a.val) = K.curve (z.1.val+z.2.val)
        rw [bad]
      exact (half_pos hp).not_ge ((show ρ/2 ≤ dist (travel K (z,a)) (second K z)
        from ha.1.2).trans (by rw [eq,dist_self]))
    exact knot_distinct K (add_lt_add_right (az.trans_le (show z.2.val ≤ b.val from hb.2))
      z.1.val) (by linarith [b.property.2])
  obtain ⟨d,hd,sep⟩ := uniform_station_separation (travel_continuous K)
    hA hB ne (secant_isometry K ht)
  refine ⟨min d (ρ/2),lt_min hd (half_pos hp),?_⟩
  intro σ η hs sd ed z a b r s gaps hr hs' pr ps nearR nearS
  have iso := secant_isometry K ht z
  have count (u : Time) (t : ℝ) (hn : 0 ≤ t)
      (hc : ρ ^ 2 / 2 ≤ progress (range K.curve) (secant K) z t)
      (hnr : dist (travel K (z,u)) (secant K z t) ≤ 2*η) : (z,u) ∈ C := by
    have away (v : ℝ) (hv : v ≤ 0) : ρ/2 ≤ dist (travel K (z,u)) (secant K z v) := by
      have tri := dist_triangle (secant K z t) (travel K (z,u)) (secant K z v)
      rw [iso.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv.trans hn)),
        dist_comm (secant K z t) (travel K (z,u))] at tri
      linarith only [tri,hv,hnr,(le_min_iff.mp ed).2,counted_ge iso (secant_mem K z) hn hc]
    exact ⟨by rw [← secant_first K ht z]; exact away _ (neg_nonpos.mpr (norm_nonneg _)),
      by rw [← secant_zero K z]; exact away _ le_rfl⟩
  have red : (z,a) ∈ A := ⟨count a r hr pr nearR,
    sub_nonneg.mp (hs.le.trans gaps.2.1)⟩
  have blue : (z,b) ∈ B := ⟨count b s hs' ps nearS,
    sub_nonneg.mp (hs.le.trans gaps.2.2.1)⟩
  exact (le_min_iff.mp sd).1.trans (sep z a b r s red blue
    (nearR.trans (le_min_iff.mp ed).1) (nearS.trans (le_min_iff.mp ed).1)).2

end
end Tame.Ray
