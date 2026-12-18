module

public import Tame.Realization
public import OrderedHex

@[expose] public section

/-!
# Realizing the lifted arc in either traversal order

The crossing test reads the vertices as U,T,S,Z,W,V.  In forward
parameter order this list starts at W and runs backwards. In the other
orientation it starts at V and runs forwards. All three nonzero heights
are realized on the original curve after one common rescaling.
-/

namespace Tame
open Filter Topology
noncomputable section

theorem TrefoilHexagon.rotate {p : Fin 6 → Space} (h : TrefoilHexagon p) (k : Fin 6) :
    TrefoilHexagon (fun i => p (i+k)) := by
  obtain ⟨inj,m,iso⟩ := h
  refine ⟨?_,m,by rwa [polygon_range_rotate]⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  have e : (i+k,x) = (j+k,y) := by
    apply inj
    simpa only [polygonMap, add_right_comm i 1 k, add_right_comm j 1 k] using eq
  obtain ⟨left,right⟩ := Prod.mk.inj e
  exact Prod.ext (add_right_cancel left) right

namespace Arc

/-- Realize two positive and one negative endpoint heights at the six
original parameter neighborhoods. The other three points stay planar. -/
theorem realize {K : Knot} {w z s t u v : ℝ}
    (ord : (w < z ∧ z < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w+1) ∨
      (v < u ∧ u < t ∧ t < s ∧ s < z ∧ z < w ∧ w < v+1))
    (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (n : Space) (hn : H n = 1)
    (hw : H (K.curve w) = d) (hz : H (K.curve z) = d) (hs : H (K.curve s) = d)
    (ht : H (K.curve t) = d) (hu : H (K.curve u) = d) (hv : H (K.curve v) = d)
    (pw : ∃ᶠ x in 𝓝 w, d < H (K.curve x)) (pu : ∃ᶠ x in 𝓝 u, d < H (K.curve x))
    (nv : ∃ᶠ x in 𝓝 v, H (K.curve x) < d) {a b c : ℝ} (pa : 0 < a) (nb : b < 0) (pc : 0 < c)
    (hex : TrefoilHexagon ![K.curve u + a • n,K.curve t,K.curve s,K.curve z,
      K.curve w + c • n,K.curve v + b • n]) : HasTrefoilHexagon K := by
  let τ := ![u,t,s,z,w,v]
  let h := ![a,0,0,0,c,b]
  let p := fun i => K.curve (τ i) + h i • n
  have lifted : TrefoilHexagon p := by
    have e : p = ![K.curve u + a • n,K.curve t,K.curve s,K.curve z,
        K.curve w + c • n,K.curve v + b • n] := by
      funext i
      fin_cases i <;> simp [p, τ, h]
    rwa [e]
  have plane (i : Fin 6) : H (K.curve (τ i)) = d := by
    fin_cases i
    · exact hu
    · exact ht
    · exact hs
    · exact hz
    · exact hw
    · exact hv
  have signs (i : Fin 6) (ne : h i ≠ 0) :
      ∃ᶠ x in 𝓝 (τ i), 0 < (H (K.curve x) - d) * h i := by
    fin_cases i
    · exact pu.mono fun _ lt => mul_pos (sub_pos.mpr lt) pa
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact (ne rfl).elim
    · exact pw.mono fun _ lt => mul_pos (sub_pos.mpr lt) pc
    · exact nv.mono fun _ lt => mul_pos_of_neg_of_neg (sub_neg.mpr lt) nb
  have use_order (φ : Fin 6 → Fin 6) (asc : StrictMono (τ ∘ φ))
      (len : τ (φ 5) < τ (φ 0) + 1) (knot : TrefoilHexagon (p ∘ φ)) :
      HasTrefoilHexagon K :=
    Realization.realize_lift K (τ ∘ φ) asc len H d n hn (fun i => plane (φ i)) (h ∘ φ)
      (fun i => signs (φ i)) knot
  rcases ord with ⟨wz,zs,st,tu,uv,vw⟩ | ⟨vu,ut,ts,sz,zw,wv⟩
  · refine use_order (fun i => -i+4) ?_ vw (lifted.rotate 4).reverse
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact wz
    · exact zs
    · exact st
    · exact tu
    · exact uv
  · refine use_order (fun i => i+5) ?_ ?_ (lifted.rotate 5)
    rotate_left
    · simp only [show (5 : Fin 6) + 5 = 4 by decide,show (0 : Fin 6) + 5 = 5 by decide]
      exact wv
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact vu
    · exact ut
    · exact ts
    · exact sz
    · exact zw

end Arc
end
end Tame
