module

public import ArcAxes
public import ArcOff
public import ArcSpan
public import ArcWeights
public import ArcTriangleWeights
public import MoveTip
public import ResolveCrossing

@[expose] public section

/-!
# Lifting a crossing on a planar arc

The weight β of W in the crossing is free if W lies on the axis.
Otherwise the projection determines it. Assign unit height to W in
both cases. The two remaining heights solve the same two linear
equations, one for the crossing and one for the piercing.
-/
namespace Tame.Arc
open Set
noncomputable section

private theorem intersections {U T S Z W V n : Space} {H F X : Space →ₗ[ℝ] ℝ}
    (sep : ∀ a b : Space, F a = F b → X a = X b → H a = H b → a = b)
    {d : ℝ} (hu : H U = d) (ht : H T = d) (hs : H S = d)
    (hz : H Z = d) (hw : H W = d) (hv : H V = d)
    (hn : H n = 1) (fn : F n = 0) (xn : X n = 0)
    (fv : F (V-U) = 1) (xv : X (V-U) = 0)
    {β y q r l j a b : ℝ}
    (cy : (1-β)*F (Z-U) + β*F (W-U) = y)
    (cx : (1-β)*X (Z-U) + β*X (W-U) = 0)
    (sum : r+l+j=1) (height : (1-y)*a+y*b=β) (zero : r*β+l+j*b=0)
    (pf : (1-q)*F (T-U)+q*F (S-U)=r*y+l*F (W-U)+j)
    (px : (1-q)*X (T-U)+q*X (S-U)=l*X (W-U)) :
    (1-y) • (U+a • n) + y • (V+b • n) = (1-β) • Z + β • (W+n) ∧
    (1-q) • T + q • S = r • ((1-β) • Z + β • (W+n)) + l • (W+n) + j • (V+b • n) := by
  simp only [map_sub] at fv xv cy cx pf px
  constructor
  · apply sep
    · simp only [map_add,map_smul,smul_eq_mul,fn]
      linear_combination y*fv - cy
    · simp only [map_add,map_smul,smul_eq_mul,xn]
      linear_combination y*xv - cx
    · simp only [map_add,map_smul,smul_eq_mul,hu,hv,hz,hw,hn]
      linear_combination height
  · apply sep
    · simp only [map_add,map_smul,smul_eq_mul,fn]
      linear_combination pf - r*cy - j*fv - F U * sum
    · simp only [map_add,map_smul,smul_eq_mul,xn]
      linear_combination px - r*cx - j*xv - X U * sum
    · simp only [map_add,map_smul,smul_eq_mul,ht,hs,hz,hw,hv,hn]
      linear_combination -zero - d * sum

/-- An off-axis endpoint allows a change of the height at U. For an
on-axis endpoint, the contact Z moves on the original arc instead. -/
theorem lifted {U T S W V n : Space} {H F X : Space →ₗ[ℝ] ℝ}
    {f : ℝ → Space} {z : ℝ} {J : Set ℝ} (cf : Continuous f) (zj : z ∈ J)
    (sep : ∀ a b : Space, F a = F b → X a = X b → H a = H b → a = b)
    {d : ℝ} (hu : H U = d) (ht : H T = d) (hs : H S = d)
    (hz : H (f z) = d) (hw : H W = d) (hv : H V = d)
    (hn : H n = 1) (fn : F n = 0) (xn : X n = 0)
    (fv : F (V-U) = 1) (xv : X (V-U) = 0)
    (pt : 0 < X (T-U)) (ns : X (S-U) < 0)
    {c m β y : ℝ} (st : F (T-U) - c*X (T-U) = m) (ss : F (S-U) - c*X (S-U) = m)
    (sz : F (f z-U) - c*X (f z-U) < m)
    (hy : 0 < y) (ym : y < m) (hm : m < 1) (pb : 0 < β) (b1 : β < 1)
    (cy : (1-β)*F (f z-U) + β*F (W-U) = y)
    (cx : (1-β)*X (f z-U) + β*X (W-U) = 0)
    (approach : X (W-U) = 0 → z ∈ closure {i | i ∈ J ∧ 0 < X (f i-U)}) :
    ∃ a b : ℝ, 0 < a ∧ b < 0 ∧ ∃ z' ∈ J,
      TrefoilHexagon ![U+a • n,T,S,f z',W+n,V+b • n] := by
  have eq : (F (T-U)-m)*X (S-U) = (F (S-U)-m)*X (T-U) := by
    linear_combination X (S-U)*st - X (T-U)*ss
  obtain ⟨q,r,l,j,a,b,pq,q1,pr,pl,pj,pa,nb,sum,height,zero,pf,px⟩ :=
    weights (g := X (W-U)) (w := F (W-U)) hy ym hm pb pt ns eq
  obtain ⟨cr,pi⟩ := intersections sep hu ht hs hz hw hv hn fn xn fv xv cy cx sum height zero pf px
  obtain ⟨A,B,C,D,E,L,M,pA,pB,pC,pD,pE,pL,pM,sd,sv,ed,ev⟩ :=
    triangle_data hy (ym.trans hm) pb b1 pq q1 pr pl pj sum cr pi
  let R := F - c • X
  have axis (P : Space) : R P = F (P-U) - c*X (P-U) + R U := by
    simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,map_sub]; ring
  have eT : R T = m+R U := by rw [axis T,st]
  have eS : R S = m+R U := by rw [axis S,ss]
  have eZ : R (f z) ≠ m+R U := by rw [axis (f z)]; exact (add_lt_add_left sz _).ne
  have ga : X S ≠ X T := by rw [map_sub] at pt ns; linarith
  have ha : H (U+a • n) ≠ d := by simp [hu,hn,pa.ne']
  have span := full_span ha ht hs hz eT eS eZ ga sd sv (add_pos pB pC).ne' ed ev
  have xt : 0 < X (T-(U+a • n)) := by simpa [map_sub,xn] using pt
  have way : X (W+n-(U+a • n)) = X (W-U) := by simp [map_sub,xn]
  have VX : X (V+b • n-(U+a • n)) = 0 := by simpa [map_sub,xn] using xv
  by_cases on : X (W-U) = 0
  · have zz : X (f z-U) = 0 := (mul_eq_zero.mp (by simpa only [on,mul_zero,add_zero] using cx)).resolve_left
      (sub_pos.mpr b1).ne'
    have zz' : X (f z-(U+a • n)) = 0 := by simpa [map_sub,xn] using zz
    have access : z ∈ closure {i | i ∈ J ∧ 0 < X (T-(U+a • n))*X (f i-(U+a • n))} := by
      refine closure_mono ?_ (approach on)
      rintro i ⟨hi,pi⟩
      exact ⟨hi,mul_pos xt (by simpa [map_sub,xn] using pi)⟩
    exact ⟨a,b,pa,nb,Directions.resolve_crossing span pA pB pC pD pE pL pM sd sv ed ev
      X VX zz' (way.trans on) cf rfl access⟩
  · have VF : F (V+b • n-(U+a • n)) = 1 := by simpa [map_sub,fn] using fv
    have no := off b1 cr VF VX (way ▸ on : X (W+n-(U+a • n)) ≠ 0) fn xn hn
    obtain ⟨h,hh,hex⟩ := move_tip span pA pB pC pD pE pL pM sd sv ed ev no pa
    exact ⟨a+h,b,hh,nb,z,zj,by rwa [add_smul,←add_assoc]⟩

end
end Tame.Arc
