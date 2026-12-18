module

public import MarkerPerturb

@[expose] public section

/-!
# Recovering a strict pentagon from its planar coefficients

The two adjacent minors determine the positive weights at the endpoint
and at the crossing. Normalization fixes their sum with the tip weight.
-/
namespace Tame.Triangle

theorem recover_marker {E M Q F G T : Space} {v d : Coeff}
    (core : markerCore v d) (nv : Normal v) (nd : Normal d)
    (zv : v.1 = 0) (zd : d.1 = 0) (ev : point E M F G v = Q)
    (ed : point E M F G d = T) : Nonempty (Marker E Q F G T) := by
  obtain ⟨v₀,r,s,c⟩ := v
  obtain ⟨d₀,z,w,a⟩ := d
  change v₀ = 0 at zv
  change d₀ = 0 at zd
  subst v₀ d₀
  simp only [point,Normal,neg_zero,zero_smul,zero_add] at nv nd ev ed
  obtain ⟨⟨_,_,hc⟩,⟨hz,hw,ha⟩,zw,_,wa⟩ := core
  change 0 < c at hc
  change 0 < z at hz
  change 0 < w at hw
  change 0 < a at ha
  change s*z < r*w at zw
  change c*w < s*a at wa
  let t := c/a
  let l := (r*w-s*z)/w
  let m := (s-t*w)*(z+w)/w
  have hzw := add_pos hz hw
  have ht : 0 < t := div_pos hc ha
  have hl : 0 < l := div_pos (sub_pos.mpr zw) hw
  have ta : t*a = c := div_mul_cancel₀ _ ha.ne'
  have diff : 0 < s-t*w := by
    apply pos_of_mul_pos_left _ ha.le
    convert sub_pos.mpr wa using 1
    linear_combination -w * ta
  have hm : 0 < m := div_pos (mul_pos diff hzw) hw
  have lw : l*w = r*w-s*z := div_mul_cancel₀ _ hw.ne'
  have mw : m*w = (s-t*w)*(z+w) := div_mul_cancel₀ _ hw.ne'
  have sw : m*(w/(z+w)) = s-t*w := by
    rw [← mul_div_assoc,mw,mul_div_cancel_right₀ _ hzw.ne']
  have eqs : s = t*w + m*(w/(z+w)) := by rw [sw]; ring
  have eqr : r = t*z + l + m*(z/(z+w)) := by
    apply mul_right_cancel₀ hw.ne'
    have e : m*(z/(z+w))*w = m*(w/(z+w))*z := by ring
    rw [add_mul,e,sw]
    linear_combination -lw
  have mix : z/(z+w)+w/(z+w) = 1 := by rw [← add_div,div_self hzw.ne']
  have sum : t+l+m = 1 := by
    linear_combination nv - t*nd - eqr - eqs - m*mix - ta
  refine ⟨⟨a,z,w,t,l,m,ha,hz,hw,ht,hl,hm,nd,sum,ed.symm,?_⟩⟩
  rw [← ev,← ed,eqr,eqs,← ta]
  module

end Tame.Triangle
