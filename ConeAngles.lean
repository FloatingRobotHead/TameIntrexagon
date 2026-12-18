module

public import StrictAngle
public import Arbitrary

@[expose] public section
namespace Tame.Curvature
open Real InnerProductGeometry Tame.Direct Tame.Triangle Tame.Hull
noncomputable section
def visual6 (v : V6) (o : Space) : ℝ :=
  ∑ i : Fin 6, angle (v i-o) (v (i+1)-o)

set_option maxHeartbeats 1000000 in
lemma alternating_rays {d : Fin 6 → Space} {r : Space} (nz : r ≠ 0)
    {a b c e f g h j A B C D : ℝ}
    (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (e0 : 0≤e)
    (f0 : 0≤f) (g0 : 0≤g) (h0 : 0≤h) (j0 : 0≤j)
    (A0 : 0<A) (B0 : 0<B) (C0 : 0<C) (D0 : 0<D)
    (eq0 : A • (-r) = a • d 0 + b • d 1)
    (eq1 : B • r = c • d 1 + e • d 2)
    (eq3 : C • (-r) = f • d 3 + g • d 4)
    (eq4 : D • r = h • d 4 + j • d 5)
    (strict : angle r (d 3) < angle r (d 2) + angle (d 2) (d 3)) :
    4*π < ∑ i : Fin 6, angle (d i) (d (i+1)) := by
  have s0 := splitAngle a0 b0 A0 (neg_ne_zero.mpr nz) eq0
  have s1 := splitAngle c0 e0 B0 nz eq1
  have s3 := splitAngle f0 g0 C0 (neg_ne_zero.mpr nz) eq3
  have s4 := splitAngle h0 j0 D0 nz eq4
  have h1 := angle_le_angle_add_angle (-r) (d 1) r
  have h2 := angle_le_angle_add_angle r (d 3) (-r)
  have h3 := angle_le_angle_add_angle (-r) (d 4) r
  have h4 := angle_le_angle_add_angle r (d 5) (-r)
  have h4b := angle_le_angle_add_angle (d 5) (d 0) (-r)
  rw [angle_neg_self_of_ne_zero nz] at h1 h3
  rw [angle_self_neg_of_ne_zero nz] at h2 h4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 4*π < angle (d 0) (d 1) + (angle (d 1) (d 2) + (angle (d 2) (d 3) + (angle (d 3) (d 4) + (angle (d 4) (d 5) + angle (d 5) (d 0)))))
  linarith only [s0,s1,s3,s4,h1,h2,h3,h4,h4b,strict]

set_option maxHeartbeats 2000000 in
theorem cone_model {v : V6} {a u w z b c x y : ℝ}
    (sp : Basis4 (v 0) (v 1) (v 3) (v 4))
    (nv : Normal (u,z,w,a)) (nd : Normal (c,x,y,b))
    (ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2)
    (ed : point (v 0) (v 1) (v 3) (v 4) (c,x,y,b) = v 5)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) (hz : 0<z)
    (hu : 0<b*u-a*c) (hr : 0<y*z-w*x) (ht : 0<b*w-a*y) :
    ∃ o : Space, (∀ i, v i ≠ o) ∧ 4*π < visual6 v o := by
  let l := b*u-a*c
  let P := mix w z (v 3) (v 4)
  let Q := mix l b (v 1) (v 2)
  let o := (1/2:ℝ) • (P+Q)
  let r := (1/2:ℝ) • (Q-P)
  let d (i : Fin 6) := v i-o
  have lp : 0<l := hu
  have pe : (w+z) • P = w • v 3 + z • v 4 := by
    simp only [P,mix,smul_smul,mul_inv_cancel₀ (add_pos hw hz).ne',one_smul]
  have qe : (l+b) • Q = l • v 1 + b • v 2 := by
    simp only [Q,mix,smul_smul,mul_inv_cancel₀ (add_pos lp hb).ne',one_smul]
  have pn : P ≠ Q := by
    intro eq
    have pco : coeff (v 0) (v 1) (v 3) (v 4) P = (0,z/(w+z),w/(w+z),0) := by
      apply coeff_unique sp
      · change -(0:ℝ)+z/(w+z)+w/(w+z)-0=1
        field_simp; ring
      · simp only [point,P,mix,div_eq_mul_inv]; module
    have qco : coeff (v 0) (v 1) (v 3) (v 4) Q =
        ((b*u-l)/(l+b),b*z/(l+b),b*w/(l+b),b*a/(l+b)) := by
      apply coeff_unique sp
      · change -((b*u-l)/(l+b))+b*z/(l+b)+b*w/(l+b)-b*a/(l+b)=1
        field_simp [(add_pos lp hb).ne']
        change -u+z+w-a=1 at nv
        nlinarith [nv]
      · dsimp [Q]; rw [←ev]; simp only [point,mix,div_eq_mul_inv]; module
    rw [eq,qco] at pco
    have zero := congrArg (fun t : Coeff => t.2.2.2) pco
    exact (div_pos (mul_pos hb ha) (add_pos hu hb)).ne' zero
  have rn : r ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr pn.symm)
  have p : (w+z) • (-r) = w • d 3 + z • d 4 := by
    calc
      _ = (w+z) • P - (w+z) • o := by dsimp [o,r]; module
      _ = _ := by rw [pe]; dsimp [d]; module
  have q : (l+b) • r = l • d 1 + b • d 2 := by
    calc
      _ = (l+b) • Q - (l+b) • o := by dsimp [o,r]; module
      _ = _ := by rw [qe]; dsimp [d]; module
  have norms : b*(w+z)-(l+b)=b*a+a*c := by
    change -u+z+w-a=1 at nv
    dsimp [l]; nlinarith [nv]
  have red : (b*a) • d 0 + (a*c) • d 1 = b • ((w+z) • (-r)) - (l+b) • r := by
    rw [p,q]
    dsimp [d]
    rw [←ev]
    simp only [point,l]
    have norm := nv
    change -u+z+w-a=1 at norm
    have ez : z=1+a+u-w := by linarith
    rw [ez]
    module
  have blue : (a*(y*z-w*x)) • d 4 + (a*w) • d 5 =
      w • ((l+b) • r) - (b*w-a*y) • ((w+z) • (-r)) := by
    rw [p,q]
    dsimp [d]; rw [←ev,←ed]
    simp only [point,l]
    change -u+z+w-a=1 at nv
    change -c+x+y-b=1 at nd
    have ez : z=1+a+u-w := by linarith
    have ex : x=1+b+c-y := by linarith
    rw [ez,ex]
    module
  obtain ⟨F,s,f0,f1,f3,f4⟩ := heights sp (-c) b 0 0
  obtain ⟨G,t,g0,g1,g3,g4⟩ := heights sp 0 0 z (-w)
  have f2 : F (v 2)-s = -l := by
    rw [←ev,value_of_point F s nv,f0,f1,f3,f4]; dsimp [l]; ring
  have g2 : G (v 2)-t = 0 := by
    rw [←ev,value_of_point G t nv,g0,g1,g3,g4]; ring
  have g5 : G (v 5)-t = y*z-w*x := by
    rw [←ed,value_of_point G t nd,g0,g1,g3,g4]; ring
  have fp : F P-s=0 := by
    have e := mix_val hw hz (v 3) (v 4) F s
    rw [f3,f4] at e
    exact (mul_eq_zero.mp (by linarith only [e] : (w+z)*(F P-s)=0)).resolve_left (add_pos hw hz).ne'
  have fq : F Q-s=0 := by
    have e := mix_val lp hb (v 1) (v 2) F s
    rw [f1,f2] at e
    exact (mul_eq_zero.mp (by nlinarith only [e] : (l+b)*(F Q-s)=0)).resolve_left (add_pos lp hb).ne'
  have gp : G P-t=0 := by
    have e := mix_val hw hz (v 3) (v 4) G t
    rw [g3,g4] at e
    exact (mul_eq_zero.mp (by nlinarith only [e] : (w+z)*(G P-t)=0)).resolve_left (add_pos hw hz).ne'
  have gq : G Q-t=0 := by
    have e := mix_val lp hb (v 1) (v 2) G t
    rw [g1,g2] at e
    exact (mul_eq_zero.mp (by nlinarith only [e] : (l+b)*(G Q-t)=0)).resolve_left (add_pos lp hb).ne'
  have fo : F o=s := by dsimp [o]; simp only [map_smul,map_add,smul_eq_mul]; linarith only [fp,fq]
  have go : G o=t := by dsimp [o]; simp only [map_smul,map_add,smul_eq_mul]; linarith only [gp,gq]
  have fr : F r=0 := by dsimp [r]; simp only [map_smul,map_sub,smul_eq_mul]; linarith only [fp,fq]
  have gr : G r=0 := by dsimp [r]; simp only [map_smul,map_sub,smul_eq_mul]; linarith only [gp,gq]
  have fd (i) : F (d i)=F (v i)-s := by dsimp only [d]; rw [map_sub,fo]
  have gd (i) : G (d i)=G (v i)-t := by dsimp only [d]; rw [map_sub,go]
  have dn (i : Fin 6) : d i≠0 := by
    intro eq
    have ff := congrArg F eq
    have gg := congrArg G eq
    rw [fd,map_zero] at ff
    rw [gd,map_zero] at gg
    fin_cases i
    · exact (neg_ne_zero.mpr hc.ne') (f0.symm.trans ff)
    · exact hb.ne' (f1.symm.trans ff)
    · exact (neg_ne_zero.mpr lp.ne') (f2.symm.trans ff)
    · exact hz.ne' (g3.symm.trans gg)
    · exact (neg_ne_zero.mpr hw.ne') (g4.symm.trans gg)
    · exact hr.ne' (g5.symm.trans gg)
  refine ⟨o,fun i => sub_ne_zero.mp (dn i),?_⟩
  apply alternating_rays rn (mul_pos hb ha).le (mul_pos ha hc).le lp.le hb.le hw.le hz.le (mul_pos ha hr).le (mul_pos ha hw).le
    (add_pos (mul_pos hb (add_pos hw hz)) (add_pos lp hb)) (add_pos lp hb) (add_pos hw hz)
    (add_pos (mul_pos hw (add_pos lp hb)) (mul_pos ht (add_pos hw hz)))
  · rw [red]; module
  · exact q
  · exact p
  · rw [blue]; module
  exact strict_angle F G fr (by rw [fd,f3]) (by rw [fd,f2]; exact neg_ne_zero.mpr lp.ne')
    gr (by rw [gd,g3]; exact hz.ne')
end
end Tame.Curvature
