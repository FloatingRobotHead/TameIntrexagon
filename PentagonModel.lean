module

public import PentagonWeights
public import Tame.TriangleTest

@[expose] public section

/-!
# From the model pentagon to a triangle marker

The two coordinates give the coefficients along the differences F−E and
G−E. The normalized weights then yield affine equalities in the original
space. This step requires no independence of the two differences.
-/
namespace Tame.Triangle

theorem pentagon_model {E Q F G T : Space} {p b d x y : ℝ}
    (hb : 1 < b) (bd : b < d) (hp : p < 1) (hx : 0 < x) (hy : 0 < y)
    (low : y < d*p) (high : (d-1)*x + (b-1)*y < (d-b)*(1-p))
    (ee : Q-E = (b*(1-p)-x) • (F-E) + (b*p+x) • (G-E))
    (et : T-E = (d*(1-p)+y) • (F-E) + (d*p-y) • (G-E)) :
    Nonempty (Marker E Q F G T) := by
  obtain ⟨a,z,w,t,l,m,ha,hz,hw,ht,hl,hm,sumd,sumq,dw,dy,be,xe⟩ :=
    pentagon_weights hb bd hp hx hy low high
  have dn : d ≠ 0 := (zero_lt_one.trans (hb.trans bd)).ne'
  have ez : z = d*p-y := by linear_combination dy + p * dw
  have ew : w = d*(1-p)+y := by linear_combination (1-p) * dw - dy
  have qg : b*p+x = t*z + l + m*(z/(z+w)) := by
    have div : (d*p-y)/d = p + -y/d := by field_simp; ring
    rw [dw,ez,div]
    linear_combination p * be + xe
  have qf : b*(1-p)-x = t*w + m*(w/(z+w)) := by
    have div : (d*(1-p)+y)/d = 1-p - -y/d := by field_simp; ring
    rw [dw,ew,div]
    linear_combination (1-p) * be - xe
  have tip : T-E = w • (F-E) + z • (G-E) := by rw [ew,ez,et]
  have inside : Q-E = t • (T-E) + l • (G-E) +
      m • ((z/(z+w)) • (G-E) + (w/(z+w)) • (F-E)) := by
    rw [ee,qf,qg,tip]
    module
  refine ⟨⟨a,z,w,t,l,m,ha,hz,hw,ht,hl,hm,sumd,sumq,?_,?_⟩⟩
  · calc
      T = (T-E) + (z+w-a) • E := by rw [sumd,one_smul,sub_add_cancel]
      _ = _ := by rw [tip]; module
  · have mix : z/(z+w)+w/(z+w) = 1 := by rw [← add_div,dw,div_self dn]
    calc
      Q = (Q-E) + (t+l+m*(z/(z+w)+w/(z+w))) • E := by
        rw [mix,mul_one,sumq,one_smul,sub_add_cancel]
      _ = _ := by rw [inside]; module

end Tame.Triangle
