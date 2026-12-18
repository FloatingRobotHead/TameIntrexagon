module

public import RayBridge
public import Statement

@[expose] public section

namespace Tame.Tubular
open Set Function Topology Filter WeakSakuma WeakSakuma.Radial
noncomputable section

/- Each edge has its own linear coordinates. This PL change of coordinates
is the identity near the start and the required shear near the finish. -/
def stretch (s : ℝ) := max s (2*s-1/2)
def shrink (s : ℝ) := min s (s/2+1/4)

@[simp] theorem left_stretch (s : ℝ) : shrink (stretch s) = s := by
  unfold shrink stretch
  simp only [max_def,min_def]; split_ifs <;> linarith

@[simp] theorem right_stretch (s : ℝ) : stretch (shrink s) = s := by
  unfold stretch shrink
  simp only [max_def,min_def]; split_ifs <;> linarith

def adj (a s y : ℝ) := shrink (stretch s - 2*a*y) + 2*a*y
def back (a s y : ℝ) := shrink (stretch (s - 2*a*y) + 2*a*y)
def tilt (s y : ℝ) := max 0 (s-1/2+y) - max 0 (s-1/2)

def bend (a b : ℝ) : R3 ≃ₜ R3 where
  toFun p := (adj a p.1 p.2.1, p.2.1, p.2.2 + b * tilt p.1 p.2.1)
  invFun p := (back a p.1 p.2.1, p.2.1, p.2.2 - b * tilt (back a p.1 p.2.1) p.2.1)
  left_inv := by
    rintro ⟨s,y,z⟩
    simp [adj,back]
  right_inv := by
    rintro ⟨s,y,z⟩
    simp [adj,back]
  continuous_toFun := by unfold adj stretch shrink tilt; fun_prop
  continuous_invFun := by unfold back stretch shrink tilt; fun_prop

theorem bend_zero (a b s : ℝ) : bend a b (s,0) = (s,0) := by
  simp [bend,adj,tilt]

theorem bend_left {a b s y z : ℝ} (hs : s ≤ 1/4) (hy : |y| ≤ 1/8)
    (ha : |2*a*y| ≤ 1/8) : bend a b (s,y,z) = (s,y,z) := by
  rw [abs_le] at hy ha
  simp only [bend, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, adj, tilt, stretch, shrink, max_eq_left (show 2*s-1/2 ≤ s by linarith),
    max_eq_left (show s-1/2+y ≤ 0 by linarith), max_eq_left (show s-1/2 ≤ 0 by linarith),
    min_eq_left (show s-2*a*y ≤ (s-2*a*y)/2+1/4 by linarith)]
  simp

theorem bend_right {a b s y z : ℝ} (hs : 3/4 ≤ s) (hy : |y| ≤ 1/8)
    (ha : |2*a*y| ≤ 1/8) : bend a b (s,y,z) = (s+a*y,y,z+b*y) := by
  rw [abs_le] at hy ha
  simp only [bend, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, adj,tilt,stretch,shrink,
    max_eq_right (show s ≤ 2*s-1/2 by linarith),
    max_eq_right (show 0 ≤ s-1/2+y by linarith), max_eq_right (show 0 ≤ s-1/2 by linarith),
    min_eq_right (show (2*s-1/2-2*a*y)/2+1/4 ≤ 2*s-1/2-2*a*y by linarith)]
  congr 1 <;> ring_nf

/-- A continuous selection from a finite family of affine formulas, with
continuity left to the enclosing homeomorphism. -/
def Rule (f : R3 → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c l a b : ι → ℝ),
    ∀ s y z : ℝ, ∃ i, f (s,y,z) = c i + l i * s + a i * y + b i * z

namespace Rule
variable {f g : R3 → ℝ}

theorem const (c : ℝ) : Rule (fun _ => c) :=
  ⟨Unit,inferInstance,fun _ => c,0,0,0,fun _ _ _ => ⟨(), by simp⟩⟩
theorem fst : Rule (fun p => p.1) :=
  ⟨Unit,inferInstance,0,1,0,0,fun _ _ _ => ⟨(), by simp⟩⟩
theorem y : Rule (fun p => p.2.1) :=
  ⟨Unit,inferInstance,0,0,1,0,fun _ _ _ => ⟨(), by simp⟩⟩
theorem z : Rule (fun p => p.2.2) :=
  ⟨Unit,inferInstance,0,0,0,1,fun _ _ _ => ⟨(), by simp⟩⟩

theorem add (hf : Rule f) (hg : Rule g) : Rule (fun p => f p + g p) := by
  obtain ⟨I,hI,c,l,a,b,h⟩ := hf
  obtain ⟨J,hJ,d,m,u,v,k⟩ := hg
  refine ⟨I × J,inferInstance,fun p => c p.1 + d p.2,fun p => l p.1 + m p.2,
    fun p => a p.1 + u p.2,fun p => b p.1 + v p.2,fun s y z => ?_⟩
  obtain ⟨i,hi⟩ := h s y z
  obtain ⟨j,hj⟩ := k s y z
  exact ⟨(i,j),by dsimp; rw [hi,hj]; ring⟩

theorem mul (r : ℝ) (hf : Rule f) : Rule (fun p => r * f p) := by
  obtain ⟨I,hI,c,l,a,b,h⟩ := hf
  refine ⟨I,hI,fun i => r*c i,fun i => r*l i,fun i => r*a i,fun i => r*b i,
    fun s y z => ?_⟩
  obtain ⟨i,hi⟩ := h s y z
  exact ⟨i,by dsimp; rw [hi]; ring⟩

theorem sub (hf : Rule f) (hg : Rule g) : Rule (fun p => f p - g p) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem select (hf : Rule f) (hg : Rule g) {q : R3 → ℝ}
    (choose : ∀ p, q p = f p ∨ q p = g p) : Rule q := by
  obtain ⟨I,hI,c,l,a,b,h⟩ := hf
  obtain ⟨J,hJ,d,m,u,v,k⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim c d,Sum.elim l m,Sum.elim a u,
    Sum.elim b v,fun s y z => ?_⟩
  rcases choose (s,y,z) with e|e
  · obtain ⟨i,hi⟩ := h s y z
    exact ⟨.inl i,e.trans hi⟩
  · obtain ⟨j,hj⟩ := k s y z
    exact ⟨.inr j,e.trans hj⟩

theorem max' (hf : Rule f) (hg : Rule g) : Rule (fun p => max (f p) (g p)) :=
  hf.select hg fun _ => max_choice _ _
theorem min' (hf : Rule f) (hg : Rule g) : Rule (fun p => min (f p) (g p)) :=
  hf.select hg fun _ => min_choice _ _

theorem adj_rule (a : ℝ) : Rule (fun p => adj a p.1 p.2.1) := by
  have t := (fst.max' ((fst.mul 2).sub (const (1/2)))).sub (y.mul (2*a))
  unfold adj shrink stretch
  simp only [div_eq_inv_mul]
  simpa only [div_eq_inv_mul] using (t.min' ((t.mul (2:ℝ)⁻¹).add (const (1/4)))).add (y.mul (2*a))

theorem tilt_rule (b : ℝ) : Rule (fun p => p.2.2 + b * tilt p.1 p.2.1) := by
  have t := fst.sub (const (1/2))
  exact z.add ((((const 0).max' (t.add y)).sub ((const 0).max' t)).mul b)
end Rule
end
end Tame.Tubular
