module
public import WeakSakuma

/-!
# Relative finite general position in three-space

The vertices in W can move independently. The remaining ones are
fixed. A single choice works for all tetrahedron tests and all
edge-versus-plane direction tests. The proof uses a third finite
difference, with no algebraic independence assumption on the coordinates.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Filter Topology
noncomputable section

def vol (u v w : R3) : ℝ :=
  u.1 * (v.2.1*w.2.2 - v.2.2*w.2.1) +
  u.2.1 * (v.2.2*w.1 - v.1*w.2.2) +
  u.2.2 * (v.1*w.2.1 - v.2.1*w.1)

theorem vol_cont {Y : Type*} [TopologicalSpace Y] {u v w : Y → R3}
    (a : Continuous u) (b : Continuous v) (c : Continuous w) :
    Continuous fun y => vol (u y) (v y) (w y) := by
  unfold vol
  fun_prop

def cube (x y z : R3) (t : ℝ) := vol (x+(t,0,0)) (y+(0,t,0)) (z+(0,0,t))

theorem difference (x y z : R3) (t : ℝ) :
    cube x y z (3*t) - 3*cube x y z (2*t) + 3*cube x y z t - cube x y z 0 =
      6*t^3 := by
  simp only [cube,vol,Prod.fst_add,Prod.snd_add]
  ring

variable {V : Type} {W : Set V}

/-- The three heads may move and the three tails avoid all three heads.
The tails may coincide, for example at the base of a tetrahedron. -/
structure Test (W : Set V) where
  i : V
  j : V
  k : V
  a : V
  b : V
  c : V
  wi : i ∈ W
  wj : j ∈ W
  wk : k ∈ W
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  fa : a ≠ i ∧ a ≠ j ∧ a ≠ k
  fb : b ≠ i ∧ b ≠ j ∧ b ≠ k
  fc : c ≠ i ∧ c ≠ j ∧ c ≠ k

instance tests_finite [Finite V] : Finite (Test W) := by
  apply Finite.of_injective (fun e : Test W => (e.i,e.j,e.k,e.a,e.b,e.c))
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ eq
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

namespace Test
variable (e : Test W)

def value (p : V → R3) := vol (p e.i-p e.a) (p e.j-p e.b) (p e.k-p e.c)

theorem open_good : IsOpen {p | e.value p ≠ 0} :=
  isOpen_ne_fun (vol_cont ((continuous_apply _).sub (continuous_apply _))
    ((continuous_apply _).sub (continuous_apply _))
    ((continuous_apply _).sub (continuous_apply _))) continuous_const

open scoped Classical in
def perturb (p : V → R3) (t : ℝ) (v : V) : R3 :=
  p v + if v = e.i then (t,0,0) else if v = e.j then (0,t,0)
    else if v = e.k then (0,0,t) else 0

theorem perturb_zero (p : V → R3) : e.perturb p 0 = p := by
  funext v
  unfold perturb
  split_ifs <;> exact add_zero _

theorem perturb_cont (p : V → R3) : Continuous (e.perturb p) := by
  apply continuous_pi
  intro v
  unfold perturb
  by_cases i : v = e.i
  · simp only [if_pos i]; fun_prop
  by_cases j : v = e.j
  · simp only [if_neg i,if_pos j]; fun_prop
  by_cases k : v = e.k
  · simp only [if_neg i,if_neg j,if_pos k]; fun_prop
  simp only [if_neg i,if_neg j,if_neg k]
  exact continuous_const

theorem fixed (p : V → R3) (t : ℝ) {v : V} (h : v ∉ W) :
    e.perturb p t v = p v := by
  have i : v ≠ e.i := fun q => h (q.symm ▸ e.wi)
  have j : v ≠ e.j := fun q => h (q.symm ▸ e.wj)
  have k : v ≠ e.k := fun q => h (q.symm ▸ e.wk)
  simp [perturb,i,j,k]

theorem changed (p : V → R3) (t : ℝ) :
    e.value (e.perturb p t) = cube (p e.i-p e.a) (p e.j-p e.b) (p e.k-p e.c) t := by
  simp only [value,perturb,if_true,if_neg e.ij.symm,if_neg e.ik.symm,if_neg e.jk.symm,
    if_neg e.fa.1,if_neg e.fa.2.1,if_neg e.fa.2.2,if_neg e.fb.1,if_neg e.fb.2.1,
    if_neg e.fb.2.2,if_neg e.fc.1,if_neg e.fc.2.1,if_neg e.fc.2.2,add_zero,cube]
  congr 1 <;> simp only [sub_eq_add_neg,add_right_comm]

theorem avoid {U : Set (V → R3)} (op : IsOpen U) {p : V → R3} (hp : p ∈ U) :
    ∃ q ∈ U, EqOn q p Wᶜ ∧ e.value q ≠ 0 := by
  have near (r : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), e.perturb p (r*t) ∈ U := by
    have h : Continuous (fun t => e.perturb p (r*t)) :=
      (e.perturb_cont p).comp (continuous_const.mul continuous_id)
    exact h.continuousWithinAt (op.mem_nhds (by simpa only [mul_zero,e.perturb_zero] using hp))
  obtain ⟨t,ht,h1,h2,h3⟩ := (show ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t > 0 from self_mem_nhdsWithin).and
    ((near 1).and ((near 2).and (near 3))) |>.exists
  rw [one_mul] at h1
  by_contra no
  have van (s) (h : e.perturb p s ∈ U) :
      cube (p e.i-p e.a) (p e.j-p e.b) (p e.k-p e.c) s = 0 := by
    rw [← e.changed]
    by_contra ne
    exact no ⟨_,h,fun _ hv => e.fixed p s hv,ne⟩
  have eq := difference (p e.i-p e.a) (p e.j-p e.b) (p e.k-p e.c) t
  rw [van _ h3,van _ h2,van _ h1,van 0 (by rwa [e.perturb_zero])] at eq
  have pos : 0 < 6*t^3 := by positivity
  linarith

end Test

def Generic (W : Set V) (p : V → R3) := ∀ e : Test W, e.value p ≠ 0

theorem simultaneous [Finite V] (W : Set V) {U : Set (V → R3)}
    (op : IsOpen U) {p : V → R3} (hp : p ∈ U) :
    ∃ q ∈ U, EqOn q p Wᶜ ∧ Generic W q := by
  have aux (S : Set (Test W)) (finite : S.Finite) :
      ∃ q ∈ U, EqOn q p Wᶜ ∧ ∀ e ∈ S, e.value q ≠ 0 := by
    induction S,finite using Set.Finite.induction_on with
    | empty => exact ⟨p,hp,fun _ _ => rfl,by simp⟩
    | @insert e S _ fin ih =>
      obtain ⟨q,hq,eq,g⟩ := ih
      have isopen : IsOpen (U ∩ ⋂ a ∈ S, {x | a.value x ≠ 0}) :=
        op.inter (fin.isOpen_biInter fun a _ => a.open_good)
      obtain ⟨r,⟨hr,good⟩,er,gr⟩ := e.avoid isopen
        (p := q) ⟨hq,mem_iInter₂.mpr g⟩
      refine ⟨r,hr,er.trans eq,fun a ha => ?_⟩
      rcases mem_insert_iff.mp ha with rfl|h
      · exact gr
      exact mem_iInter₂.mp good a h
  obtain ⟨q,hq,eq,g⟩ := aux univ finite_univ
  exact ⟨q,hq,eq,fun e => g e (mem_univ e)⟩

end
end WeakSakuma.Position
end
