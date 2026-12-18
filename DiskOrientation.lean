module
public import PhaseEdges
public import ConvexPair
public import Coherent

/-!
# Coherent orientation without straight-line coordinates

For each ordered triple add the angle increments of its three edges
seen from the opposite vertices. The sum is a half-turn modulo one.
For adjacent triangles the sums cancel by two products of disjoint
edges and the triangles seen from the respective opposite vertices.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Function Topology Tower PhaseEdges
noncomputable section

namespace OrientDisk
variable {V : Type} [DecidableEq V]

def basis (i : V) : V → ℝ := fun j => if j = i then 1 else 0

def line (x y : V → ℝ) (t : I) := (1-t.val) • x + t.val • y

omit [DecidableEq V] in
@[simp] theorem line_zero (x y : V → ℝ) : line x y 0 = x := by simp [line]
omit [DecidableEq V] in
@[simp] theorem line_one (x y : V → ℝ) : line x y 1 = y := by simp [line]

def edge (i j : V) := line (basis i) (basis j)

def view (f : (V → ℝ) → ℂ) (i j k : V) (t : I) :=
  arg (f (basis i) - f (edge j k t))

def spin (f : (V → ℝ) → ℂ) (i j k : V) := inc (view f i j k)

def sign (f : (V → ℝ) → ℂ) (i j k : V) :=
  spin f i j k + spin f j k i + spin f k i j

theorem rev (f : (V → ℝ) → ℂ) (i j k : V) :
    spin f i k j = -spin f i j k := by
  have e : view f i k j = view f i j k ∘ unitInterval.symm := by
    funext t
    have p : edge k j t = edge j k (unitInterval.symm t) := by
      simp only [edge,line,unitInterval.coe_symm_eq,sub_sub_cancel,add_comm]
    simp only [comp_apply,view,p]
  rw [spin,spin,e]
  by_cases h : Continuous (view f i j k)
  · exact inc_rev h
  have h' : ¬ Continuous (view f i j k ∘ unitInterval.symm) := by
    intro c
    exact h (by simpa [Function.comp_def] using c.comp unitInterval.continuous_symm)
  simp only [inc,dif_neg h,dif_neg h',neg_zero]

theorem swap (f : (V → ℝ) → ℂ) (i j k : V) :
    sign f j i k = -sign f i j k := by
  rw [sign,sign,rev f j k i,rev f i j k,rev f k i j]
  ring

theorem rotate (f : (V → ℝ) → ℂ) (i j k : V) :
    sign f j k i = sign f i j k := by unfold sign;ring

variable [Fintype V] {K : Tower.Complex V} {f : (V → ℝ) → ℂ}
    (c : ContinuousOn f K.points) (inj : InjOn f K.points)
    {i j k l : V} {S R : Finset V}

theorem basis_mem (h : present K S) (m : i ∈ S) : basis i ∈ K.core S := by
  obtain ⟨x,hx,h⟩ := h
  refine ⟨K.face x hx _ (fun a => by simp [basis];split <;> norm_num) (by simp [basis]) ?_,?_⟩
  · intro a ha
    have n : a ≠ i := fun e => h a (e.symm ▸ m) ha
    simp [basis,n]
  intro a ha
  have n : a ≠ i := fun e => ha (e.symm ▸ m)
  simp [basis,n]

omit [DecidableEq V] in
theorem line_mem (h : present K S) {x y} (a : x ∈ K.core S) (b : y ∈ K.core S) (t : I) :
    line x y t ∈ K.core S :=
  core_convex h a b (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)

theorem edge_mem (h : present K S) (a : i ∈ S) (b : j ∈ S) (t : I) :
    edge i j t ∈ K.core S := line_mem h (basis_mem h a) (basis_mem h b) t

omit [DecidableEq V] in
theorem sub_present (h : present K S) (s : R ⊆ S) : present K R := by
  obtain ⟨x,m,n⟩ := h
  exact ⟨x,m,fun i h => n i (s h)⟩

include inj in
theorem outside {x} (a : basis i ∈ K.points) (b : x ∈ K.core S) (m : i ∉ S) :
    f (basis i) - f x ≠ 0 := by
  intro e
  have h := congrFun (inj a b.1 (sub_eq_zero.mp e)) i
  simp [basis,b.2 i m] at h

include c inj in
theorem look (p : present K S) (u : i ∈ S) (v : j ∈ S) (w : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) : Continuous (view f i j k) := by
  have h : present K {j,k} := sub_present p (R := {j,k}) (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  apply arg_cont (continuous_const.sub
    (c.comp_continuous (show Continuous (edge j k) by unfold edge line;fun_prop)
      (fun t => (edge_mem h (by simp) (by simp) t).1)))
  exact fun t => outside inj (basis_mem p u).1 (edge_mem h (by simp) (by simp) t)
    (by simp [ij,ik])

include c inj in
theorem nonzero (p : present K {i,j,k}) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    sign f i j k ≠ 0 := by
  have e (a b : V) (ha : a ∈ ({i,j,k} : Finset V)) (hb : b ∈ ({i,j,k} : Finset V)) (n : a ≠ b) :
      arg (f (basis b) - f (basis a)) = arg (f (basis a) - f (basis b)) + PhaseEdges.turn := by
    rw [← neg_sub (f (basis a)),arg_neg]
    exact outside inj (basis_mem p ha).1
      (basis_mem (sub_present p (R := {b}) (by simp [hb])) (by simp)) (by simp [n])
  have h : modOne (sign f i j k) = PhaseEdges.turn := by
    rw [sign,modOne_add,modOne_add,spin,spin,spin,
      inc_mod (look c inj p (by simp) (by simp) (by simp) ij ik),
      inc_mod (look c inj p (by simp) (by simp) (by simp) jk ij.symm),
      inc_mod (look c inj p (by simp) (by simp) (by simp) ik.symm jk.symm)]
    simp only [view,edge,line_zero,line_one]
    rw [e i j (by simp) (by simp) ij,e i k (by simp) (by simp) ik,
      e j k (by simp) (by simp) jk]
    abel
  exact fun eq => turn_ne (h.symm.trans (by rw [eq,modOne_zero]))

include c inj in
theorem square (p : present K {i,k}) (q : present K {j,l})
    (ij : i ≠ j) (il : i ≠ l) (kj : k ≠ j) (kl : k ≠ l) :
    spin f j i k + spin f k j l = spin f i j l + spin f l i k := by
  have a t := edge_mem (i:=i) (j:=k) p (by simp) (by simp) t
  have b t := edge_mem (i:=j) (j:=l) q (by simp) (by simp) t
  have ne (s t) : f (edge i k s) - f (edge j l t) ≠ 0 := by
    intro h
    have z := inj (a s).1 (b t).1 (sub_eq_zero.mp h)
    have m := K.mass_one _ (a s)
    rw [z] at m
    have e : Tower.Complex.mass {i,k} (edge j l t) = 0 :=
      Finset.sum_eq_zero (fun x hx => (b t).2 x (by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [ij,il,kj,kl]))
    exact zero_ne_one (e.symm.trans m)
  let g := fun x : I × I => arg (f (edge i k x.1) - f (edge j l x.2))
  have ca := c.comp_continuous (show Continuous (edge i k) by unfold edge line;fun_prop)
    (fun t => (a t).1)
  have cb := c.comp_continuous (show Continuous (edge j l) by unfold edge line;fun_prop)
    (fun t => (b t).1)
  have cg : Continuous g := arg_cont ((ca.comp continuous_fst).sub
    (cb.comp continuous_snd)) (fun x => ne _ _)
  have back (t) : inc (fun s => g (s,t)) =
      inc (fun s => arg (f (edge j l t) - f (edge i k s))) := by
    have d (s) : arg (f (edge j l t) - f (edge i k s)) = g (s,t) + PhaseEdges.turn := by
      rw [← neg_sub,arg_neg (ne s t)]
    rw [funext d]
    exact (inc_shift (g := fun s => g (s,t)) (cg.comp (continuous_id.prodMk continuous_const)) PhaseEdges.turn).symm
  have h := inc_rect cg
  rw [back,back] at h
  simp only [g,edge,line_zero,line_one] at h
  exact h

include c inj in
theorem triangle (p : present K {i,j,k}) (q : basis l ∈ K.points)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    spin f l i j + spin f l j k = spin f l i k := by
  let u := fun z : I × I => line (basis i) (edge j k z.2) z.1
  have h (z) : u z ∈ K.core {i,j,k} :=
    line_mem p (basis_mem p (by simp)) (edge_mem p (by simp) (by simp) _) _
  have g := arg_cont (continuous_const.sub
    (c.comp_continuous (show Continuous u by unfold u edge line;fun_prop)
    (fun t => (h t).1))) (fun t => outside inj q (h t) (by simp [li,lj,lk]))
  have e := inc_rect g
  have z : inc (fun _ => arg (f (basis l) - f (basis i))) = 0 := by
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (arg (f (basis l) - f (basis i)))
    rw [inc_of_lift (a := fun _ => r) continuous_const (fun _ => hr)]
    simp
  simp only [Pi.sub_apply,comp_apply,u,edge,line_zero,line_one,z,zero_add] at e
  exact e

include c inj in
theorem adjacent (p : present K {i,j,k}) (q : present K {i,j,l}) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    sign f i j k = -sign f i j l := by
  have ik' : present K {i,k} := sub_present p (by intro x; simp; tauto)
  have jk' : present K {j,k} := sub_present p (by intro x; simp; tauto)
  have il' : present K {i,l} := sub_present q (by intro x; simp; tauto)
  have jl' : present K {j,l} := sub_present q (by intro x; simp; tauto)
  have a := square c inj ik' jl' ij il jk.symm kl
  have b := square c inj il' jk' ij ik jl.symm kl.symm
  have u := triangle c inj p (basis_mem q (i:=l) (by simp)).1 il.symm jl.symm kl.symm
  have v := triangle c inj q (basis_mem p (i:=k) (by simp)).1 ik.symm jk.symm kl
  rw [sign,sign,rev f j i k,rev f j i l]
  linarith

end OrientDisk

/-- A triangulated topological disk has coherent triangle signs with respect
to any homeomorphism to the standard disk. -/
theorem disk_orientation {V : Type} [Fintype V] {K : Tower.Complex V}
    (e : StandardDisk ≃ₜ ↥K.points) : ∃ u : Orientation V, u.Coherent K := by
  classical
  let f (x : V → ℝ) := if h : x ∈ K.points then (e.symm ⟨x,h⟩).val else (0:ℂ)
  have val (x) (h : x ∈ K.points) : f x = (e.symm ⟨x,h⟩).val := dif_pos h
  have c : ContinuousOn f K.points := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show K.points.domRestrict f = Subtype.val ∘ e.symm from funext fun x => val x x.property]
    exact e.symm.continuous.subtype_val
  have inj : InjOn f K.points := by
    intro x hx y hy eq
    rw [val x hx,val y hy] at eq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext eq))
  have sw (i j k) : OrientDisk.sign f i k j = -OrientDisk.sign f i j k := by
    rw [OrientDisk.rotate f j i k,OrientDisk.swap]
  refine ⟨⟨OrientDisk.sign f,sw,OrientDisk.rotate f⟩,?_,?_⟩
  · intro i j k ij ik jk p
    exact OrientDisk.nonzero c inj p ij ik jk
  intro i j k l ij ik jk il jl kl p q
  change OrientDisk.sign f i j k * OrientDisk.sign f i j l < 0
  rw [OrientDisk.adjacent c inj p q ij ik jk il jl kl,neg_mul,← sq]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (OrientDisk.nonzero c inj q ij il jl))

end
end WeakSakuma.Position
end
