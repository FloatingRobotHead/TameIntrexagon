module

public import OrientedSum
public import Tame.CubeMesh

@[expose] public section

/-!
# Oriented degree on a periodic cube

A wall contributes minus its lower face and a seam contributes plus
its lower face. Each term also carries the direction sign in the
oriented coboundary. Neither multiplication by that sign nor negation
can turn a nonzero total into zero, even over a composite modulus.
-/
namespace Tame.Oriented
open Function Set Filter Topology
open Tame.Grid (Pt)
variable {ι : Type} [Fintype ι] {d : ℕ}

section Faces
variable [LinearOrder ι] {N : ℕ}
variable {f : ι → Pt ι → ZMod d} {l : List ι} {i : ι}

omit [Fintype ι] in
private lemma wall_zero (walls : Walls N f l) {j : ι} (hj : j ∈ l)
    {T : Finset ι} (out : j ∉ T) (p : Pt ι) (n : ℕ) (face : n = 0 ∨ n = N) :
    vol f l T (update p j n) = 0 := by
  apply vol_zero f l T _ hj
  intro q _ same
  have eq : q j = n := (same j out).trans (update_self _ _ _)
  rcases face with e|e
  · rw [(walls j hj q).1 (eq.trans e),(walls j hj _).1 ((update_self _ _ _).trans e)]
  · rw [(walls j hj q).2 (eq.trans e),(walls j hj _).2 ((update_self _ _ _).trans e)]


private lemma peel (hi : i ∉ l) (walls : Walls N f l) (G : Pt ι → ZMod d)
    (jump : ∀ p : Pt ι, f i (update p i N) * vol f l l.toFinset (update p i N) -
        f i (update p i 0) * vol f l l.toFinset (update p i 0) = G (update p i 0)) :
    total N (i::l).toFinset (vol f (i::l) (i::l).toFinset) =
      sign d (i::l).toFinset i * total N l.toFinset G := by
  have out : i ∉ l.toFinset := by simpa using hi
  rw [vol,stokes,Finset.sum_eq_single_of_mem i (by simp)]
  · rw [List.toFinset_cons,Finset.erase_insert out]
    apply congrArg (fun a => sign d (insert i l.toFinset) i * a)
    apply total_congr_on
    intro p _ off
    rw [jump p,← off i out,update_eq_self]
  · intro j hj ji
    have mem : j ∈ l := by simpa [ji] using hj
    let T := (i::l).toFinset.erase j
    have outj : j ∉ T := Finset.notMem_erase j _
    rw [sign_survives]
    change total N T _ = 0
    rw [← total_zero (d := d) N T]
    apply total_congr
    intro p
    rw [wall_zero walls mem outj p N (Or.inr rfl),wall_zero walls mem outj p 0 (Or.inl rfl)]
    simp

variable [Nontrivial (ZMod d)]

theorem degree_one (nd : l.Nodup) (walls : Walls N f l) :
    total N l.toFinset (vol f l l.toFinset) ≠ 0 := by
  induction l with
  | nil => simp [vol]
  | cons i l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have rest : Walls N f l := fun j hj => walls j (List.mem_cons_of_mem i hj)
    have e := peel (i := i) out rest (fun p => -vol f l l.toFinset p) (fun p => by
      rw [(walls i (by simp) _).2 (update_self _ _ _),
        (walls i (by simp) _).1 (update_self _ _ _),zero_mul,one_mul,zero_sub])
    rw [e,ne_eq,sign_survives]
    simpa only [total,Finset.sum_neg_distrib,neg_eq_zero] using (ih nd rest)

theorem seam_degree (nd : l.Nodup) (out : i ∉ l) (walls : Walls N f l)
    (jump : ∀ p, f i (update p i N) = f i (update p i 0) + 1)
    (period : ∀ j ∈ l, ∀ p, f j (update p i N) = f j (update p i 0)) :
    total N (i::l).toFinset (vol f (i::l) (i::l).toFinset) ≠ 0 := by
  have e := peel out walls (vol f l l.toFinset) (fun p => by
    rw [vol_faces f l l.toFinset p (by simpa using out) period,jump p,add_mul,one_mul,
      add_sub_cancel_left])
  rw [e,ne_eq,sign_survives]
  exact degree_one nd walls

/-- Local constancy of at least one color per cell contradicts a jump by
one on the seam and the prescribed colors on the remaining faces. -/
theorem grid_impossible (i : ι)
    (walls : ∀ j, j ≠ i → ∀ p : Pt ι, (p j = 0 → f j p = 1) ∧ (p j = N → f j p = 0))
    (jump : ∀ p, f i (update p i N) = f i (update p i 0) + 1)
    (period : ∀ j, j ≠ i → ∀ p, f j (update p i N) = f j (update p i 0))
    (cells : ∀ p : Pt ι, ∃ j, ∀ q : Pt ι, (∀ a, p a ≤ q a ∧ q a ≤ p a + 1) →
        f j q = f j p) : False := by
  let l := (Finset.univ.erase i).toList
  have mem (j) : j ∈ l ↔ j ≠ i := by simp [l]
  have wh : Walls N f l := fun j hj => walls j ((mem j).mp hj)
  have deg := seam_degree (i := i) (Finset.nodup_toList _) (by simp) wh jump
    (fun j hj => period j ((mem j).mp hj))
  let S := (i::l).toFinset
  have full (a) : a ∈ i::l := List.mem_cons.mpr ((eq_or_ne a i).imp_right (mem a).mpr)
  have zero : total N S (vol f (i::l) S) = 0 := by
    rw [← total_zero (d := d) N S]
    apply total_congr
    intro p
    obtain ⟨j,hj⟩ := cells p
    apply vol_zero f _ S p (full j)
    intro q hq _
    exact hj q fun a => hq a (List.mem_toFinset.mpr (full a))
  exact deg zero


end Faces

/- The mesh argument uses equality of labels only. -/
theorem mesh_monotone {R : Type} (g : ι → (ι → Time) → R)
    (locality : ∀ x : ι → Time, ∃ i : ι, ∀ᶠ y in 𝓝 x, g i y = g i x) :
    ∃ (N : ℕ) (t : ℕ → Time), t 0 = 0 ∧ Monotone t ∧ (∀ n ≥ N, t n = 1) ∧
      ∀ p : ι → ℕ, ∃ i, ∀ q : ι → ℕ, (∀ j, p j ≤ q j ∧ q j ≤ p j + 1) →
        g i (t ∘ q) = g i (t ∘ p) := by
  choose idx hidx using locality
  let U (x : ι → Time) := interior {y | g (idx x) y = g (idx x) x}
  have cover : univ ⊆ ⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hidx x)⟩
  obtain ⟨δ,pos,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => isOpen_interior) cover
  have h : (0:ℝ) ≤ 1 := zero_le_one
  have step := half_pos pos
  let t := Icc.addNSMul h (δ / 2)
  have mono : Monotone t := Icc.monotone_addNSMul h step.le
  obtain ⟨N,stop⟩ := Icc.addNSMul_eq_right h step
  refine ⟨N,t,Subtype.ext (Icc.addNSMul_zero h),mono,
    fun n hn => Subtype.ext (stop n hn),?_⟩
  intro p
  obtain ⟨x,sub⟩ := ball (t ∘ p) trivial
  have eq (y) (hy : dist y (t ∘ p) < δ) : g (idx x) y = g (idx x) x :=
    show y ∈ {z | g (idx x) z = g (idx x) x} from interior_subset (sub (Metric.mem_ball.mpr hy))
  refine ⟨idx x, fun q hq => (eq (t ∘ q) ?_).trans (eq _ (by simpa using pos)).symm⟩
  apply (dist_pi_lt_iff pos).mpr
  intro j
  have range : t (q j) ∈ Icc (t (p j)) (t (p j + 1)) :=
    ⟨mono (hq j).1,mono (hq j).2⟩
  exact (Icc.abs_sub_addNSMul_le h step.le _ range).trans_lt (half_lt_self pos)

theorem mesh {R : Type} (g : ι → (ι → Time) → R)
    (locality : ∀ x : ι → Time, ∃ i : ι, ∀ᶠ y in 𝓝 x, g i y = g i x) :
    ∃ (N : ℕ) (t : ℕ → Time), t 0 = 0 ∧ t N = 1 ∧
      ∀ p : ι → ℕ, ∃ i, ∀ q : ι → ℕ, (∀ j, p j ≤ q j ∧ q j ≤ p j + 1) →
        g i (t ∘ q) = g i (t ∘ p) := by
  obtain ⟨N,t,ht,_,stop,cell⟩ := mesh_monotone g locality
  exact ⟨N,t,ht,stop N le_rfl,cell⟩


variable [Nontrivial (ZMod d)]

theorem seam_cube (g : ι → (ι → Time) → ZMod d) (i : ι)
    (wall : ∀ j, j ≠ i → ∀ x : ι → Time, (x j = 0 → g j x = 1) ∧ (x j = 1 → g j x = 0))
    (jump : ∀ x y : ι → Time, x i = 0 → y i = 1 → (∀ j, j ≠ i → x j = y j) →
      g i y = g i x + 1)
    (period : ∀ x y : ι → Time, x i = 0 → y i = 1 → (∀ j, j ≠ i → x j = y j) →
      ∀ j, j ≠ i → g j y = g j x)
    (locality : ∀ x : ι → Time, ∃ j : ι, ∀ᶠ y in 𝓝 x, g j y = g j x) : False := by
  classical
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨N,t,t0,tN,cells⟩ := mesh g locality
  let f (j : ι) (p : Pt ι) := g j (t ∘ p)
  have same (p : Pt ι) (j : ι) (ne : j ≠ i) :
      (t ∘ update p i 0) j = (t ∘ update p i N) j := by simp [ne]
  refine grid_impossible (f := f) (N := N) i ?_ ?_ ?_ cells
  · intro j ne p
    obtain ⟨a,b⟩ := wall j ne (t ∘ p)
    exact ⟨fun h => a (by simp [h,t0]),fun h => b (by simp [h,tN])⟩
  · intro p
    exact jump _ _ (by simp [t0]) (by simp [tN]) (same p)
  · intro j ne p
    exact period _ _ (by simp [t0]) (by simp [tN]) (same p) j ne

end Tame.Oriented

