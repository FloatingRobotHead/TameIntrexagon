module
public import Arrangement

/-!
# Surjectivity of sign-face coordinates

For a point other than the chosen center, extend the ray from that
center to the last point of its closed face. A strictly larger label
appears there. Descending induction on the missing signs yields a chain
of centers, with the requested point a convex combination of them.
-/
@[expose] public section
namespace WeakSakuma.Arrangement
open Set Topology Function Filter
noncomputable section
variable {J : Type} [Fintype J] (A : Arrangement J)

/-- Locus of a fixed list of weak signs. -/
theorem closed_constraints (I : Set (J × Bool)) :
    IsClosed {x | I ⊆ A.label x} := by
  have eq : {x | I ⊆ A.label x} = ⋂ i ∈ I, {x | i ∈ A.label x} := by
    ext x
    simp [Set.subset_def]
  rw [eq]
  refine isClosed_iInter (fun i => isClosed_iInter (fun _ => ?_))
  rcases i with ⟨j,_ | _⟩
  · exact isClosed_le (A.test j).eval_cont continuous_const
  exact isClosed_le continuous_const (A.test j).eval_cont

def radialLine (c x : R3) (t : ℝ) : R3 := (1-t) • c + t • x

theorem radialLine_cont (c x : R3) : Continuous (radialLine c x) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- A compact parametric face for the portion of the ray past x. -/
theorem compact_ray {x c : R3} (hx : x ∈ A.region) (ne : x ≠ c) :
    IsCompact {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (radialLine c x t)} := by
  let g := fun y : R3 => ‖y-c‖ / ‖x-c‖
  have cg : Continuous g := ((continuous_id.sub continuous_const).norm).div_const _
  have cl := (A.closed_constraints (A.label x)).preimage (radialLine_cont c x)
  refine (A.compact.image cg).of_isClosed_subset (isClosed_Ici.inter cl) ?_
  rintro t ⟨ht,h⟩
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,?_⟩
  change ‖radialLine c x t - c‖ / ‖x-c‖ = t
  rw [show radialLine c x t - c = t • (x-c) by unfold radialLine; module,
    norm_smul_of_nonneg (zero_le_one.trans ht),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))]

/-- If all signs still agree, every strict sign persists locally,
and all zero evaluations vanish identically along the line. -/
theorem signs_near {x c : R3} {t : ℝ} (hc : A.label x = A.label c)
    (ht : A.label x = A.label (radialLine c x t)) :
    ∀ᶠ s : ℝ in 𝓝[>] t, A.label x ⊆ A.label (radialLine c x s) := by
  let p (j : J) (s : ℝ) := (A.test j).eval (radialLine c x s)
  have cp (j) : Continuous (p j) := (A.test j).eval_cont.comp (radialLine_cont c x)
  have inc := A.sub_iff.mp hc.subset
  have rev := A.sub_iff.mp ht.symm.subset
  have good : ∀ᶠ s : ℝ in 𝓝[>] t, ∀ j,
      (0 ≤ (A.test j).eval x → 0 ≤ p j s) ∧ ((A.test j).eval x ≤ 0 → p j s ≤ 0) := by
    apply eventually_all.mpr
    intro j
    rcases lt_trichotomy ((A.test j).eval x) 0 with h|h|h
    · have n : p j t < 0 := lt_of_not_ge (fun a => h.not_ge (rev.1 j a))
      have near : ∀ᶠ s in 𝓝[>] t, p j s < 0 :=
        (cp j).continuousWithinAt (isOpen_Iio.mem_nhds n)
      exact near.mono (fun _ hs => ⟨fun a => (h.not_ge a).elim,fun _ => hs.le⟩)
    · have z := (inc.2 j h.le).antisymm (inc.1 j h.ge)
      apply Eventually.of_forall
      intro s
      have zero : p j s = 0 := by
        unfold p radialLine
        rw [PlaneTest.eval_mix _ _ _ (by ring),z,h]
        ring
      exact ⟨fun _ => zero.ge,fun _ => zero.le⟩
    have n : 0 < p j t := lt_of_not_ge (fun a => h.not_ge (rev.2 j a))
    have near : ∀ᶠ s in 𝓝[>] t, 0 < p j s :=
      (cp j).continuousWithinAt (isOpen_Ioi.mem_nhds n)
    exact near.mono (fun _ hs => ⟨fun _ => hs.le,fun a => (h.not_ge a).elim⟩)
  exact good.mono (fun _ hs => A.sub_iff.mpr ⟨fun j => (hs j).1,fun j => (hs j).2⟩)

/-- Radial descent in one closed face. -/
theorem larger_label {x c : R3} (hx : x ∈ A.region) (ne : x ≠ c)
    (hc : A.label x = A.label c) :
    ∃ y ∈ A.region, A.label x ⊂ A.label y ∧
      ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (1-a) • c + a • y = x := by
  have one : (1:ℝ) ∈ {t : ℝ | 1 ≤ t ∧ A.label x ⊆ A.label (radialLine c x t)} := by
    simp [radialLine]
  obtain ⟨t,⟨ht,h⟩,largest⟩ := (A.compact_ray hx ne).exists_isMaxOn
    ⟨1,one⟩ continuous_id.continuousOn
  have sub := A.sub_iff.mp h
  refine ⟨_,A.saturated _ hx _ sub.1 sub.2,ssubset_iff_subset_ne.mpr ⟨h,?_⟩,?_⟩
  · intro same
    have near : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    obtain ⟨s,ts,hs⟩ := (near.and (A.signs_near hc same)).exists
    exact ts.not_ge (largest (show s ∈ _ from ⟨ht.trans ts.le,hs⟩))
  have pos := zero_lt_one.trans_le ht
  refine ⟨t⁻¹,inv_pos.mpr pos,inv_le_one_of_one_le₀ ht,?_⟩
  rw [radialLine,smul_add,smul_smul,inv_smul_smul₀ pos.ne',← add_assoc,← add_smul]
  rw [mul_sub,mul_one,inv_mul_cancel₀ pos.ne']
  module


/-- Extend barycentric coordinates by the least label in a chain. -/
theorem join_center (i : A.V) {u : A.V → ℝ} (hu : A.Coords u)
    (sub : ∀ j, u j ≠ 0 → i.val ⊆ j.val)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ v : A.V → ℝ, A.Coords v ∧ A.point v = (1-a) • A.center i + a • A.point u ∧
      ∀ j, v j ≠ 0 → i.val ⊆ j.val := by
  classical
  let v : A.V → ℝ := fun j => (if j = i then 1-a else 0) + a*u j
  have nz (j) (hv : v j ≠ 0) : j = i ∨ u j ≠ 0 := by
    by_cases he : j = i
    · exact Or.inl he
    exact Or.inr (fun h => hv (by simp [v,he,h]))
  have vs (j) (h : v j ≠ 0) : i.val ⊆ j.val := by
    rcases nz _ h with rfl|e
    · exact Subset.rfl
    exact sub _ e
  refine ⟨v,⟨fun j => ?_,?_,?_⟩,?_,vs⟩
  · refine add_nonneg ?_ (mul_nonneg ha (hu.1 j))
    split
    · exact sub_nonneg.mpr ha'
    exact le_rfl
  · simp only [v,Finset.sum_add_distrib,Fintype.sum_ite_eq',← Finset.mul_sum,hu.2.1,
      mul_one,sub_add_cancel]
  · intro j k hj hk
    rcases nz _ hj with rfl|h
    · exact .inl (vs _ hk)
    rcases nz _ hk with rfl|e
    · exact .inr (vs _ hj)
    exact hu.2.2 j k h e
  simp only [point,v,add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
    Fintype.sum_ite_eq',Finset.smul_sum]

/-- Every point of the arrangement has coordinates supported on a
chain of labels, each of which contains the point's own sign label. -/
theorem surj (x : R3) (hx : x ∈ A.region) :
    ∃ u : A.V → ℝ, A.Coords u ∧ A.point u = x ∧ ∀ j, u j ≠ 0 → A.label x ⊆ j.val := by
  classical
  generalize eq : (A.label x)ᶜ.ncard = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    let i : A.V := ⟨A.label x,x,hx,rfl⟩
    by_cases e : x = A.center i
    · let u : A.V → ℝ := fun j => if j = i then 1 else 0
      have nz (j) (h : u j ≠ 0) : j = i :=
        by_contra (fun he => h (if_neg he))
      refine ⟨u,⟨fun j => ?_,?_,?_⟩,?_,?_⟩
      · unfold u
        split <;> norm_num
      · simp [u]
      · intro j k hj hk
        rw [nz j hj,nz k hk]
        exact Or.inl Subset.rfl
      · simpa only [point,u,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq'] using e.symm
      intro j hj
      rw [nz j hj]
    have hc : A.label x = A.label (A.center i) := (A.center_label i).symm
    obtain ⟨y,hy,hlt,a,ha,ha',mix⟩ := A.larger_label hx e hc
    have smaller : (A.label y)ᶜ ⊂ (A.label x)ᶜ := by
      apply ssubset_iff_subset_ne.mpr
      exact ⟨compl_subset_compl.mpr hlt.1,fun h => hlt.2 (compl_injective h).subset⟩
    obtain ⟨u,hu,p,s⟩ := ih _ ((ncard_lt_ncard smaller).trans_eq eq) y hy rfl
    obtain ⟨v,hv,g,t⟩ := A.join_center i hu
      (fun j h => hlt.1.trans (s j h)) ha.le ha'
    rw [p,mix] at g
    exact ⟨v,hv,g,t⟩

end
end WeakSakuma.Arrangement
end
