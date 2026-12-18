module
public import PunctureBase

/-!
# Local exactness from a punctured neighborhood

On a neighborhood with its central vertex removed, a transition
cocycle defines a two-sheeted covering. A section gives local bits.
They are constant on preconnected subsets. It suffices that those
subsets detect every original pairwise overlap.
-/

@[expose] public section
namespace WeakSakuma
open Set Function Topology Terminal Filter Metric
noncomputable section

theorem LocalTrivial.exact_on {X Y ι : Type} [TopologicalSpace Y]
    (trivial : LocalTrivial Y) (e : Y → X) (U : ι → Set X) (V : ι → Set Y)
    (op : ∀ i, IsOpen (e ⁻¹' U i)) (cover : ∀ y, ∃ i, e y ∈ U i)
    (sub : ∀ i, V i ⊆ e ⁻¹' U i) (conn : ∀ i, IsPreconnected (V i))
    (meets : ∀ i j, (U i ∩ U j).Nonempty → (V i ∩ V j).Nonempty) :
    CoversExact U := by
  intro k diag cycle
  letI : TopologicalSpace Bit := ⊥
  letI : DiscreteTopology Bit := ⟨rfl⟩
  choose idx mem using cover
  let Z : FiberBundleCore ι Y Bit :=
    { baseSet := fun i => e ⁻¹' U i
      isOpen_baseSet := op
      indexAt := idx
      mem_baseSet_at := mem
      coordChange := fun i j _ v => v + k i j
      coordChange_self := fun i _ _ v => by rw [diag i,add_zero]
      continuousOn_coordChange := fun i j =>
        ((continuous_of_discreteTopology (f := fun v : Bit => v + k i j)).comp
          continuous_snd).continuousOn
      coordChange_comp := fun i j l y hy v => by rw [add_assoc,cycle i j l ⟨e y,hy⟩] }
  obtain ⟨s,cs,sec⟩ := trivial Z.proj FiberBundle.isCoveringMap
    (fun y => ⟨⟨y,(0 : Bit)⟩,rfl⟩)
  let label (i : ι) (y : Y) := (Z.localTriv i (s y)).2
  have c (i : ι) : ContinuousOn (label i) (V i) := by
    apply ContinuousOn.snd
    refine (Z.localTriv i).toOpenPartialHomeomorph.continuousOn.comp cs.continuousOn ?_
    intro y hy
    apply (Z.mem_localTriv_source i _).mpr
    change Z.proj (s y) ∈ e ⁻¹' U i
    rw [sec]
    exact sub i hy
  have choose_label (i : ι) : ∃ b : Bit, ∀ y ∈ V i, label i y = b := by
    rcases (V i).eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact ⟨0,by simp [h]⟩
    exact ⟨label i x,fun y hy => (conn i).constant (c i) hy hx⟩
  choose b hb using choose_label
  refine ⟨b,fun i j meet => ?_⟩
  obtain ⟨y,hi,hj⟩ := meets i j meet
  have h : (s y).proj ∈ Z.baseSet i ∩ Z.baseSet j := by
    change Z.proj (s y) ∈ e ⁻¹' U i ∩ e ⁻¹' U j
    rw [sec]
    exact ⟨sub i hi,sub j hj⟩
  have eq : label i y + k i j = label j y := Z.coordChange_comp _ i j (s y).proj
    ⟨⟨Z.mem_baseSet_at _,h.1⟩,h.2⟩ (s y).snd
  rw [← hb _ _ hi,← hb _ _ hj,← eq,← add_assoc,ZModModule.add_self,zero_add]

namespace Tower.Complex
variable {V : Type} [Fintype V] (K : Tower.Complex V)
    {v : V} {p : ↥K.points} {B : Set (V → ℝ)}

/-- Approach the vertex p in the direction of an arbitrary probability vector. -/
private theorem approach {y : V → ℝ} (nn : ∀ k, 0 ≤ y k) (tot : ∑ k, y k = 1)
    (near : B ∈ 𝓝 p.val) :
    ∃ z ∈ B, (∀ k, 0 ≤ z k) ∧ (∑ k, z k = 1) ∧
      (∀ k, 0 < y k → 0 < z k) ∧ (∀ k, p.val k = 0 → y k = 0 → z k = 0) := by
  let f := fun t : ℝ => (1-t) • p.val + t • y
  have c : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ B := c.continuousWithinAt (by simpa [f] using near)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,a,b⟩ := (h.and (lo.and hi)).exists
  have left (k) := mul_nonneg (sub_nonneg.mpr b.le) (K.nonneg _ p.property k)
  refine ⟨f t,ht,fun k => add_nonneg (left k) (mul_nonneg a.le (nn k)),?_,
    fun k pos => add_pos_of_nonneg_of_pos (left k) (mul_pos a pos),fun k e g => ?_⟩
  · simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,K.total _ p.property,tot,mul_one,sub_add_cancel]
  simp [f,e,g]

private theorem small_star (off : ∀ k, k ≠ v → p.val k = 0)
    (near : B ∈ 𝓝 p.val) (cv : Convex ℝ B)
    (inStar : ∀ x ∈ K.points, x ∈ B → 0 < x v) (i : V) :
    IsPreconnected {x ∈ K.points | x ∈ B ∧ 0 < x i} := by
  classical
  let S := {x ∈ K.points | x ∈ B ∧ 0 < x i}
  change IsPreconnected S
  rcases S.eq_empty_or_nonempty with eq|⟨w,hw⟩
  · rw [eq]
    exact isPreconnected_empty
  let y := fun k => if k = i then (1:ℝ) else 0
  obtain ⟨z,zb,zn,zt,zp,zs⟩ := K.approach (y := y)
    (fun k => by unfold y; split <;> norm_num) (by simp [y]) near
  have zi := zp i (by simp [y])
  have supported (x) (hx : x ∈ S) (k) (h : x k = 0) : z k = 0 := by
    have a : k ≠ v := fun e => (inStar _ hx.1 hx.2.1).ne' (e ▸ h)
    have b : k ≠ i := fun e => hx.2.2.ne' (e ▸ h)
    exact zs _ (off _ a) (if_neg b)
  have mem : z ∈ S := ⟨K.face _ hw.1 _ zn zt (supported _ hw),zb,zi⟩
  have star : StarConvex ℝ z S := by
    intro x hx a b ha hb h
    refine ⟨K.face _ hx.1 _ (fun k => add_nonneg (mul_nonneg ha (zn k))
        (mul_nonneg hb (K.nonneg _ hx.1 k))) ?_ (fun k hk => ?_),
      cv zb hx.2.1 ha hb h,?_⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,zt,K.total _ hx.1,mul_one,h]
    · simp [supported _ hx _ hk,hk]
    change 0 < a * z i + b * x i
    rcases ha.eq_or_lt with rfl|a'
    · simp [show b = 1 by simpa using h,hx.2.2]
    exact add_pos_of_pos_of_nonneg (mul_pos a' zi) (mul_nonneg hb hx.2.2.le)
  exact (star.isPathConnected mem).isConnected.isPreconnected

end Tower.Complex

namespace Presentation.Rise.Triangulation
open Radial
variable {F : Domain → R3} {f : StandardDisk → R3} {R : ℝ} {P : Presentation F R}
    {H : P.Rise f} (D : H.Triangulation)

theorem link_exact_of_trivial (local_chart : ∀ p : H.B.X, ∀ U ∈ 𝓝 p,
    ∃ W ∈ 𝓝 p, W ⊆ U ∧ LocalTrivial ↥(W \ {p})) (v : D.V) :
    CoversExact (fun i : {i : D.V // i ≠ v} => D.star v ∩ D.star i.val) := by
  classical
  obtain ⟨a,ha⟩ := D.vertices v
  let unit : D.V → ℝ := fun i => if i = v then 1 else 0
  have hunit : unit ∈ D.K.points := D.K.face _ a.property _
    (fun i => by unfold unit; split <;> norm_num) (by simp [unit])
    (fun i h => if_neg (fun e : i = v => ha.ne' (e ▸ h)))
  let p : ↥D.K.points := ⟨unit,hunit⟩
  have off (k : D.V) (ne : k ≠ v) : p.val k = 0 := if_neg ne
  have pv : D.e p ∈ D.star v := by
    change 0 < (D.e.symm (D.e p)).val v
    rw [D.e.symm_apply_apply]
    change 0 < unit v
    simp [unit]
  obtain ⟨W,near,into,loc⟩ := local_chart (D.e p) (D.star v)
    ((D.K.star_open D.e v).mem_nhds pv)
  let coord := fun x => (D.e.symm x).val
  have embed : IsInducing coord := IsInducing.subtypeVal.comp D.e.symm.isInducing
  rw [embed.nhds_eq_comap,mem_comap] at near
  obtain ⟨G,hG,sub⟩ := near
  have base (x : ↥D.K.points) : coord (D.e x) = x.val := congrArg Subtype.val (D.e.symm_apply_apply x)
  rw [base] at hG
  obtain ⟨ε,pos,ball_sub⟩ := Metric.mem_nhds_iff.mp hG
  let B := ball p.val ε
  have hb : B ∈ 𝓝 p.val := ball_mem_nhds _ pos
  have inW (x : ↥D.K.points) (hx : x.val ∈ B) : D.e x ∈ W :=
    sub (show coord (D.e x) ∈ G by rw [base]; exact ball_sub hx)
  have inStar (x : D.V → ℝ) (hx : x ∈ D.K.points) (b : x ∈ B) : 0 < x v := by
    have hi : 0 < coord (D.e ⟨x,hx⟩) v := into (inW _ b)
    rwa [base] at hi
  let Y := W \ {D.e p}
  let S := fun i : {i : D.V // i ≠ v} => {x ∈ D.K.points | x ∈ B ∧ 0 < x i.val}
  let g := fun y : ↥Y => coord y.val
  have has (i : {i : D.V // i ≠ v}) : S i ⊆ range g := by
    rintro x ⟨hx,hb',hi⟩
    let z : ↥D.K.points := ⟨x,hx⟩
    have ne : D.e z ≠ D.e p := fun h =>
      hi.ne' ((congrArg (fun y : ↥D.K.points => y.val i.val) (D.e.injective h)).trans
        (off i.val i.property))
    exact ⟨⟨D.e z,inW _ hb',ne⟩,base z⟩
  apply loc.exact_on (Subtype.val : ↥Y → H.B.X) _ (fun i => g ⁻¹' S i)
  · exact fun i => ((D.K.star_open D.e v).inter (D.K.star_open D.e i.val)).preimage
      continuous_subtype_val
  · intro y
    by_contra no
    let z := D.e.symm y.val
    have zero (k : D.V) (ne : k ≠ v) : z.val k = 0 := by
      apply le_antisymm _ (D.K.nonneg _ z.property _)
      exact le_of_not_gt (fun h => no ⟨⟨k,ne⟩,into y.property.1,h⟩)
    have eq : z = p := by
      ext k
      by_cases h : k = v
      · subst k
        rw [← Fintype.sum_eq_single v zero,D.K.total _ z.property]
        exact (if_pos rfl).symm
      rw [zero k h,off k h]
    exact y.property.2 ((D.e.apply_symm_apply y.val).symm.trans (congrArg D.e eq))
  · intro i y hy
    exact ⟨into y.property.1,hy.2.2⟩
  · intro i
    have eg : IsInducing g := embed.comp IsInducing.subtypeVal
    apply eg.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (has i)]
    exact D.K.small_star off hb (convex_ball _ _) inStar i.val
  rintro i j ⟨x,⟨xv,xi⟩,_,xj⟩
  let z := D.e.symm x
  obtain ⟨w,hw,nn,tot,keep,zero⟩ := D.K.approach (D.K.nonneg _ z.property)
    (D.K.total _ z.property) hb
  have mem : w ∈ D.K.points := D.K.face _ z.property _ nn tot
    (fun k e => zero k (off _ (fun he : k = v =>
      (show 0 < z.val v from xv).ne' (he ▸ e))) e)
  have left : w ∈ S i := ⟨mem,hw,keep _ xi⟩
  have right : w ∈ S j := ⟨mem,hw,keep _ xj⟩
  obtain ⟨y,rfl⟩ := has i left
  exact ⟨y,left,right⟩

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
