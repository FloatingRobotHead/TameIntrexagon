module

public import Tame.AvoidLevels

@[expose] public section

/-!
# Dense graph conditions over totally disconnected compact sets

Select a small additive correction on each part of a finite clopen
partition of the constrained base. Convex interpolation extends the
correction to the entire base with the same strict norm bound.
The target space may itself be a space of continuous paths.
-/
namespace Tame
open Set Topology Metric
noncomputable section
variable {B E : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set B}

private theorem extend_tags [CompactSpace S] {r : ℝ} (hr : 0 < r)
    (tag : S → ball (0:E) r) (fin : (range tag).Finite)
    (cl : ∀ i, IsClopen {s | tag s = i}) :
    ∃ h : C(B,E), (∀ x, h x ∈ ball 0 r) ∧ ∀ s : S, h s.val = (tag s).val := by
  classical
  suffices aux : ∀ J : Finset (ball (0:E) r), ∃ h : C(B,E), (∀ x, h x ∈ ball 0 r) ∧
      ∀ s : S, tag s ∈ J → h s.val = (tag s).val by
    obtain ⟨h,b,e⟩ := aux fin.toFinset
    exact ⟨h,b,fun s => e s (fin.mem_toFinset.mpr (mem_range_self _))⟩
  intro J
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousMap.const B 0,fun _ => mem_ball_self hr,by simp⟩
  | @insert a J _ ih =>
    obtain ⟨h,b,e⟩ := ih
    let V := {s | tag s = a}
    have dis : Disjoint (Subtype.val '' Vᶜ) (Subtype.val '' V) :=
      Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_left
    obtain ⟨w,w₀,w₁,lim⟩ := exists_continuous_zero_one_of_isClosed
      ((cl a).compl.isClosed.isCompact.image continuous_subtype_val).isClosed
      ((cl a).isClosed.isCompact.image continuous_subtype_val).isClosed dis
    let g : C(B,E) := ⟨fun x => (1-w x) • h x + w x • a.val,
      (continuous_const.sub w.continuous).smul h.continuous |>.add
      (w.continuous.smul continuous_const)⟩
    refine ⟨g,fun x => convex_ball (0:E) r (b x) a.property
      (sub_nonneg.mpr (lim x).2) (lim x).1 (sub_add_cancel _ _),?_⟩
    intro s hs
    change (1-w s.val) • h s.val + w s.val • a.val = (tag s).val
    by_cases eq : tag s = a
    · have v : w s.val = 1 := w₁ ⟨s,eq,rfl⟩
      simp [v,eq]
    have v : w s.val = 0 := w₀ ⟨s,eq,rfl⟩
    simp [v,e s ((Finset.mem_insert.mp hs).resolve_left eq)]

omit [NormedSpace ℝ E] in
theorem open_family (hc : IsCompact S) {P : Set (B × E)} (op : IsOpen P) :
    IsOpen {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} := by
  let F := {u : C(B,E) × B | u.2 ∈ S ∧ (u.2,u.1 u.2) ∉ P}
  have cl : IsClosed F := (hc.isClosed.preimage continuous_snd).inter
    (op.isClosed_compl.preimage (continuous_snd.prodMk continuous_eval))
  have eq : {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} = (Prod.fst '' F)ᶜ := by
    ext g
    constructor
    · rintro h ⟨⟨f,x⟩,⟨hx,out⟩,hf⟩
      change f = g at hf
      subst f
      exact out (h x hx)
    · intro h x hx
      by_contra out
      exact h ⟨(g,x),⟨hx,out⟩,rfl⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace F cl).isOpen_compl

theorem open_dense_family (hc : IsCompact S) (hd : IsTotallyDisconnected S)
    {P : Set (B × E)} (op : IsOpen P) (dense : ∀ x ∈ S, Dense {e : E | (x,e) ∈ P}) :
    IsOpen {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} ∧
      Dense {g : C(B,E) | ∀ x ∈ S, (x,g x) ∈ P} := by
  refine ⟨open_family hc op, Metric.dense_iff.mpr ?_⟩
  intro f r hr
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  letI : TotallyDisconnectedSpace S := totallyDisconnectedSpace_subtype_iff.mpr hd
  letI : Nonempty (ball (0:E) r) := ⟨0,mem_ball_self hr⟩
  let U (d : ball (0:E) r) := {x : S | (x.val,f x + d.val) ∈ P}
  have opened (d) : IsOpen (U d) := op.preimage
    (continuous_subtype_val.prodMk ((f.continuous.comp continuous_subtype_val).add continuous_const))
  have cover (x : S) : ∃ d, connectedComponent x ⊆ U d := by
    obtain ⟨e,b,good⟩ := Metric.dense_iff.mp (dense x x.property) (f x) r hr
    have small : e - f x ∈ ball (0:E) r := by
      simpa [Metric.mem_ball,dist_eq_norm] using b
    refine ⟨⟨e-f x,small⟩,?_⟩
    rw [connectedComponent_eq_singleton,singleton_subset_iff]
    change (x.val,f x + (e-f x)) ∈ P
    rwa [add_sub_cancel]
  obtain ⟨tag,fin,cl,hit⟩ := Continuation.clopen_refinement opened cover
  obtain ⟨h,b,e⟩ := extend_tags hr tag fin cl
  refine ⟨f+h,Metric.mem_ball.mpr ((ContinuousMap.dist_lt_iff hr).mpr ?_),?_⟩
  · intro x
    change dist (f x + h x) (f x) < r
    simpa [dist_eq_norm,Metric.mem_ball] using b x
  intro x hx
  change (x,f x + h x) ∈ P
  rw [e ⟨x,hx⟩]
  exact hit ⟨x,hx⟩

theorem dense_families [CompleteSpace E] {ι : Type*} [Countable ι]
    (S : ι → Set B) (P : ι → Set (B × E)) (hc : ∀ i, IsCompact (S i))
    (hd : ∀ i, IsTotallyDisconnected (S i)) (op : ∀ i, IsOpen (P i))
    (dense : ∀ i, ∀ x ∈ S i, Dense {e : E | (x,e) ∈ P i}) :
    Dense {g : C(B,E) | ∀ i, ∀ x ∈ S i, (x,g x) ∈ P i} := by
  have h := fun i => open_dense_family (hc i) (hd i) (op i) (dense i)
  rw [setOf_forall]
  exact dense_iInter_of_isOpen (fun i => (h i).1) (fun i => (h i).2)

end
end Tame
