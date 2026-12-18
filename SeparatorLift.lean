module

public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Piecewise
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A lifting proof of the separation theorem for disjoint closed sets

A continuous circle-valued map has two explicit real lifts on the complements
of the closed sets. Their difference is 1 on the initial path component
and 0 on the terminal one. A global real lift would force the same endpoint
increment along either of two paths, one in each complement.
-/
namespace Tame
open Set Topology
noncomputable section
local notation "𝕋" => AddCircle (1:ℝ)
variable {X : Type*} [TopologicalSpace X] {a b : X}

private theorem endpoint_diff {S : Set X} (path : JoinedIn S a b)
    {g v : X → ℝ} (cg : Continuous g) (cv : ContinuousOn v S)
    (h : ∀ x, (g x : 𝕋) = (v x : 𝕋)) :
    g a - v a = g b - v b := by
  obtain ⟨p,hp⟩ := path
  have c : Continuous (fun t => g (p t) - v (p t)) :=
    (cg.comp p.continuous).sub (cv.comp_continuous p.continuous hp)
  have eq := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp c
    (fun s t => by rw [AddCircle.coe_sub,AddCircle.coe_sub,h,h,sub_self,sub_self])
    0 1
  simpa only [p.source,p.target] using eq

variable [LocallyPathConnectedSpace X]

theorem frontier_reached {U : Set X} (o : IsOpen U) (a : X) :
    frontier (pathComponentIn U a) ⊆ Uᶜ := by
  intro x hx hxU
  have nx : x ∉ pathComponentIn U a := by
    simpa only [(o.pathComponentIn a).interior_eq] using hx.2
  obtain ⟨y,hy,hya⟩ := mem_closure_iff.mp hx.1 _ (o.pathComponentIn x)
    (mem_pathComponentIn_self hxU)
  exact nx ((show JoinedIn U a y from hya).trans (show JoinedIn U x y from hy).symm)

variable [NormalSpace X]

/-- The lifting hypothesis holds in particular on locally path connected,
simply connected spaces. -/
theorem joinedIn_compl_union_of_lifts
    (lift : ∀ f : C(X, 𝕋), ∃ g : C(X, ℝ), ∀ x, (g x : 𝕋) = f x)
    {A B : Set X} (ca : IsClosed A) (cb : IsClosed B) (dis : Disjoint A B)
    (pa : JoinedIn Aᶜ a b) (pb : JoinedIn Bᶜ a b) : JoinedIn (A ∪ B)ᶜ a b := by
  classical
  by_contra sep
  let R := pathComponentIn (A ∪ B)ᶜ a
  have r : a ∈ R := mem_pathComponentIn_self (by
    rw [compl_union]
    exact ⟨pa.source_mem,pb.source_mem⟩)
  have s : b ∉ R := sep
  have bd : frontier R ⊆ A ∪ B := by
    simpa only [compl_compl] using frontier_reached (ca.union cb).isOpen_compl a
  obtain ⟨u,hA,hB,_⟩ := exists_continuous_zero_one_of_isClosed ca cb dis
  let f (x : X) : 𝕋 := if x ∈ R then (u x : 𝕋) else 0
  have cf : Continuous f := by
    refine Continuous.if ?_ ((AddCircle.continuous_mk' (1:ℝ)).comp u.continuous) continuous_const
    intro x hx
    change (u x : 𝕋) = 0
    rcases bd hx with l|l
    · rw [show u x = 0 from hA l,AddCircle.coe_zero]
    rw [show u x = 1 from hB l,AddCircle.coe_period]
  obtain ⟨g,hg⟩ := lift ⟨f,cf⟩
  let v (c : ℝ) (x : X) := if x ∈ R then u x - c else 0
  have cv (c : ℝ) (S : Set X) (hc : ∀ x ∈ S ∩ frontier R, u x = c) :
      ContinuousOn (v c) S := by
    refine ContinuousOn.if ?_ (u.continuous.sub continuous_const).continuousOn continuousOn_const
    exact fun x hx => sub_eq_zero.mpr (hc x hx)
  have ev (c : ℝ) (hc : (c : 𝕋) = 0) (x : X) : (g x : 𝕋) = (v c x : 𝕋) := by
    rw [hg]
    change f x = _
    by_cases hr : x ∈ R <;> simp [f,v,hr,hc]
  have ea := endpoint_diff pa g.continuous
    (cv 1 _ (fun _ hx => hB ((bd hx.2).resolve_left hx.1))) (ev 1 (AddCircle.coe_period _))
  have eb := endpoint_diff pb g.continuous
    (cv 0 _ (fun _ hx => hA ((bd hx.2).resolve_right hx.1))) (ev 0 (AddCircle.coe_zero _))
  simp only [v,if_pos r,if_neg s,sub_zero] at ea eb
  linarith

theorem joinedIn_compl_union [SimplyConnectedSpace X]
    {A B : Set X} (ca : IsClosed A) (cb : IsClosed B) (dis : Disjoint A B)
    (pa : JoinedIn Aᶜ a b) (pb : JoinedIn Bᶜ a b) : JoinedIn (A ∪ B)ᶜ a b := by
  refine joinedIn_compl_union_of_lifts ?_ ca cb dis pa pb
  intro f
  obtain ⟨x,_,hx⟩ := AddCircle.eq_coe_Ico (f a)
  obtain ⟨g,⟨_,e⟩,_⟩ :=
    (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts f a x hx
  exact ⟨g,congrFun e⟩

/-- In a simply connected space, a closed separator minimal for two
distinguished points is connected. -/
theorem isConnected_minimal_separator [SimplyConnectedSpace X]
    {K : Set X} (cl : IsClosed K) (sep : ¬JoinedIn Kᶜ a b)
    (min : ∀ D ⊂ K, IsClosed D → JoinedIn Dᶜ a b) : IsConnected K := by
  constructor
  · by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,compl_empty] at sep
    exact sep (joinedIn_univ.mpr (PathConnectedSpace.joined a b))
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed cl).mpr ?_
  intro U V cu cv cov dis
  by_contra bad
  have hu : K ∩ U ⊂ K :=
    ⟨inter_subset_left,fun h => bad (Or.inl (h.trans inter_subset_right))⟩
  have hv : K ∩ V ⊂ K :=
    ⟨inter_subset_left,fun h => bad (Or.inr (h.trans inter_subset_right))⟩
  have p := joinedIn_compl_union (cl.inter cu) (cl.inter cv)
    (dis.mono inter_subset_right inter_subset_right)
    (min _ hu (cl.inter cu)) (min _ hv (cl.inter cv))
  rw [← inter_union_distrib_left,inter_eq_self_of_subset_left cov] at p
  exact sep p

end
end Tame
