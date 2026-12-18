module

public import PlaneInv
public import PlaneBasisReduction

@[expose] public section

/-!
# Inversion interchanges the complementary domains

Remove the pole from the bounded component and invert. The result is
open and relatively closed in the new complement. Its complementary
piece contains a ball about zero because the original component was
bounded. The two-component hypothesis then identifies both pieces.
-/
namespace Tame.PlaneInv
open Set Topology Filter Metric
noncomputable section
local notation "P" => (ℝ × ℝ)

variable {K : Set P}

theorem zero_away (h0 : 0 ∉ K) : 0 ∉ inv '' K := by
  rintro ⟨x,hx,e⟩
  exact h0 (inv_eq_zero.mp e ▸ hx)

private def outer (K : Set P) : Set P :=
  {x | x ≠ 0 ∧ inv x ∈ pathComponentIn Kᶜ 0}

private def inner (K : Set P) : Set P := (inv '' K)ᶜ \ outer K

private theorem open_outer (cp : IsCompact K) : IsOpen (outer K) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨nz,h⟩
  exact inter_mem (isOpen_compl_singleton.mem_nhds nz)
    ((cont nz).preimage_mem_nhds ((cp.isClosed.isOpen_compl.pathComponentIn 0).mem_nhds h))

private theorem open_inner (cp : IsCompact K) (h0 : 0 ∉ K)
    (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0)) : IsOpen (inner K) := by
  have od := (cp.image_of_continuousOn (cont_on h0)).isClosed.isOpen_compl
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hx'⟩
  change (inv '' K)ᶜ ∩ (outer K)ᶜ ∈ 𝓝 x
  refine inter_mem (od.mem_nhds hx) ?_
  by_cases nz : x = 0
  · subst x
    obtain ⟨B,b⟩ := bd.subset_ball 0
    have bp : 0 < B := by simpa only [mem_ball, dist_self] using b (mem_pathComponentIn_self h0)
    filter_upwards [ball_mem_nhds (0:P) (inv_pos.mpr bp)] with y hy
    rintro ⟨ny,hy'⟩
    have l := b hy'
    rw [mem_ball,dist_zero_right,norm_inv] at l
    rw [mem_ball,dist_zero_right] at hy
    exact hy.not_ge ((inv_lt_comm₀ (norm_pos_iff.mpr ny) bp).mp l).le
  · have away : inv x ∈ Kᶜ := fun h => hx ⟨inv x,h,inv_inv x⟩
    have op := cp.isClosed.isOpen_compl.pathComponentIn (inv x)
    filter_upwards [(cont nz).preimage_mem_nhds (op.mem_nhds
      (mem_pathComponentIn_self away))] with y hy
    rintro ⟨_,hy'⟩
    have yx : JoinedIn Kᶜ (inv x) (inv y) := hy
    have oy : JoinedIn Kᶜ 0 (inv y) := hy'
    exact hx' ⟨nz,oy.trans yx.symm⟩

private theorem confined (cp : IsCompact K) (h0 : 0 ∉ K)
    (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0))
    {x : P} (hx : x ∈ inner K) :
    pathComponentIn (inv '' K)ᶜ x ⊆ inner K := by
  have pc := (isPathConnected_pathComponentIn hx.1).isConnected.isPreconnected
  refine pc.subset_left_of_subset_union (open_inner cp h0 bd) (open_outer cp)
    (disjoint_left.mpr (fun _ h => h.2)) ?_ ⟨x,mem_pathComponentIn_self hx.1,hx⟩
  intro y hy
  by_cases h : y ∈ outer K
  · exact Or.inr h
  · exact Or.inl ⟨pathComponentIn_subset hy,h⟩

private theorem zero_inner (h0 : 0 ∉ K) : 0 ∈ inner K :=
  ⟨zero_away h0,fun h => h.1 rfl⟩

theorem invert_reverse (cp : IsCompact K) (h0 : 0 ∉ K)
    (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0)) :
    ∀ x ∉ K, x ≠ 0 → inv x ∈ pathComponentIn (inv '' K)ᶜ 0 → x ∉ pathComponentIn Kᶜ 0 := by
  intro x _ nz hin hx
  exact (confined cp h0 bd (zero_inner h0) hin).2
    ⟨mt inv_eq_zero.mp nz,by rwa [inv_inv]⟩

private theorem bounded_inner (cp : IsCompact K) (h0 : 0 ∉ K) :
    Bornology.IsBounded (inner K) := by
  have op := cp.isClosed.isOpen_compl.pathComponentIn (0:P)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (mem_pathComponentIn_self h0))
  refine isBounded_closedBall.subset (s := inner K) (t := closedBall 0 r⁻¹) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra! gt
  have xp := (inv_pos.mpr rp).trans gt
  refine hx.2 ⟨norm_pos_iff.mp xp,sub ?_⟩
  rw [mem_ball,dist_zero_right,norm_inv]
  exact (inv_lt_comm₀ xp rp).mpr gt

private theorem one_inner (cp : IsCompact K) (h0 : 0 ∉ K)
    (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0)) (two : TwoSides (inv '' K)) :
    inner K ⊆ pathComponentIn (inv '' K)ᶜ 0 := by
  obtain ⟨a,b,_,_,_,cover⟩ := two
  have same {x y : P} (hx : x ∈ inner K) (hy : y ∈ inner K)
      (ex : JoinedIn (inv '' K)ᶜ a x) (ey : JoinedIn (inv '' K)ᶜ b y) : False := by
    have all : (univ : Set P) ⊆ inv '' K ∪ inner K := by
      intro z _
      by_cases h : z ∈ inv '' K
      · exact Or.inl h
      apply Or.inr
      rcases cover z h with l | r
      · exact confined cp h0 bd hx (ex.symm.trans l)
      · exact confined cp h0 bd hy (ey.symm.trans r)
    have bnd := ((cp.image_of_continuousOn (cont_on h0)).isBounded.union
      (bounded_inner cp h0)).subset all
    obtain ⟨r,hr⟩ := bnd.subset_closedBall 0
    exact (isCompact_closedBall (0:P) r).ne_univ (eq_univ_of_univ_subset hr)
  intro y hy
  rcases cover 0 (zero_away h0) with l | l <;> rcases cover y hy.1 with r | r
  · exact l.symm.trans r
  · exact False.elim (same (zero_inner h0) hy l r)
  · exact False.elim (same hy (zero_inner h0) r l)
  · exact l.symm.trans r

theorem invert (cp : IsCompact K) (cn : IsConnected K) (two : TwoSides K)
    (h0 : 0 ∉ K) (bd : Bornology.IsBounded (pathComponentIn Kᶜ 0)) :
    IsCompact (inv '' K) ∧ IsConnected (inv '' K) ∧ TwoSides (inv '' K) ∧
    0 ∉ inv '' K ∧ Bornology.IsBounded (pathComponentIn (inv '' K)ᶜ 0) ∧
    ∀ x ∉ K, x ∉ pathComponentIn Kᶜ 0 → inv x ∈ pathComponentIn (inv '' K)ᶜ 0 := by
  have cd := cp.image_of_continuousOn (cont_on h0)
  have td : TwoSides (inv '' K) := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp cp
    have cf := continuousOn_iff_continuous_domRestrict.mp (cont_on h0)
    have emb := cf.isClosedEmbedding (fun _ _ e => Subtype.ext (injective e))
    let H : K ≃ₜ (inv '' K) :=
      emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_restrict _ _))
    obtain ⟨a,b,ha,hb,sep,cover⟩ := two
    exact plane_two_transport cp cd ha hb sep cover H
  refine ⟨cd,cn.image _ (cont_on h0),td,zero_away h0,
    (bounded_inner cp h0).subset (confined cp h0 bd (zero_inner h0)),?_⟩
  intro x hx h
  apply one_inner cp h0 bd td
  constructor
  · rintro ⟨y,hy,eq⟩
    exact hx (injective eq ▸ hy)
  · rintro ⟨_,hy⟩
    exact h (by rwa [inv_inv] at hy)

end
end Tame.PlaneInv
