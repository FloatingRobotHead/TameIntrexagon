module
public import TriangleFaces
public import PureTop
public import InteriorLines

/-!
# Connectivity of tetrahedra across shared triangles

Away from the projected edge lines every point is in at least three
vertex stars. There, any two tetrahedra through a point share a triangle.
A partition of the tetrahedra along which no triangle crosses would
separate this preconnected set into two nonempty relatively closed sets.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology Filter Tower Radial Terminal
noncomputable section

private theorem line_pair {V : Type} [Fintype V] (v : V → R3) (u : V → ℝ)
    (total : ∑ i, u i = 1) {a b : V} (sub : {i | u i ≠ 0} ⊆ {a,b}) :
    ∑ i, u i • v i = v a + u b • (v b - v a) := by
  have diff : (∑ i, u i • v i) - v a = ∑ i, u i • (v i - v a) := by
    simp [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total]
  rw [add_comm,← sub_eq_iff_eq_add,diff]
  apply Finset.sum_eq_single b
  · intro i _ ne
    by_cases e : u i = 0
    · simp [e]
    have eq : i = a := (show i = a ∨ i = b from sub e).resolve_right ne
    simp [eq]
  simp

namespace Presentation.Rise.Triangulation
variable {F : Domain → R3} {m : ℤ} {R : ℝ} {P : Presentation F R} {f : StandardDisk → R3}
    {H : P.Rise f} (D : H.Triangulation)

private theorem three_stars {v : D.V → R3}
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (x : H.B.X) (off : ¬ ∃ i : D.V × D.V, ∃ t : ℝ,
      P.e (H.r.q x) = v i.1 + t • (v i.2 - v i.1)) :
    ∃ t : Overlap D.star 3, ∀ i ∈ t.val, x ∈ D.star i := by
  classical
  have ge : 3 ≤ {i | x ∈ D.star i}.ncard := by
    rw [D.support_eq]
    by_contra! lt
    obtain ⟨i,_⟩ := D.K.star_exists D.e x
    obtain ⟨a,b,sub⟩ := pair_cover _ i (Nat.le_of_lt_succ lt)
    apply off
    have eq := aff (D.e.symm x)
    rw [D.e.apply_symm_apply] at eq
    exact ⟨(a,b),_,eq.trans (line_pair v _ (D.K.total _ (D.e.symm x).property) sub)⟩
  obtain ⟨T,sub,h⟩ := Set.exists_subset_card_eq ge
  let t := (Set.toFinite T).toFinset
  have size : t.card = 3 := by rwa [Set.ncard_eq_toFinset_card] at h
  have stars : ∀ i ∈ t, x ∈ D.star i := fun _ hi => sub (by simpa [t] using hi)
  exact ⟨⟨t,size,x,stars⟩,stars⟩

theorem tetra_connected (cf : Continuous F) (ad : P.Adapted m)
    (charts : HasBoundaryCharts H.interiorSetᶜ) :
    ∀ w : Overlap D.star 4 → Bit,
      (∀ i j, (∃ t : Overlap D.star 3, t.val ⊆ i.val ∧ t.val ⊆ j.val) → w i = w j) →
      ∀ i j, w i = w j := by
  classical
  intro w same i j
  obtain ⟨v,aff⟩ := (D.project_cells cf ad).1
  let a := fun p : D.V × D.V => v p.1
  let b := fun p : D.V × D.V => v p.2 - v p.1
  let G := {x : H.B.X | x ∈ H.interiorSet ∧
    ¬ ∃ p : D.V × D.V, ∃ t : ℝ, P.e (H.r.q x) = a p + t • b p}
  have conn : IsPreconnected G := H.interior_lines cf charts a b
  have dense : Dense G := H.interior_lines_dense cf charts a b
  let group (f : Overlap D.star 4 → Prop) :=
    ⋃ s : {s // f s}, {x : H.B.X | ∀ k, x ∈ D.star k → k ∈ s.val.val}
  have closed (f) : IsClosed (group f) := by
    apply isClosed_iUnion_of_finite
    intro s
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply mem_of_superset (D.stars_near x)
    exact fun y hy h => hx fun k hk => h k (hy k hk)
  have hit (f) (s) (hs : f s) : (G ∩ group f).Nonempty := by
    obtain ⟨x,hx⟩ := s.property.2
    obtain ⟨y,hg,hy⟩ := dense.inter_nhds_nonempty (D.stars_near x)
    obtain ⟨u,hu⟩ := D.point_coface (D.pure cf ad charts) y
    have sub : s.val ⊆ u.val := fun k hk => hu k (hy k (hx k hk))
    have eq : s = u := Subtype.ext (Finset.eq_of_subset_of_card_le sub
      (by rw [s.property.1,u.property.1]))
    subst u
    exact ⟨y,hg,mem_iUnion.mpr ⟨⟨s,hs⟩,hu⟩⟩
  let A := fun s => w s = w i
  let B := fun s => w s ≠ w i
  have cover : G ⊆ group A ∪ group B := by
    intro x _
    obtain ⟨s,hs⟩ := D.point_coface (D.pure cf ad charts) x
    by_cases e : w s = w i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨s,e⟩,hs⟩)
    exact Or.inr (mem_iUnion.mpr ⟨⟨s,e⟩,hs⟩)
  by_contra ne
  obtain ⟨x,hg,p,q⟩ := isPreconnected_closed_iff.mp conn _ _ (closed A) (closed B) cover
    (hit A i rfl) (hit B j (Ne.symm ne))
  obtain ⟨s,hs⟩ := mem_iUnion.mp p
  obtain ⟨u,hu⟩ := mem_iUnion.mp q
  obtain ⟨t,ht⟩ := D.three_stars aff x hg.2
  have eq := same s.val u.val ⟨t,fun k hk => hs k (ht k hk),fun k hk => hu k (ht k hk)⟩
  exact u.property (eq.symm.trans s.property)

end Presentation.Rise.Triangulation
end
end WeakSakuma
end
