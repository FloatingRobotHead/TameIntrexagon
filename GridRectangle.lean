module

public import GridSupport
public import MovingFibers

@[expose] public section

/-!
# Rectangles of independently variable frame parameters

Every open rectangle in a pair projection has a regular lift in every
open subrectangle. On either factor a straight interval would produce
a support at such a lift. So would a pair of coplanar subintervals.
-/

namespace Tame.Ray.Box
open Set Filter Topology
noncomputable section

variable {τ w : ℝ} {K : Knot} {S : Set (FrameBase τ)} {x : FrameBase τ}
    {hw : 0 < w} {hs : w < 1/2}

private theorem plane_for_pair (A B : Space) :
    ∃ H : Space →ₗ[ℝ] ℝ, H ≠ 0 ∧ H A = 0 ∧ H B = 0 := by
  let v : Bool → Space := fun i => if i then B else A
  let M := Submodule.span ℝ (range v)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := v) eq
    norm_num [Space,finrank_euclideanSpace] at dim
  obtain ⟨H,hn,h⟩ := M.exists_le_ker_of_lt_top proper
  exact ⟨H,hn,h (Submodule.subset_span ⟨false,rfl⟩),h (Submodule.subset_span ⟨true,rfl⟩)⟩

private theorem same_level {A X n : Space} (H : Space →ₗ[ℝ] ℝ)
    (h : X ∈ axisLine A n) (hn : H n = 0) : H X = H A := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  apply sub_eq_zero.mp
  rw [← map_sub,← hr,map_smul,hn,smul_zero]

theorem RegularFamily.no_straight (R : RegularFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularAt w S x) (i : Fin 4) (A n : Space) :
    ¬ ∀ᶠ t in 𝓝 (clock w x i), K.curve t ∈ axisLine A n := by
  intro he
  let l := wz K hw hs x
  obtain ⟨H,hn,hn',hl⟩ := plane_for_pair n l.2
  have level (j) : H (vertices K w x j) = H (K.curve l.1) :=
    same_level H (K.activeImage_subset (axisLine_closed _ _) (R.active x hx j)) hl
  have eq : H A = H (K.curve l.1) := by
    have e := same_level H he.self_of_nhds hn'
    rw [clock_vertices] at e
    exact e.symm.trans (level i)
  exact R.no_support hx reg H _ hn level i (he.mono fun _ h =>
    ((same_level H h hn').trans eq).ge)

theorem RegularFamily.no_common_plane (R : RegularFamily K hw hs S)
    (hx : x ∈ S) (reg : RegularAt w S x) (i j : Fin 4) (ij : i ≠ j)
    (H : Space →ₗ[ℝ] ℝ) (hn : H ≠ 0) (d : ℝ)
    (near : ∀ᶠ t in 𝓝 (clock w x i), H (K.curve t) = d) :
    H (vertices K w x j) ≠ d := by
  intro eq
  have base := near.self_of_nhds
  rw [clock_vertices] at base
  have on (k) := K.activeImage_subset (axisLine_closed _ _) (R.active x hx k)
  have e := chord_line (on i) (on j) ((R.complete x hx).distinct.ne ij)
  have all (k) : H (vertices K w x k) = d := by
    have inc := on k
    rw [← e] at inc
    exact (same_level H inc (by rw [map_sub,eq,base,sub_self])).trans base
  exact R.no_support hx reg H d hn all i (near.mono fun _ h => h.ge)

/-- A regular preimage can be found inside any nonempty open subrectangle. -/
theorem RegularFamily.lift_pair (R : RegularFamily K hw hs S)
    (p : FramePair) {U V : Set ℝ} (oU : IsOpen U) (oV : IsOpen V)
    (ne : ((U ×ˢ V) ∩ (pairClock w p '' S)).Nonempty) :
    ∃ y ∈ S, RegularAt w S y ∧ clock w y p.val.1 ∈ U ∧ clock w y p.val.2 ∈ V := by
  obtain ⟨_,hab,y,hy,rfl⟩ := ne
  have c : Continuous (fun y : S => pairClock w p y.val) :=
    (pairClock_continuous w p).comp continuous_subtype_val
  obtain ⟨z,hz,h⟩ := R.regular.exists_mem_open ((oU.prod oV).preimage c) ⟨⟨y,hy⟩,hab⟩
  exact ⟨z.val,z.property,hz,h⟩

/-- The conclusions concern all open subintervals of either factor. -/
theorem RegularFamily.rectangle (R : RegularFamily K hw hs S)
    (p : FramePair) {U V : Set ℝ} (neU : U.Nonempty) (neV : V.Nonempty)
    (oU : IsOpen U) (oV : IsOpen V) (sub : U ×ˢ V ⊆ pairClock w p '' S) :
    (∀ W ⊆ U ∪ V, IsOpen W → W.Nonempty → ∀ A n : Space, ¬ MapsTo K.curve W (axisLine A n)) ∧
    (∀ W ⊆ U, IsOpen W → W.Nonempty → ∀ Z ⊆ V, IsOpen Z → Z.Nonempty →
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 → ∀ d : ℝ, ¬ ∀ t ∈ W ∪ Z, H (K.curve t) = d) := by
  have lift {W Z : Set ℝ} (wu : W ⊆ U) (zw : Z ⊆ V)
      (ow : IsOpen W) (oz : IsOpen Z) (nw : W.Nonempty) (nz : Z.Nonempty) :
      ∃ y ∈ S, RegularAt w S y ∧ clock w y p.val.1 ∈ W ∧ clock w y p.val.2 ∈ Z := by
    obtain ⟨a,ha⟩ := nw
    obtain ⟨b,hb⟩ := nz
    exact R.lift_pair p ow oz ⟨(a,b),⟨ha,hb⟩,sub ⟨wu ha,zw hb⟩⟩
  constructor
  · rintro W sW ow ⟨a,ha⟩ A n arc
    rcases sW ha with l|r
    · obtain ⟨y,hy,reg,hw,_⟩ := lift inter_subset_right (Subset.refl V)
        (ow.inter oU) oV ⟨a,ha,l⟩ neV
      exact R.no_straight hy reg _ A n ((ow.eventually_mem hw.1).mono fun _ h => arc h)
    obtain ⟨y,hy,reg,_,hw⟩ := lift (Subset.refl U) inter_subset_right
      oU (ow.inter oV) neU ⟨a,ha,r⟩
    exact R.no_straight hy reg _ A n ((ow.eventually_mem hw.1).mono fun _ h => arc h)
  · intro W wu ow nw Z zv oz nz H hn d plane
    obtain ⟨y,hy,reg,hw,hz⟩ := lift wu zv ow oz nw nz
    apply R.no_common_plane hy reg _ _ p.property H hn d
      ((ow.eventually_mem hw).mono fun _ h => plane _ (Or.inl h))
    rw [← clock_vertices]
    exact plane _ (Or.inr hz)

end
end Tame.Ray.Box
