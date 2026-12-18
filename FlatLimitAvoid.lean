module

public import FlatLimitSides
public import Straddling

@[expose] public section

/-!
# Every section contact straddles a generic line through an endpoint

For each candidate P, exclude its supporting lines and its lines to
the two ends of every nontrivial section. The resulting countable set
is fixed before the scale array is chosen.
-/
namespace Tame.Ray.Box.FlatLimit
open Set Filter Topology Rear
noncomputable section
variable {K : Knot} {H I : Set Space} {P : Space} {t : ℝ}

def exclusions (K : Knot) : Set (Set Space) :=
  ⋃ P ∈ Mixed.endpoints K, supportLines K P ∪
    ⋃ H ∈ Support.planes K, ⋃ I ∈ {I | SectionInterval K H I},
      (fun Y => axisLine P (Y-P)) '' (I ∩ K.activeImage H)

theorem countable_exclusions (K : Knot) : (exclusions K).Countable := by
  apply (Mixed.countable_endpoints K).biUnion
  intro P _
  apply Countable.union ((small _ _).union (small _ _))
  apply (Support.countable_planes K).biUnion
  intro H hp
  apply (countable_sections K H).biUnion
  intro I hi
  exact (section_active_finite hp hi).countable.image _

theorem straddles {B U : Space}
    (away : axisLine B U ∉ exclusions K) (hp : P ∈ Mixed.endpoints K)
    (listed : H ∈ Support.planes K) (hi : SectionInterval K H I)
    (plane : P ∈ H) (off : P ∉ I) (hit : K.curve t ∈ I)
    (p : P ∈ axisLine B U) (x : K.curve t ∈ axisLine B U) :
    Straddles K H P t := by
  have ne : P ≠ K.curve t := fun e => off (e.symm ▸ hit)
  by_contra fail
  apply away
  rw [← chord_line p x ne]
  apply mem_biUnion hp
  rcases active_or_weak (listed_closed listed) (hi.on_plane hit) fail with active|weak
  · right
    exact mem_biUnion listed (mem_biUnion (show I ∈ {I | SectionInterval K H I} from hi)
      ⟨_,⟨hit,active⟩,rfl⟩)
  obtain ⟨A⟩ := OrientedPlane.listed listed
  exact Or.inl (weak_mem A plane ne weak)

theorem section_near (hi : SectionInterval K H I) (hit : K.curve t ∈ I)
    (h : Straddles K H P t) : ∀ᶠ e in 𝓝 t, K.curve e ∈ I := by
  obtain ⟨a,b,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp h.1)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with e he
  exact hi.inside hit (s := e)
    (fun _ h => sub (ordConnected_Ioo.uIcc_subset ht he h)) _ right_mem_uIcc

theorem both (hi : SectionInterval K H I) (hit : K.curve t ∈ I)
    (h : Straddles K H P t) {X : Space →ₗ[ℝ] ℝ} (eq : X (K.curve t - P) = 0)
    (non : ∃ C ∈ H, X (C-P) ≠ 0) :
    (∃ᶠ e in 𝓝 t, K.curve e ∈ I ∧ X (K.curve e - P) < 0) ∧
    (∃ᶠ e in 𝓝 t, K.curve e ∈ I ∧ 0 < X (K.curve e - P)) := by
  have near := section_near hi hit h
  constructor
  · intro bad
    obtain ⟨e,⟨mem,no⟩,_,neg⟩ := (h.2 X eq non _ (near.and bad)).1
    exact no ⟨mem,neg⟩
  intro bad
  obtain ⟨e,⟨mem,no⟩,_,pos⟩ := (h.2 X eq non _ (near.and bad)).2
  exact no ⟨mem,pos⟩

end
end Tame.Ray.Box.FlatLimit
