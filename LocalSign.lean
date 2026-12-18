module

public import Orientation

/-!
# From ordered local sheets to the sign on a double curve

The coordinate increasing along one ordered intersection decreases
when the sheets are swapped. We give this test also in terms of two
normals and a scalar triple product. No lift to real parameters or
comparison at a full period is assumed.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

/-- Positive displacements at the two preimages have opposite signs
in a common local coordinate. Only its values on short outgoing arcs
matter, so the coordinate may be extended arbitrarily elsewhere. -/
def LocalSign {X : Type*} (g : T → X) : Prop :=
  ∀ s t, s ≠ t → g s = g t → ∃ ξ : X → ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ r ∈ Ioo (0:ℝ) δ, 0 < ξ (g (s + modOne r)) ∧ ξ (g (t + modOne r)) < 0

def triple (a b c : R3) :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) +
  a.2.1 * (b.2.2 * c.1 - b.1 * c.2.2) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

theorem triple_swap (a b c : R3) : triple a b c = -triple b a c := by
  unfold triple
  ring

/-- If the ordered normals followed by a short forward chord give
the positive orientation, the two forward arcs have opposite signs. -/
theorem LocalSign.of_normals {X : Type*} {g : T → X} (q : X → R3) (normal : T → R3)
    (order : ∀ s t, s ≠ t → g s = g t → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ,
      0 < triple (normal s) (normal t) (q (g (s + modOne r)) - q (g s))) : LocalSign g := by
  intro s t ne eq
  obtain ⟨a,ha,h⟩ := order s t ne eq
  obtain ⟨b,hb,k⟩ := order t s ne.symm eq.symm
  refine ⟨fun x => triple (normal s) (normal t) (q x - q (g s)),min a b,lt_min ha hb,?_⟩
  rintro r ⟨lo,up⟩
  obtain ⟨l,u⟩ := lt_min_iff.mp up
  refine ⟨h r ⟨lo,l⟩,?_⟩
  dsimp only
  rw [triple_swap,eq]
  exact neg_neg_of_pos (k r ⟨lo,u⟩)

/-- A continuous reparametrization agreeing at the basepoint has
arbitrarily short signed representatives for small displacements. -/
theorem signed_arc {φ : T → T} (c : Continuous φ) {s t : T} (h : φ s = t)
    {b : ℝ} (hb : 0 < b) : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ,
      ∃ w ∈ Ioo (-b) b, φ (s + modOne r) = t + modOne w := by
  let g (r : ℝ) := φ (s + modOne r) - t
  have cg : Continuous g := (c.comp (continuous_const.add modOne_cont)).sub continuous_const
  have op : IsOpenMap modOne := QuotientAddGroup.isOpenMap_coe
  have m : (0:ℝ) ∈ g ⁻¹' (modOne '' Ioo (-b) b) :=
    ⟨0,⟨neg_neg_of_pos hb,hb⟩,by simp [g,h]⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp ((op _ isOpen_Ioo).preimage cg) 0 m
  refine ⟨δ,hδ,?_⟩
  rintro r ⟨lo,up⟩
  obtain ⟨w,hw,e⟩ := sub (show r ∈ Metric.ball (0:ℝ) δ by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos lo])
  exact ⟨w,hw,sub_eq_iff_eq_add'.mp e.symm⟩

section
variable {X : Type} [TopologicalSpace X] {p : ConnectedCover X}

/-- Local sign suffices for the negative-order test. The point on
the second arc is found using the actual deck involution. -/
theorem negative_of_sign {J : T → p.E} (ej : IsEmbedding J)
    {τ : p.E ≃ₜ p.E} (free : ∀ x, τ x ≠ x)
    (eq : ∀ x y, p.q x = p.q y ↔ x = y ∨ τ x = y)
    (stay : ∀ s t, τ (J s) = J t → MapsTo τ (range J) (range J))
    (sign : LocalSign (p.q ∘ J)) : NegativeOrder (p.q ∘ J) := by
  intro s t ne e δ hδ
  obtain ⟨ξ,a,ha,k⟩ := sign s t ne e
  have hit : τ (J s) = J t := ((eq _ _).mp e).resolve_left (ej.injective.ne ne)
  choose φ hφ using (show ∀ u, ∃ v, J v = τ (J u) from
    fun u => stay s t hit (mem_range_self u))
  have c : Continuous φ := ej.isInducing.continuous_iff.mpr
    (show Continuous (J ∘ φ) by
      rw [show J ∘ φ = τ ∘ J from funext hφ]
      exact τ.continuous.comp ej.continuous)
  have inj : Injective φ := fun x y h => ej.injective (τ.injective
    ((hφ x).symm.trans ((congrArg J h).trans (hφ y))))
  have v : φ s = t := ej.injective ((hφ s).trans hit)
  obtain ⟨b,hb,w⟩ := signed_arc c v (lt_min ha (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨r,lo,hi⟩ := exists_between (lt_min (lt_min ha hδ) (lt_min hb zero_lt_one))
  obtain ⟨⟨ra,rd⟩,rb,ro⟩ := (by
    simpa only [lt_min_iff] using hi : (r < a ∧ r < δ) ∧ r < b ∧ r < 1)
  obtain ⟨u,⟨lu,uu⟩,hu⟩ := w r ⟨lo,rb⟩
  have act : τ (J (s + modOne r)) = J (t + modOne u) :=
    (hφ _).symm.trans (congrArg J hu)
  have same : (p.q ∘ J) (s + modOne r) = (p.q ∘ J) (t + modOne u) :=
    (eq _ _).mpr (.inr act)
  have un : u < 0 := by
    rcases lt_trichotomy u 0 with h|h|h
    · exact h
    · subst u
      rw [modOne_zero,add_zero,← v] at hu
      have hr : modOne r = 0 := add_left_cancel ((inj hu).trans (add_zero s).symm)
      exact (lo.ne ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ)) ⟨lo.le,ro⟩).mp hr).symm).elim
    have pos := (k r ⟨lo,ra⟩).1
    rw [same] at pos
    exact (pos.not_ge (k u ⟨h,(lt_min_iff.mp uu).1⟩).2.le).elim
  refine ⟨r,⟨lo,rd⟩,-u,⟨neg_pos.mpr un,?_⟩,?_⟩
  · linarith [min_le_right a (1/2:ℝ)]
  rw [neg_neg]
  exact ⟨fun z => free _ (act.trans (congrArg J z.symm)),same⟩

variable {d : StandardDisk → p.E} {L : Type} [Finite L] {γ : L → T → StandardDisk}

theorem negative_double_circles (two : p.Two) (hd : IsEmbedding d)
    (emb : ∀ i, IsEmbedding (γ i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j)))
    (locus : ∀ z, (∃ w, z ≠ w ∧ p.q (d z) = p.q (d w)) ↔ ∃ i s, γ i s = z)
    (sign : ∀ i, LocalSign (p.q ∘ d ∘ γ i)) : ∀ i, NegativeOrder (p.q ∘ d ∘ γ i) := by
  obtain ⟨τ,_,free,eq⟩ := double_deck p.cov (other_lift two)
  let J (i : L) := d ∘ γ i
  have ej (i) : IsEmbedding (J i) := hd.comp (emb i)
  have dj (i j) (ne : i ≠ j) : Disjoint (range (J i)) (range (J j)) := by
    unfold J
    rw [range_comp,range_comp]
    exact disjoint_image_of_injective hd.injective (sep _ _ ne)
  have stable (i s) : ∃ j, τ (J i s) ∈ range (J j) := by
    obtain ⟨w,ne,e⟩ := (locus _).mpr ⟨i,s,rfl⟩
    obtain ⟨j,t,rfl⟩ := (locus w).mp ⟨_,ne.symm,e.symm⟩
    exact ⟨j,t,((eq _ _).mp e |>.resolve_left (hd.injective.ne ne)).symm⟩
  intro i
  refine negative_of_sign (ej i) free eq ?_ (sign i)
  rintro s t hit _ ⟨u,rfl⟩
  exact stays_on_circle ej dj (τ.continuous.comp (ej i).continuous) (stable i)
    (show τ (J i s) ∈ range (J i) from ⟨t,hit.symm⟩) (mem_range_self u)

end

end
end WeakSakuma
end
