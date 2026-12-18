module
public import PLCone
public import AngularArc

/-!
# Matching a polygonal arc on a square face

Pull the prescribed arc back to the old rim. On the bottom side, the
projected face determines the new parameters by finite affine formulas.
The complementary arc has its own affine parametrization. Coning the
combined rim map preserves the image of the face and its entire boundary.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare Metric
noncomputable section

private theorem rim_val_mem (x : Rim) : x.val ∈ range rim := by
  obtain ⟨s,rfl⟩ := square.surjective x
  exact ⟨s,rfl⟩

private theorem box_val_mem (x : Box) : x.val ∈ slab := by
  simpa only [slab,Set.mem_setOf_eq,mem_closedBall,dist_zero_right] using x.property

theorem BoxForm.reparametrize {f : Box → R3} (h : BoxForm f) {E : Box → Box}
    {K : Plane → Plane} (rep : ∀ x : Box, K x.val = (E x).val)
    (p : FiniteAffine slab (fun x => (K x).1)) (r : FiniteAffine slab (fun x => (K x).2)) :
    BoxForm (f ∘ E) := by
  obtain ⟨d,fd,ed⟩ := h
  have sub : MapsTo K slab slab := by
    intro x hx
    let z : Box := ⟨x,by simpa only [slab,Set.mem_setOf_eq,mem_closedBall,dist_zero_right] using hx⟩
    change K z.val ∈ slab
    rw [rep]
    exact box_val_mem _
  refine ⟨d ∘ K,form_comp fd sub p r,fun x => ?_⟩
  rw [comp_apply,rep,ed,comp_apply]

/-- Prescribe the bottom side of a PL face while preserving the support and boundary. -/
theorem PLFace.align {X : Type} [TopologicalSpace X] [T2Space X] {q : X → R3} {U B : Set X}
    (h : PLFace q U B) (inj : Set.InjOn q U) {a : Side → X} (ea : IsEmbedding a)
    (sub : range a ⊆ B) (pl : SideForm (q ∘ a)) :
    ∃ f : Box → X, IsClosedEmbedding f ∧ range f = U ∧ range (f ∘ edge) = B ∧
      BoxForm (q ∘ f) ∧ ∀ s, f (edge (bottom s)) = a s := by
  classical
  obtain ⟨f,ef,rf,bf,ff⟩ := h
  have pull (s : Side) : ∃ t : Rim, f (edge t) = a s := by
    change a s ∈ range (f ∘ edge)
    rw [bf]
    exact sub (mem_range_self _)
  choose u hu using pull
  have edge_emb : IsEmbedding edge :=
    ((continuous_subtype_val.subtype_mk _ : Continuous edge).isClosedEmbedding
      (fun _ _ e => Subtype.ext (congrArg (fun x : Box => x.val) e))).isEmbedding
  have eu : IsEmbedding u := (ef.isEmbedding.comp edge_emb).of_comp_iff.mp
    (by rw [show (f ∘ edge) ∘ u = a from funext hu]; exact ea)
  obtain ⟨e,eb,outer_form⟩ := pl_arc_extension eu
  let k (x : Plane) := if hx : x ∈ sphere (0 : Plane) 1 then (e ⟨x,hx⟩).val else 0
  have ke (x : Rim) : k x.val = (e x).val := dif_pos x.property
  let S := range (fun s : Side => (bottom s).val)
  have hit (s : Side) : f (edge (e (bottom s))) = a s := by rw [eb,hu]
  have bottom_form : FiniteAffine S (fun x => (k x).1) ∧
      FiniteAffine S (fun x => (k x).2) := by
    obtain ⟨d,fd,ed⟩ := ff
    obtain ⟨g,fg,eg⟩ := pl
    have id' : InjOn d (range rim) := by
      rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ p
      have eq : q (f (edge (square s))) = q (f (edge (square t))) :=
        (ed (edge (square s))).symm.trans (p.trans (ed (edge (square t))))
      rw [← rf] at inj
      exact congrArg (fun x : Box => x.val) (ef.injective (inj (mem_range_self _) (mem_range_self _) eq))
    have small : S ⊆ slab := by
      rintro _ ⟨s,rfl⟩
      exact box_val_mem (edge (bottom s))
    apply rim_inverse_form_on fd id' (show Formulas S g from
      ⟨fg.1.mono small,fg.2.1.mono small,fg.2.2.mono small⟩)
    · rintro _ ⟨s,rfl⟩
      rw [ke]
      exact rim_val_mem _
    rintro _ ⟨s,rfl⟩
    rw [ke]
    exact (ed (edge (e (bottom s)))).trans ((congrArg q (hit s)).trans (eg s).symm)
  have both := outer_form k ke
  have cover : range rim ⊆ S ∪ (range rim \ S) := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl h
    exact Or.inr ⟨hx,h⟩
  obtain ⟨E,ee,K,rep,p,r⟩ := pl_cone e ke ((bottom_form.1.join both.1).mono cover)
    ((bottom_form.2.join both.2).mono cover)
  refine ⟨f ∘ E,ef.comp E.isClosedEmbedding,(E.surjective.range_comp f).trans rf,?_,
    ff.reparametrize rep p r,fun s => ?_⟩
  · rw [show (f ∘ E) ∘ edge = (f ∘ edge) ∘ e from
        funext (fun t => congrArg f (ee t)),e.surjective.range_comp,bf]
  rw [comp_apply,ee,hit]

end
end WeakSakuma.Terminal
end
