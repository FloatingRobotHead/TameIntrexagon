module
public import Pyramid

/-!
# Pushing inward on a cone over a square

Keep the horizontal coordinates. Increase the height by the smaller
of the horizontal weight and half of the remaining height. Both
candidate heights increase strictly along a vertical fiber.
-/
@[expose] public section
namespace WeakSakuma
open Set Function Topology
noncomputable section

private def raised (w : Plane → ℝ) (p : Peak) :=
  min ((1 + p.val.1) / 2) (p.val.1 + w p.val.2)

private theorem raised_form {w : Plane → ℝ} (fw : FiniteAffine slab w) :
    Finite3 (fun p => (raised w p,p.val.2)) := by
  obtain ⟨ι,fin,c,a,b,form⟩ := fw
  refine ⟨Option ι,inferInstance,
    fun i => (i.elim (1/2) c,0,0),
    fun i => (i.elim (1/2) (fun _ => 1),0,0),
    fun i => (i.elim 0 a,1,0),
    fun i => (i.elim 0 b,0,1),?_⟩
  intro p
  rcases le_total ((1 + p.val.1)/2) (p.val.1 + w p.val.2) with h|h
  · refine ⟨none,?_⟩
    dsimp only [raised]
    rw [min_eq_left h]
    ext <;> simp [Option.elim]
    ring
  obtain ⟨i,e⟩ := form p.val.2 (p.property.1.trans p.property.2)
  refine ⟨some i,?_⟩
  dsimp only [raised]
  rw [min_eq_right h,e]
  ext <;> simp [Option.elim]
  ring

theorem peak_push (w : Plane → ℝ) (cw : Continuous w) (nn : ∀ y, 0 ≤ w y)
    (fw : FiniteAffine slab w) :
    ∃ g : Peak → Peak, Continuous g ∧ Injective g ∧ Finite3 (Subtype.val ∘ g) ∧
      (∀ p : Peak, (g p).val.1 = 1 ↔ p.val.1 = 1) ∧
      (∀ p : Peak, p.val.1 = 1 ∨ w p.val.2 = 0 → g p = p) ∧
      (∀ p : Peak, (g p).val.1 = ‖(g p).val.2‖ →
        g p = p ∧ (p.val.1 ≠ 1 → w p.val.2 = 0)) := by
  have lo (p : Peak) : p.val.1 ≤ raised w p := by
    apply le_min
    · linarith [p.property.2]
    exact le_add_of_nonneg_right (nn _)
  have hi (p : Peak) : raised w p ≤ (1 + p.val.1)/2 := min_le_left _ _
  let g : Peak → Peak := fun p =>
    ⟨(raised w p,p.val.2),p.property.1.trans (lo p),
      (hi p).trans (by linarith [p.property.2])⟩
  have strict (p q : Peak) (e : p.val.2 = q.val.2) (h : p.val.1 < q.val.1) :
      raised w p < raised w q := by
    apply lt_min
    · exact lt_of_le_of_lt (hi p) (by linarith)
    exact lt_of_le_of_lt (min_le_right _ _) (by rw [e]; linarith)
  have top (p : Peak) : (g p).val.1 = 1 ↔ p.val.1 = 1 := by
    change raised w p = 1 ↔ p.val.1 = 1
    constructor <;> intro e <;> linarith [lo p,hi p,p.property.2]
  refine ⟨g,?_,?_,raised_form fw,top,?_,?_⟩
  · have cr : Continuous (raised w) := by unfold raised; fun_prop
    exact (cr.prodMk continuous_subtype_val.snd).subtype_mk _
  · intro p q e
    have y : p.val.2 = q.val.2 :=
      (congrArg (fun p : Peak => p.val.2) e : (g p).val.2 = (g q).val.2)
    have z : raised w p = raised w q := congrArg (fun p : Peak => p.val.1) e
    refine Subtype.ext (Prod.ext ?_ y)
    exact le_antisymm (le_of_not_gt (fun h => (strict q p y.symm h).ne z.symm))
      (le_of_not_gt (fun h => (strict p q y h).ne z))
  · intro p h
    refine Subtype.ext (Prod.ext ?_ rfl)
    rcases h with e|e
    · exact ((top p).mpr e).trans e.symm
    apply le_antisymm _ (lo p)
    exact (min_le_right _ _).trans (by rw [e,add_zero])
  intro p h
  have z : raised w p = p.val.1 :=
    le_antisymm ((show raised w p = ‖p.val.2‖ from h).le.trans p.property.1) (lo p)
  refine ⟨Subtype.ext (Prod.ext z rfl),fun ne => ?_⟩
  have lt : p.val.1 < 1 := lt_of_le_of_ne p.property.2 ne
  by_contra nw
  have pos := lt_of_le_of_ne (nn p.val.2) (Ne.symm nw)
  exact (show p.val.1 < raised w p from lt_min (by linarith) (by linarith)).ne z.symm

end
end WeakSakuma
end
