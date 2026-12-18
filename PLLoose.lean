module
public import PLFace

/-!
# From a marked PL face to an exterior square

The parametrization of the face gives a square with the required rim
as a set. Its open square misses that rim by injectivity.
-/
@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function HalfSquare Metric
noncomputable section

theorem PLFace.loose {X : Type} [TopologicalSpace X] {q : X → R3} {U B W : Set X}
    (h : PLFace q U B) (sub : U \ B ⊆ W) : LooseDisk q B W := by
  classical
  obtain ⟨f,ef,rf,bf,d,fd,ed⟩ := h
  let box (x : ↥slab) : Box := ⟨x.val,by
    rw [mem_closedBall,dist_zero_right]
    exact x.property⟩
  let g (x : Plane) := if hx : x ∈ slab then f (box ⟨x,hx⟩) else f (edge (square 0))
  have eq (x : Plane) (hx : x ∈ slab) : g x = f (box ⟨x,hx⟩) := dif_pos hx
  have proj (x : Plane) (hx : x ∈ slab) : d x = q (g x) := by
    rw [eq x hx]
    exact ed (box ⟨x,hx⟩)
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show slab.domRestrict g = f ∘ box from funext fun x => eq _ x.property]
    exact ef.continuous.comp (continuous_subtype_val.subtype_mk _)
  · intro x hx y hy e
    rw [eq x hx,eq y hy] at e
    exact congrArg (fun z : Box => z.val) (ef.injective e)
  · exact ⟨fd.1.congr (fun x hx => congrArg Prod.fst (proj x hx)),
      fd.2.1.congr (fun x hx => congrArg (fun z : R3 => z.2.1) (proj x hx)),
      fd.2.2.congr (fun x hx => congrArg (fun z : R3 => z.2.2) (proj x hx))⟩
  · have rim_eq : g ∘ rim = (f ∘ edge) ∘ square :=
      funext fun s => eq _ (rim_norm s).le
    rw [rim_eq,square.surjective.range_comp,bf]
  intro x hx
  rw [eq x hx.le]
  apply sub
  rw [← rf,← bf]
  refine ⟨mem_range_self _,?_⟩
  rintro ⟨r,er⟩
  have e : r.val = x := congrArg (fun z : Box => z.val) (ef.injective er)
  have unit : ‖r.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using r.property
  exact hx.ne ((congrArg norm e).symm.trans unit)

end
end WeakSakuma.Terminal
end
