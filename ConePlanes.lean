module

public import ConeTest
public import PhysicalLabels

@[expose] public section

/-! Choose one normalized equation for each physical supporting plane.
The equation and the transverse direction then stay fixed on each component. -/
namespace Tame.Ray.Box.ConeTest
open Set Topology Split Lift Model
noncomputable section

variable {K : Knot} (D : ConeTest K)

structure Planes where
  P : D.B → Set Space
  lc : IsLocallyConstant P
  planes : ∀ x, P x ∈ Support.planes K
  eqn : ∀ x, PlaneEquation (P x)
  hc : IsLocallyConstant (fun x => (eqn x).H)
  dc : IsLocallyConstant (fun x => (eqn x).d)
  nc : IsLocallyConstant (fun x => (eqn x).n)
  on : ∀ z : D.S, ∀ i, K.curve (timesOf D.hw D.hs z.val i) ∈ P (D.base z)
  sparse : ∀ z : D.S, SparseSix K (timesOf D.hw D.hs z.val) (P (D.base z))

theorem lc_component {Y : Type*} {f : D.B → Y} (hf : IsLocallyConstant f)
    {x y : D.B} (hy : y ∈ connectedComponent x) : f y = f x :=
  hf.apply_eq_of_isPreconnected isConnected_connectedComponent.isPreconnected hy mem_connectedComponent

theorem planes_exist (h : D.Regular) (no : ¬ HasTrefoilHexagon K) : Nonempty D.Planes := by
  have fits : ∀ z ∈ D.S, HasFit K (timesOf D.hw D.hs z) :=
    fun z hz => ⟨D.p,_,_,_,_,(h.real z hz).fit⟩
  obtain ⟨P,lc,_,listed,all⟩ := physical_labels D.compact h.lab h.good fits no
  let F : D.B → Support.planes K := fun x => ⟨P x,listed x⟩
  have cF : IsLocallyConstant F :=
    IsLocallyConstant.desc F Subtype.val lc Subtype.val_injective
  let E (Q : Support.planes K) := Classical.choice (plane_equation Q)
  exact ⟨⟨P,lc,listed,fun x => E (F x),
    cF.comp (fun Q => (E Q).H),cF.comp (fun Q => (E Q).d),cF.comp (fun Q => (E Q).n),
    fun z => (all _ z.property (D.base z) rfl).1,
    fun z => (all _ z.property (D.base z) rfl).2⟩⟩

end
end Tame.Ray.Box.ConeTest
