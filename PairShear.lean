module

public import PairSpace
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Changing the height of a loop and centering its slices

A compact loop that projects injectively to the plane admits any continuous
height function by an ambient shear. With two points at each height, a
second shear subtracts the midpoint of the pair.
-/
namespace Tame.PairArc
open Set Topology
noncomputable section

theorem shear {S : Set E} (compact : IsCompact S) (inj : Set.InjOn Prod.snd S)
    (height : E → ℝ) (ch : ContinuousOn height S) :
    Motion S ((fun z : E => (height z,z.2)) '' S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let π (z : S) : ℂ := z.val.2
  have cp : Continuous π := continuous_subtype_val.snd
  have ip : Function.Injective π :=
    fun z w h => Subtype.ext (inj z.property w.property h)
  let b : C(S,ℝ) := ⟨fun z => height z.val - z.val.1,ch.restrict.sub continuous_subtype_val.fst⟩
  obtain ⟨B,hB⟩ := b.exists_extension' (cp.isClosedEmbedding ip)
  have eq (z : E) (hz : z ∈ S) : B z.2 = height z - z.1 := congrFun hB ⟨z,hz⟩
  let F (t : Time) (z : E) : E := (z.1+t.val*B z.2,z.2)
  let G (t : Time) (z : E) : E := (z.1-t.val*B z.2,z.2)
  have cf : Continuous (fun z : Time × E => F z.1 z.2) := by unfold F; fun_prop
  have cg : Continuous (fun z : Time × E => G z.1 z.2) := by unfold G; fun_prop
  let H (t : Time) : E ≃ₜ E := {
    toFun := F t
    invFun := G t
    left_inv := fun x => by simp [G,F]
    right_inv := fun x => by simp [F,G]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,cg,?_,?_⟩
  · intro x
    change F 0 x = x
    simp [F]
  apply image_congr
  intro z hz
  change F 1 z = _
  simp [F,eq z hz]

theorem center (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g) :
    Motion (curve f g) (curve (fun t => (f t - g t)/2) (fun t => -((f t - g t)/2))) := by
  let b (x : ℝ) := (f x + g x)/2
  have cb : Continuous b := by unfold b; fun_prop
  let F (t : Time) (z : E) : E := (z.1,z.2-t.val • b z.1)
  let G (t : Time) (z : E) : E := (z.1,z.2+t.val • b z.1)
  have cF : Continuous (fun z : Time × E => F z.1 z.2) := by unfold F; fun_prop
  have cG : Continuous (fun z : Time × E => G z.1 z.2) := by unfold G; fun_prop
  let H (t : Time) : E ≃ₜ E := {
    toFun := F t
    invFun := G t
    left_inv := fun x => by simp [G,F]
    right_inv := fun x => by simp [F,G]
    continuous_toFun := cF.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cG.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cF,cG,?_,?_⟩
  · intro x
    change F 0 x = x
    simp [F]
  have hf (t : ℝ) : f t - b t = (f t - g t)/2 := by unfold b; ring
  have hg (t : ℝ) : g t - b t = -((f t - g t)/2) := by unfold b; ring
  change F 1 '' curve f g = _
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change y = f x ∨ y = g x at hy
    refine ⟨hx,?_⟩
    rcases hy with rfl|rfl
    · exact Or.inl (by simp [F,hf])
    exact Or.inr (by simp [F,hg])
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change y = (f x - g x)/2 ∨ y = -((f x - g x)/2) at hy
  rcases hy with rfl|rfl
  · exact ⟨(x,f x),⟨hx,Or.inl rfl⟩,by simp [F,hf]⟩
  exact ⟨(x,g x),⟨hx,Or.inr rfl⟩,by simp [F,hg]⟩

end
end Tame.PairArc
