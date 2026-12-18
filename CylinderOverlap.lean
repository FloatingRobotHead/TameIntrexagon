module

public import CylinderCollar
public import CylinderGluing

@[expose] public section

/-! Absorb both complementary collars and extend the transition on D by
integer translations. The ambient set U can be chosen freely, so long as
the two collars exhaust it from opposite sides. -/
namespace Tame.Cylinder
open Set Function
variable {S Z : Type} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace Z] [T2Space Z]

theorem extend_overlap (s t : S × unitInterval → Z) (cs : Continuous s)
    (ct : Continuous t) (ins : Injective s) (it : Injective t)
    (C₀ D C₁ : Set Z) (k₀ : IsCompact C₀) (kd : IsCompact D) (k₁ : IsCompact C₁)
    (rs : range s = C₀ ∪ D) (rt : range t = D ∪ C₁)
    (a : C₀ ∩ D = range (fun x : S => t (x,0)))
    (b : D ∩ C₁ = range (fun x : S => s (x,1)))
    (s₀ : ∀ x, s (x,0) ∈ C₀) (t₁ : ∀ x, t (x,1) ∈ C₁)
    (U : Set Z)
    (upper : TerminalCollar C₀ U (fun x => s (x,0)) (fun x => t (x,0)) (fun x => t (x,1)))
    (lower : TerminalCollar C₁ U (fun x => t (x,1)) (fun x => s (x,1)) (fun x => s (x,0))) :
    ∃ G : S × ℝ ≃ₜ S × ℝ, (∀ p q, s p ∈ D → s p = t q → G (embed p) = embed q) ∧
      (∀ n z, G (move n z) = move n (G z)) ∧ (∃ B : ℝ, ∀ z, |(G z).2 - z.2| ≤ B) := by
  obtain ⟨F,cf,bf,fs,ft⟩ := interleave s t C₀ C₁ U upper lower
  exact glue_cylinder s t cs ct ins it C₀ D C₁ k₀ kd k₁ rs rt a b s₀ t₁ F cf bf fs ft

end Tame.Cylinder
