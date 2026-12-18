module

public import CylinderStrip
public import CylinderPeriodic

@[expose] public section

/-!
# Extending a change of coordinates on overlapping cylinders

The transition on the common region D is kept unchanged. The two
complementary collars are paired by F with a one-period shift.
Repeating this map and its inverse constructs a homeomorphism of the
infinite cylinder with bounded vertical displacement.
-/
namespace Tame.Cylinder
open Set Function
noncomputable section

variable {S Z : Type}

private theorem cancel_move (k : ℤ) (z : S × ℝ) : move k (move (-k) z) = z := by
  simp [move]

private theorem left_on_strips (s t : S × unitInterval → Z)
    (A D B : Set Z) (rs : range s = A ∪ D) (rt : range t = B ∪ D)
    (F U : Z → Z) (mf : MapsTo F A B) (left : LeftInvOn U F A)
    (g h : S × unitInterval → S × ℝ) (G H : S × ℝ → S × ℝ) (k : ℤ)
    (gd : ∀ p q, s p ∈ D → s p = t q → g p = embed q)
    (ga : ∀ p q, s p ∈ A → F (s p) = t q → g p = move k (embed q))
    (hd : ∀ p q, t p ∈ D → t p = s q → h p = embed q)
    (hb : ∀ p q, t p ∈ B → U (t p) = s q → h p = move (-k) (embed q))
    (ge : ∀ p, G (embed p) = g p) (he : ∀ p, H (embed p) = h p)
    (gm : ∀ n z, G (move n z) = move n (G z))
    (hm : ∀ n z, H (move n z) = move n (H z)) : LeftInverse H G := by
  intro z
  obtain ⟨n,p,rfl⟩ := period_cover z
  rw [gm,hm,ge]
  apply congrArg (move n)
  have mem : s p ∈ A ∪ D := rs ▸ mem_range_self p
  rcases mem with ha|hd'
  · have b := mf ha
    have e : F (s p) ∈ range t := by rw [rt]; exact Or.inl b
    obtain ⟨q,eq⟩ := e
    rw [ga p q ha eq.symm,hm,he,hb q p (eq.symm ▸ b) (by rw [eq]; exact left ha),cancel_move]
  have e : s p ∈ range t := by rw [rt]; exact Or.inr hd'
  obtain ⟨q,eq⟩ := e
  rw [gd p q hd' eq.symm,he,hd q p (eq.symm ▸ hd') eq]

variable [TopologicalSpace S] [CompactSpace S]

theorem vertical_bound (G : S × ℝ → S × ℝ) (cg : Continuous G)
    (gm : ∀ n z, G (move n z) = move n (G z)) :
    ∃ B : ℝ, ∀ z, |(G z).2 - z.2| ≤ B := by
  let d (p : S × unitInterval) := |(G (embed p)).2 - (embed p).2|
  have ce : Continuous (embed : S × unitInterval → S × ℝ) :=
    continuous_fst.prodMk continuous_snd.subtype_val
  have cd : Continuous d := ((cg.comp ce).snd.sub ce.snd).abs
  obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image cd.continuousOn
  refine ⟨B,fun z => ?_⟩
  obtain ⟨n,p,rfl⟩ := period_cover z
  rw [gm]
  simp only [move,add_sub_add_right_eq_sub]
  exact hB (mem_image_of_mem d (mem_univ p))

variable [Nonempty S] [TopologicalSpace Z] [T2Space Z]

theorem glue_cylinder (s t : S × unitInterval → Z) (cs : Continuous s)
    (ct : Continuous t) (ins : Injective s) (it : Injective t)
    (C₀ D C₁ : Set Z) (k₀ : IsCompact C₀) (kd : IsCompact D) (k₁ : IsCompact C₁)
    (rs : range s = C₀ ∪ D) (rt : range t = D ∪ C₁)
    (a : C₀ ∩ D = range (fun x : S => t (x,0)))
    (b : D ∩ C₁ = range (fun x : S => s (x,1)))
    (s₀ : ∀ x, s (x,0) ∈ C₀) (t₁ : ∀ x, t (x,1) ∈ C₁)
    (F : Z → Z) (cf : ContinuousOn F C₀) (bf : BijOn F C₀ C₁)
    (fs : ∀ x, F (s (x,0)) = s (x,1)) (ft : ∀ x, F (t (x,0)) = t (x,1)) :
    ∃ G : S × ℝ ≃ₜ S × ℝ, (∀ p q, s p ∈ D → s p = t q → G (embed p) = embed q) ∧
      (∀ n z, G (move n z) = move n (G z)) ∧ (∃ B : ℝ, ∀ z, |(G z).2 - z.2| ≤ B) := by
  letI : Nonempty Z := Nonempty.map s inferInstance
  have t₀ (x : S) : t (x,0) ∈ C₀ ∩ D := by rw [a]; exact ⟨x,rfl⟩
  have s₁ (x : S) : s (x,1) ∈ D ∩ C₁ := by rw [b]; exact ⟨x,rfl⟩
  have rt' := rt.trans (union_comm _ _)
  obtain ⟨g,cg,gd,ga,gs⟩ := change_strip s t cs ct it C₀ D C₁ k₀ kd rs rt' 0 1 (-1)
    (by intro x; simp [embed,move]) a s₀ (fun x => (s₁ x).1) F cf bf fs ft
  obtain ⟨G,cG,ge,gm⟩ := periodic_extension g cg
    (fun x => by rw [gs,cancel_move])
  let U := invFunOn F C₀
  have iu : InvOn U F C₀ C₁ := bf.invOn_invFunOn
  have bu : BijOn U C₁ C₀ := iu.symm.bijOn bf.surjOn.mapsTo_invFunOn bf.mapsTo
  have cu := undo_cont k₀ cf bf iu.1
  have ut (x) : U (t (x,1)) = t (x,0) := by rw [←ft]; exact iu.1 (t₀ x).1
  have us (x) : U (s (x,1)) = s (x,0) := by rw [←fs]; exact iu.1 (s₀ x)
  obtain ⟨h,ch,hd,hb,hs⟩ := change_strip t s ct cs ins C₁ D C₀ k₁ kd rt' rs 1 0 1
    (by intro x; simp [embed,move]) ((inter_comm _ _).trans b) t₁ (fun x => (t₀ x).2)
    U cu bu ut us
  obtain ⟨H,cH,he,hm⟩ := periodic_extension h ch hs
  have left := left_on_strips s t C₀ D C₁ rs rt' F U bf.mapsTo iu.1 g h G H (-1)
    gd ga hd (by simpa only [neg_neg] using hb) ge he gm hm
  have right := left_on_strips t s C₁ D C₀ rt' rs U F bu.mapsTo iu.2 h g H G 1
    hd hb gd ga he ge hm gm
  exact ⟨⟨⟨G,H,left,right⟩,cG,cH⟩,fun p q hp e => (ge p).trans (gd p q hp e),gm,
    vertical_bound G cG gm⟩

end
end Tame.Cylinder
