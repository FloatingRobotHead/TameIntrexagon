module

public import EqualTaperSides

@[expose] public section

/-! Combine the strict changes on the two exterior arcs. -/
namespace Tame.Ray.Box.Common
open Set Filter Topology
noncomputable section
variable {K : Knot} {l a b r ε : ℝ} {I : Set Space} {h : Space → ℝ}

theorem taper_height (ch : Continuous h) (zero : ∀ y ∈ I, h y = 0)
    (la : l < a) (ab : a < b) (br : b < r) (rl : r < l+1)
    (eq : I = K.curve '' Icc a b)
    (L : 0 < h (K.curve l)) (R : h (K.curve r) < 0) (pos : 0 < ε)
    (hl : ∀ s ∈ Icc l a, |h (K.curve s)| < ε/4)
    (hr : ∀ s ∈ Icc b r, |h (K.curve s)| < ε/4) :
    ∃ f : Space → ℝ, Continuous f ∧ (∀ y, |f y| < ε) ∧ (∀ y ∈ I, f y = 0) ∧
      (∀ s ∈ Icc l r, K.curve s ∉ I → h (K.curve s) + f (K.curve s) ≠ 0) ∧
      (∀ {t}, (∃ s > t, ∀ u ∈ Icc t s, K.curve u ∈ I) →
        ∀ᶠ v in 𝓝 t, 0 ≤ h (K.curve v) + f (K.curve v)) ∧
      (∀ {t}, (∃ s < t, ∀ u ∈ Icc s t, K.curve u ∈ I) →
        ∀ᶠ v in 𝓝 t, h (K.curve v) + f (K.curve v) ≤ 0) ∧
      ∀ y ∈ K.curve '' Icc r (l+1), f y = 0 := by
  have on (s : ℝ) (hs : s ∈ Icc a b) : K.curve s ∈ I := by rw [eq]; exact ⟨s,hs,rfl⟩
  have za := zero _ (on a (left_mem_Icc.mpr ab.le))
  have zb := zero _ (on b (right_mem_Icc.mpr ab.le))
  obtain ⟨p,cp,bp,_,posp,zp⟩ := raise_arc (x := a) ch la (by linarith) (Or.inr ⟨rfl,za,L⟩)
    (half_pos pos) (fun t ht => by linarith [hl t ht])
  obtain ⟨n,cn,bn,_,posn,zn⟩ := raise_arc (x := b) ch.neg br (by linarith)
    (Or.inl ⟨rfl,by simp [zb],neg_pos.mpr R⟩) (half_pos pos)
    (fun t ht => by simp only [Pi.neg_apply,abs_neg]; linarith [hr t ht])
  let f := fun y => p y - n y
  have before (t : ℝ) (lt : l ≤ t) (tb : t ≤ b) : n (K.curve t) = 0 :=
    zn _ ⟨t+1,⟨by linarith,by linarith⟩,K.periodic _⟩
  have after (t : ℝ) (at' : a ≤ t) (tr : t ≤ r) : p (K.curve t) = 0 :=
    zp _ ⟨t,⟨at',by linarith⟩,rfl⟩
  have plane (t) (ht : t ∈ Icc a b) : f (K.curve t) = 0 := by
    simp only [f,before _ (la.le.trans ht.1) ht.2,after _ ht.1 (ht.2.trans br.le),sub_zero]
  have left (t) (lt : l ≤ t) (ta : t < a) : 0 < h (K.curve t) + f (K.curve t) := by
    rw [show f (K.curve t) = p (K.curve t) by
      simp only [f,before t lt (ta.trans ab).le,sub_zero]]
    exact posp _ ⟨t,⟨lt,ta.le⟩,rfl⟩ (knot_distinct K ta (by linarith))
  have right (t) (bt : b < t) (tr : t ≤ r) : h (K.curve t) + f (K.curve t) < 0 := by
    have npos := posn _ ⟨t,⟨bt.le,tr⟩,rfl⟩ (knot_distinct K bt (by linarith)).symm
    change 0 < -(h (K.curve t)) + n (K.curve t) at npos
    unfold f
    rw [after t (ab.trans bt).le tr]
    linarith
  have sides := taper_sides (f := fun y => h y + f y) la br rl eq (by
    rintro t ⟨lt,tb⟩
    rcases lt_or_ge t a with ta|at'
    · exact (left _ lt ta).le
    simp only [zero _ (on t ⟨at',tb⟩),plane t ⟨at',tb⟩,add_zero,le_refl]) (by
    rintro t ⟨at',tr⟩
    rcases lt_or_ge b t with bt|tb
    · exact (right _ bt tr).le
    simp only [zero _ (on t ⟨at',tb⟩),plane t ⟨at',tb⟩,add_zero,le_refl])
  refine ⟨f,cp.sub cn,fun y => (abs_sub _ _).trans_lt (by linarith [bp y,bn y]),?_,?_,
    sides.1,sides.2,?_⟩
  · rw [eq]
    rintro _ ⟨t,ht,rfl⟩
    exact plane t ht
  · rintro t ⟨lt,tr⟩ off
    rcases lt_or_ge t a with ta|at'
    · exact (left _ lt ta).ne'
    exact (right _ (lt_of_not_ge fun tb => off (on t ⟨at',tb⟩)) tr).ne
  rintro _ ⟨t,⟨rt,tl⟩,rfl⟩
  unfold f
  rw [zp _ ⟨t,⟨by linarith,tl⟩,rfl⟩,zn _ ⟨t,⟨rt,by linarith⟩,rfl⟩,sub_zero]

end
end Tame.Ray.Box.Common
