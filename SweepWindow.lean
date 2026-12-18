module

public import SweepOrder

@[expose] public section

/-!
# Persistence of the order restrictions

The pointwise condition uses the open alternative B < R. Equality is
impossible on an actual record. Keeping this disjunct strict makes the
projection argument work even at a limit of many contacts.
-/
namespace Tame.Ray.Box.Mixed.Sweep
open Set

def Window (σ T₀ R B : ℝ) (later redMinus bluePlus redOK : Prop) : Prop :=
  (R < T₀ - σ/2 ∧ ¬redMinus) ∨
    (T₀ + σ/2 < R ∧ redOK ∧ (B < R ∨ ¬later ∨ ¬redMinus ∧ ¬bluePlus))

variable {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F]

theorem window_open {σ : ℝ} {T₀ R B : Z → ℝ} {later redMinus bluePlus redOK : Z → Prop}
    (c : Continuous T₀) (cr : Continuous R) (cb : Continuous B)
    (lc : IsClosed {z | later z}) (rc : IsClosed {z | redMinus z})
    (bc : IsClosed {z | bluePlus z}) (ro : IsOpen {z | redOK z}) :
    IsOpen {z | Window σ (T₀ z) (R z) (B z) (later z) (redMinus z) (bluePlus z) (redOK z)} :=
  ((isOpen_lt cr (c.sub continuous_const)).inter rc.isOpen_compl).union
    ((isOpen_lt (c.add continuous_const) cr).inter (ro.inter ((isOpen_lt cb cr).union
      (lc.isOpen_compl.union (rc.isOpen_compl.inter bc.isOpen_compl)))))

theorem whole_fiber [CompactSpace Z] [T2Space F] {f : Z → F}
    (cf : Continuous f) {g : Z → Prop} (ho : IsOpen {z | g z}) :
    ∃ U : Set F, IsOpen U ∧ ∀ b, b ∈ U ↔ ∀ z, f z = b → g z := by
  refine ⟨(f '' {z | g z}ᶜ)ᶜ,(ho.isClosed_compl.isCompact.image cf).isClosed.isOpen_compl,?_⟩
  intro b
  constructor
  · intro h z eq
    by_contra hn
    exact h ⟨z,hn,eq⟩
  rintro h ⟨z,hn,e⟩
  exact hn (h z e)

theorem window_at {σ T₀ R B P : ℝ} {later redMinus bluePlus redOK : Prop}
    (hs : 0 < σ) (hp : |P - T₀| < σ/8) (gap : σ ≤ |P - R|) (gap' : σ ≤ |B - R|)
    (below : R < P → ¬redMinus) (above : P < R → redOK)
    (safe : P < R → R < B → later → ¬redMinus ∧ ¬bluePlus) :
    Window σ T₀ R B later redMinus bluePlus redOK := by
  rcases le_total R P with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at gap
    exact Or.inl ⟨by linarith only [gap,hs,(abs_lt.mp hp).2],below (by linarith)⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at gap
  have lt : P < R := by linarith
  refine Or.inr ⟨by linarith only [gap,hs,(abs_lt.mp hp).1],above lt,?_⟩
  rcases lt_trichotomy B R with hb|hb|hb
  · exact Or.inl hb
  · rw [hb,sub_self,abs_zero] at gap'
    exact (hs.not_ge gap').elim
  exact Or.inr (or_iff_not_imp_left.mpr fun hn => safe lt hb (not_not.mp hn))

end Tame.Ray.Box.Mixed.Sweep
