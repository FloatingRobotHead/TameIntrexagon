module

public import Tame.UniformChange

@[expose] public section

/-!
# Exact two-hit equations at small levels

For each compact family with the straight-record margins fixed, the
switched ray values at counted stations agree exactly with the two
prescribed model positions after sufficiently small changes.
-/

set_option maxHeartbeats 2000000

namespace Tame.Ray.Split.Family
open Tame.Model Tame.Lift Set
noncomputable section
variable {τ : ℝ} {X : Type*} [TopologicalSpace X] (K : Knot) (F : Family τ X)

def k (i : Bool) (x : X) : ℝ := if i then (F.κ x).val else 1 - (F.κ x).val
def m (i : Bool) : ℝ := if i then -1 else 1
def radius (i : Bool) (x : X) : ℝ := if i then F.s x else F.r x
def err (i : Bool) (x : X) : Point := if i then F.f x else F.e x
def contact (i : Bool) (x : X) : Space := travel K (F.z x,if i then F.b x else F.a x)

def target (δ : ℝ) (i : Bool) (x : X) :=
  sample δ (F.A K x) (F.U K x) (F.W K x) (F.Z K x) (F.k i x) (m i) (F.radius i x)
    (F.p x) (F.μ x) (F.err i x)

def changedHit (δ σ : ℝ) (i : Bool) (x : X) :=
  change δ σ (F.A K x) (F.U K x) (F.W K x) (F.Z K x) (F.dir K x) (F.k i x) (m i)
    (F.radius i x) (F.p x) (F.μ x) (F.err i x)

theorem ck (i : Bool) : Continuous (F.k i) := by
  cases i
  · exact continuous_const.sub F.cκ.subtype_val
  · exact F.cκ.subtype_val
theorem cRadius (i : Bool) : Continuous (F.radius i) := by cases i; exact F.cr; exact F.cs
theorem cErr (i : Bool) : Continuous (F.err i) := by cases i; exact F.ce; exact F.cf
theorem cContact (i : Bool) : Continuous (F.contact K i) := by
  cases i
  · exact (travel_continuous K).comp (F.cz.prodMk F.ca)
  · exact (travel_continuous K).comp (F.cz.prodMk F.cb)

variable {δ σ : ℝ}

theorem cTarget (hd : 0 < δ) (i : Bool) : Continuous (F.target K δ i) :=
  sample_cont hd (F.cA K) (F.cU K) (F.cW K) (F.cZ K) (F.ck i) continuous_const
    (F.cRadius i) F.cp F.cμ (F.cErr i)

theorem cChangedHit (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) (i : Bool) :
    Continuous (F.changedHit K δ σ i) :=
  change_cont hd σ (F.cA K) (F.cU K) (F.cW K) (F.cZ K) (F.cdir K ht) (F.ck i)
    continuous_const (F.cRadius i) F.cp F.cμ (F.cErr i)

def records (δ σ : ℝ) : Set X :=
  {x | F.changedHit K δ σ false x = F.contact K false x ∧
    F.changedHit K δ σ true x = F.contact K true x}

theorem closed_records (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) : IsClosed (F.records K δ σ) :=
  (isClosed_eq (F.cChangedHit K ht hd σ false) (F.cContact K false)).inter
    (isClosed_eq (F.cChangedHit K ht hd σ true) (F.cContact K true))

def ok (δ σ : ℝ) : Set X := {x | (F.h x).val < (F.a x).val ∧
  (F.z x).2.val + (F.j x).val < (F.b x).val ∧ 2*δ < F.clearance K x ∧
  ∀ i, dist (F.target K δ i x) (secant K (F.z x) (F.radius i x)) < σ}

theorem open_ok (ht : 0 < τ) (hd : 0 < δ) (σ : ℝ) : IsOpen (F.ok K δ σ) := by
  have last : IsOpen {x | ∀ i, dist (F.target K δ i x) (secant K (F.z x) (F.radius i x)) < σ} := by
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    have c₁ := F.cTarget K hd i
    have c₂ := (secant_continuous K ht).comp (F.cz.prodMk (F.cRadius i))
    have hh := isOpen_lt (c₁.dist c₂) (continuous_const (y := σ))
    exact hh
  exact (isOpen_lt F.ch.subtype_val F.ca.subtype_val).inter
    ((isOpen_lt (F.cz.snd.subtype_val.add F.cj.subtype_val) F.cb.subtype_val).inter
    ((isOpen_lt continuous_const (F.cclearance K ht)).inter last))

theorem clearance_le (x : X) (i : Bool) :
    F.clearance K x ≤ ahead (F.A K x) (F.U K x) (F.W K x) (F.dir K x) (F.k i x) := by
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem target_eq (hd : 0 < δ) (hs : 0 < σ)
    {x : X} (hits : x ∈ F.records K δ σ) (good : x ∈ F.ok K δ σ)
    (i : Bool) : F.target K δ i x = F.contact K i x := by
  have eq : F.changedHit K δ σ i x = F.target K δ i x :=
    exact_change hd hs (good.2.2.1.le.trans (F.clearance_le K x i)) (good.2.2.2 i).le
  rw [← eq]
  cases i
  · exact hits.1
  · exact hits.2

/-- The six small quantities are the two increases, the two model
parameters and the two independent perturbations of the hit triples. -/
def controls (x : X) := ((F.g K x,F.t K x), (F.p x,F.μ x), F.e x,F.f x)

theorem cControls : Continuous (F.controls K) :=
  ((F.cg K).prodMk (F.ct K)).prodMk ((F.cp.prodMk F.cμ).prodMk (F.ce.prodMk F.cf))

theorem zero_ok (ht : 0 < τ) (hd : 0 < δ) (hs : 0 < σ) {x : X} (val : F.Valid K x)
    (safe : x ∈ F.exactSet K → 2*δ < F.clearance K x)
    (hits : x ∈ F.records K δ σ) (zero : F.controls K x = 0) :
    x ∈ F.ok K δ σ := by
  simp only [controls,Prod.mk_eq_zero] at zero
  obtain ⟨⟨g,t⟩,⟨p,μ⟩,e,f⟩ := zero
  have err0 (i) : F.err i x = 0 := by cases i; exact e; exact f
  have par (i) := parallel ht (F.z x) (h := F.h x) val.1 g (F.k i x)
  have unit := direction_norm K ht (F.z x)
  have back (i) : F.changedHit K δ σ i x = secant K (F.z x) (F.radius i x) := by
    rw [changedHit,p,μ,err0]
    exact change_zero hd _ _ _ unit (par i)
  have hit (i) : secant K (F.z x) (F.radius i x) = F.contact K i x := by
    rw [← back]
    cases i
    · exact hits.1
    · exact hits.2
  have ex : x ∈ F.exactSet K := ⟨g,t,hit false,hit true⟩
  obtain ⟨a,b⟩ := (val.2 ex).split_order g t
  refine ⟨a,b,safe ex,fun i => ?_⟩
  have ha := (safe ex).trans_le (F.clearance_le K x i)
  have eq : F.target K δ i x = secant K (F.z x) (F.radius i x) := by
    rw [target,p,μ,err0]
    exact parallel_sample _ _ unit (par i) hd ((show δ ≤ 2 * δ by linarith).trans ha.le)
  rw [eq,dist_self]
  exact hs

/-- Uniform statement, with the quantifiers in the order needed for
choosing a cutoff before the positive levels. -/
theorem remove_cutoffs (ht : 0 < τ) {E : Set X} (com : IsCompact E)
    (valid : ∀ x ∈ E, F.Valid K x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ E, x ∈ F.records K δ σ → ‖F.controls K x‖ < ε →
        x ∈ F.ok K δ σ ∧ ∀ i, F.target K δ i x = F.contact K i x := by
  obtain ⟨δ,hd,guard⟩ := F.uniform_clearance K ht com valid
  refine ⟨δ,hd,fun σ hs => ?_⟩
  let B := (E ∩ F.records K δ σ) ∩ (F.ok K δ σ)ᶜ
  have cb : IsCompact B := (com.inter_right (F.closed_records K ht hd σ)).inter_right
    (F.open_ok K ht hd σ).isClosed_compl
  have avoid : 0 ∉ F.controls K '' B := by
    rintro ⟨x,⟨⟨hx,h⟩,bad⟩,hz⟩
    exact bad (F.zero_ok K ht hd hs (valid x hx) (guard x hx) h hz)
  obtain ⟨ε,he,near⟩ := Metric.isOpen_iff.mp
    (cb.image (F.cControls K)).isClosed.isOpen_compl 0 avoid
  refine ⟨ε,he,fun x hx hits small => ?_⟩
  have good : x ∈ F.ok K δ σ := by
    by_contra bad
    exact near (show F.controls K x ∈ Metric.ball 0 ε by simpa using small)
      ⟨x,⟨⟨hx,hits⟩,bad⟩,rfl⟩
  exact ⟨good,F.target_eq K hd hs hits good⟩

end
end Tame.Ray.Split.Family
