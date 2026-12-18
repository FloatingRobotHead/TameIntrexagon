module

public import Tame.ContinuousChange

@[expose] public section

/-!
# Uniform removal of the cutoffs

The compact set can include limits of WZ lines even when the second gap
shrinks to zero. Only the first gap and the incidence of W on the limiting
line are needed for direction control. The second gap controls cyclic order.
-/

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set
noncomputable section

structure Family (τ : ℝ) (X : Type*) [TopologicalSpace X] where
  z : X → Base τ
  a : X → Time
  b : X → Time
  h : X → Time
  j : X → Time
  l : X → LineParam
  κ : X → Time
  r : X → ℝ
  s : X → ℝ
  p : X → ℝ
  μ : X → ℝ
  e : X → Point
  f : X → Point
  cz : Continuous z
  ca : Continuous a
  cb : Continuous b
  ch : Continuous h
  cj : Continuous j
  cl : Continuous l
  cκ : Continuous κ
  cr : Continuous r
  cs : Continuous s
  cp : Continuous p
  cμ : Continuous μ
  ce : Continuous e
  cf : Continuous f

variable {τ : ℝ} {X : Type*} [TopologicalSpace X] (K : Knot) (F : Family τ X)
namespace Family

def A (x : X) := first K (F.z x)
def U (x : X) := travel K (F.z x,F.h x)
def W (x : X) := second K (F.z x)
def Z (x : X) := K.curve ((F.z x).1.val + (F.z x).2.val + (F.j x).val)
def dir (x : X) := direction K (F.z x)

def g (x : X) := increase K (F.l x) (F.z x).1 (F.h x)
def t (x : X) := increase K (F.l x) ((F.z x).1.val + (F.z x).2.val) (F.j x)

def clearance (x : X) := min
    (ahead (F.A K x) (F.U K x) (F.W K x) (F.dir K x) (1-(F.κ x).val))
    (ahead (F.A K x) (F.U K x) (F.W K x) (F.dir K x) (F.κ x))

theorem cA : Continuous (F.A K) := K.continuous.comp F.cz.fst.subtype_val
theorem cU : Continuous (F.U K) := (travel_continuous K).comp (F.cz.prodMk F.ch)
theorem cW : Continuous (F.W K) :=
  K.continuous.comp (F.cz.fst.subtype_val.add F.cz.snd.subtype_val)
theorem cZ : Continuous (F.Z K) :=
  K.continuous.comp ((F.cz.fst.subtype_val.add F.cz.snd.subtype_val).add F.cj.subtype_val)
theorem cdir (ht : 0 < τ) : Continuous (F.dir K) :=
  ((((F.cW K).sub (F.cA K)).norm.inv₀
    (fun x => norm_ne_zero_iff.mpr (secant_nonzero K ht (F.z x))))).smul ((F.cW K).sub (F.cA K))
theorem cg : Continuous (F.g K) :=
  increase_cont F.cl F.cz.fst.subtype_val F.ch.subtype_val
theorem ct : Continuous (F.t K) :=
  increase_cont F.cl (F.cz.fst.subtype_val.add F.cz.snd.subtype_val) F.cj.subtype_val

theorem cclearance (ht : 0 < τ) : Continuous (F.clearance K) :=
  (ahead_cont (F.cA K) (F.cU K) (F.cW K) (F.cdir K ht)
    (continuous_const.sub F.cκ.subtype_val)).min
      (ahead_cont (F.cA K) (F.cU K) (F.cW K) (F.cdir K ht) F.cκ.subtype_val)

def exactSet : Set X := {x | F.g K x = 0 ∧ F.t K x = 0 ∧
    secant K (F.z x) (F.r x) = travel K (F.z x,F.a x) ∧
    secant K (F.z x) (F.s x) = travel K (F.z x,F.b x)}

theorem exact_closed (ht : 0 < τ) : IsClosed (F.exactSet K) :=
  (isClosed_eq (F.cg K) continuous_const).inter
    ((isClosed_eq (F.ct K) continuous_const).inter
      ((isClosed_eq ((secant_continuous K ht).comp (F.cz.prodMk F.cr))
        ((travel_continuous K).comp (F.cz.prodMk F.ca))).inter
      (isClosed_eq ((secant_continuous K ht).comp (F.cz.prodMk F.cs))
        ((travel_continuous K).comp (F.cz.prodMk F.cb)))))

def Valid (x : X) := F.W K x ∈ through K (F.l x) ∧
    (x ∈ F.exactSet K → Straight K (F.z x) (F.a x) (F.b x) (F.r x) (F.s x))

theorem uniform_clearance (ht : 0 < τ) {E : Set X} (com : IsCompact E)
    (valid : ∀ x ∈ E, F.Valid K x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, x ∈ F.exactSet K → 2*δ < F.clearance K x := by
  by_cases ne : (E ∩ F.exactSet K).Nonempty
  · obtain ⟨x,hx,lo⟩ := (com.inter_right (F.exact_closed K ht)).exists_isMinOn ne
      (F.cclearance K ht).continuousOn
    obtain ⟨w,Q⟩ := valid x hx.1
    have pos (k : Time) := forward (Q hx.2) w (h := F.h x) hx.2.1 k
    have h : 0 < F.clearance K x :=
      lt_min (pos ⟨1-(F.κ x).val,by constructor <;> linarith [(F.κ x).property.1,(F.κ x).property.2]⟩)
        (pos (F.κ x))
    exact ⟨F.clearance K x/3,by linarith,fun y hy he =>
      lt_of_lt_of_le (by linarith) (lo (show y ∈ E ∩ F.exactSet K from ⟨hy,he⟩))⟩
  exact ⟨1,one_pos,fun x hx he => (ne ⟨x,hx,he⟩).elim⟩

end Family
end
end Tame.Ray.Split
