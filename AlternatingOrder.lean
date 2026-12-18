module

public import FullTuples

@[expose] public section

/-!
# The two middle contacts

Measure the line from C = W, with C - A as its unit of length. A and C
have stations -1 and 0. The nearer of the two hits has station u and
the farther has station v, with 0 < u < v. The cyclic order has two
possibilities because the nearer hit can have either color.
-/
namespace Tame.Ray.Box
open Set Topology Filter
open scoped RealInnerProductSpace
noncomputable section

def Alternates (K : Knot) (A C : ℝ) : Prop :=
  ∃ B D u v : ℝ, 0 < u ∧ u < v ∧
    K.curve B = K.curve C + u • (K.curve C - K.curve A) ∧
    K.curve D = K.curve C + v • (K.curve C - K.curve A) ∧
    ((A < B ∧ B < C ∧ C < D ∧ D < A+1) ∨
     (A < D ∧ D < C ∧ C < B ∧ B < A+1))

private theorem station_of_forward {A C X : Space}
    (hx : X ∈ axisLine C (C - A)) (pos : 0 < ⟪X - C,C - A⟫) :
    ∃ u : ℝ, 0 < u ∧ X = C + u • (C - A) := by
  obtain ⟨u,eu⟩ := Submodule.mem_span_singleton.mp hx
  rw [← eu,real_inner_smul_left,real_inner_self_eq_norm_sq] at pos
  exact ⟨u,pos_of_mul_pos_left pos (sq_nonneg _),by rw [eu,add_sub_cancel]⟩

theorem ordered_alternating (K : Knot) (t : Fin 6 → ℝ)
    (ord : StrictMono t) (width : t 5 < t 0 + 1) (l : LineParam)
    (onLine : ∀ i, K.curve (t i) ∈ through K l)
    (red : 0 < ⟪K.curve (t 2) - K.curve (t 3),K.curve (t 3) - K.curve (t 0)⟫)
    (blue : 0 < ⟪K.curve (t 5) - K.curve (t 3),K.curve (t 3) - K.curve (t 0)⟫) :
    Alternates K (t 0) (t 3) := by
  have ar := ord (show (0:Fin 6) < 2 by decide)
  have rc := ord (show (2:Fin 6) < 3 by decide)
  have cd := ord (show (3:Fin 6) < 5 by decide)
  have ne := knot_distinct K (ar.trans rc) (cd.trans width)
  have eq : axisLine (K.curve (t 3)) (K.curve (t 3) - K.curve (t 0)) = through K l := by
    have h := chord_line (A := K.curve l.1) (V := l.2) (onLine 3) (onLine 0) ne.symm
    rw [← neg_sub (K.curve (t 0)),axisLine,← neg_one_smul ℝ,
      Submodule.span_singleton_smul_eq (show IsUnit (-1:ℝ) by simp)]
    exact h
  rw [← eq] at onLine
  obtain ⟨u,hu,eu⟩ := station_of_forward (onLine 2) red
  obtain ⟨v,hv,ev⟩ := station_of_forward (onLine 5) blue
  have diff : u ≠ v := by
    intro h
    exact knot_distinct K (rc.trans cd) (by linarith only [ar,width])
      (eu.trans (by rw [h,ev]))
  rcases diff.lt_or_gt with lt | gt
  · exact ⟨t 2,t 5,u,v,hu,lt,eu,ev,Or.inl ⟨ar,rc,cd,width⟩⟩
  exact ⟨t 5,t 2,v,u,hv,gt,ev,eu,Or.inr ⟨ar,rc,cd,width⟩⟩

variable {K : Knot} {τ w : ℝ} {hw : 0 < w} {hs : w < 1/2} {x : FrameBase τ}

theorem CompletedForward.alternating (h : CompletedForward K hw hs x) :
    Alternates K (clock w x 0) (clock w x 2) := by
  obtain ⟨a,b,ord,width,_,onLine,forward⟩ := h
  exact ordered_alternating K (Split.orderedTimes hw hs x a b) ord width
    (wz K hw hs x) onLine forward.1 forward.2

/-- At a regular frame the alternating quadrisecants fill a rectangle
of independent A and C times. No regularity of the parameterization is used. -/
theorem RegularAt.alternating_rectangle {S : Set (FrameBase τ)}
    (reg : RegularAt w S x) (complete : ∀ y ∈ S, CompletedForward K hw hs y) :
    ∃ U ∈ 𝓝 (clock w x 0), ∃ V ∈ 𝓝 (clock w x 2),
      ∀ A ∈ U, ∀ C ∈ V, Alternates K A C := by
  let i : FramePair := ⟨(0,2),by decide⟩
  have h := mem_interior_iff_mem_nhds.mp (reg i univ univ_mem)
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp h
  refine ⟨U,hU,V,hV,?_⟩
  intro A ha C hc
  obtain ⟨y,hy,e⟩ := sub (show (A,C) ∈ U ×ˢ V from ⟨ha,hc⟩)
  have a : clock w y 0 = A := congrArg Prod.fst e
  have c : clock w y 2 = C := congrArg Prod.snd e
  rw [← a,← c]
  exact (complete y hy.2).alternating

end
end Tame.Ray.Box
