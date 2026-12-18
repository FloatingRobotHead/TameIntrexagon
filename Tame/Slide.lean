module

public import Tame.StraightFixed

@[expose] public section

/-!
# Maximal motion along straight intervals

The parameter q measures travel along one line at specified signed rates.
We maximize q over weakly ordered parameter tuples, fixing every stationary
vertex and keeping each moving vertex in its original component of the line
section. Compactness gives a maximizer. If no collision occurs, local
injectivity of the knot and the intermediate value theorem imply that some
moving vertex has reached a point without a straight neighborhood.
-/

namespace Tame.Slide
open Set Filter Topology
noncomputable section
variable {K : Knot} {t c : Fin 6 → ℝ} {v : Space} {L : Set Space}

theorem closed_component (hl : IsClosed L) {P : Space} (hp : P ∈ L) :
    IsClosed (connectedComponentIn L P) := by
  rw [connectedComponentIn_eq_image hp]
  exact hl.isClosedMap_subtype_val _ isClosed_connectedComponent

/-- A local straight subarc covers a relative neighborhood of its point on
the line, and the entire small motion stays in the same line component. -/
theorem straight_arc (K : Knot) {t : ℝ} (nv : v ≠ 0)
    (near : ∀ᶠ s in 𝓝 t, K.curve s ∈ L ∧
      K.curve s - K.curve t ∈ Submodule.span ℝ {v}) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 (0 : ℝ), ∃ s, dist s t < ε ∧ K.curve s = K.curve t + y • v ∧
      K.curve s ∈ connectedComponentIn L (K.curve t) := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  obtain ⟨δ,hδ,valid⟩ := Metric.eventually_nhds_iff.mp near
  let r := min (min ε δ) 1 / 4
  have hr : 0 < r := by unfold r; positivity
  have re : r < ε := by
    unfold r; linarith [min_le_left (min ε δ) (1:ℝ),min_le_left ε δ]
  have rd : r < δ := by
    unfold r; linarith [min_le_left (min ε δ) (1:ℝ),min_le_right ε δ]
  have r1 : r+r < 1 := by unfold r; linarith [min_le_right (min ε δ) (1:ℝ)]
  let I := Icc (t-r) (t+r)
  have hab : t-r ≤ t+r := by linarith
  have ht : t ∈ I := ⟨by linarith,by linarith⟩
  have close (s) (hs : s ∈ I) : dist s t ≤ r := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let f (s) := g (K.curve s - K.curve t)
  have cf : Continuous f := g.continuous_of_finiteDimensional.comp (K.continuous.sub continuous_const)
  have chart (s) (hs : s ∈ I) : K.curve s = K.curve t + f s • v := by
    obtain ⟨y,e⟩ := Submodule.mem_span_singleton.mp (valid ((close s hs).trans_lt rd)).2
    have fy : f s = y := by simp only [f,← e,map_smul,hg,smul_eq_mul,mul_one]
    rw [fy,e]
    abel
  have inj : InjOn f I := by
    intro s hs p hp eq
    have e := (chart s hs).trans (by rw [eq,← chart p hp])
    rcases lt_trichotomy s p with h|h|h
    · exact (Ray.knot_distinct K h (by linarith [hs.1,hp.2]) e).elim
    · exact h
    · exact (Ray.knot_distinct K h (by linarith [hp.1,hs.2]) e.symm).elim
  have covered : f '' I ∈ 𝓝 (0:ℝ) := by
    rw [← show f t = 0 by simp [f]]
    rcases cf.continuousOn.strictMonoOn_of_injOn_Icc' hab inj with inc|dec
    · exact mem_of_superset
        (Icc_mem_nhds (inc (left_mem_Icc.mpr hab) ht (by linarith))
          (inc ht (right_mem_Icc.mpr hab) (by linarith)))
        (intermediate_value_Icc hab cf.continuousOn)
    · exact mem_of_superset
        (Icc_mem_nhds (dec ht (right_mem_Icc.mpr hab) (by linarith))
          (dec (left_mem_Icc.mpr hab) ht (by linarith)))
        (intermediate_value_Icc' hab cf.continuousOn)
  have same : K.curve '' I ⊆ connectedComponentIn L (K.curve t) := by
    apply (isPreconnected_Icc.image _ K.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ht)
    rintro _ ⟨s,hs,rfl⟩
    exact (valid ((close s hs).trans_lt rd)).1
  filter_upwards [covered] with y hy
  obtain ⟨s,hs,rfl⟩ := hy
  exact ⟨s,(close s hs).trans_lt re,chart s hs,same (mem_image_of_mem _ hs)⟩

structure State (K : Knot) (t c : Fin 6 → ℝ) (v : Space) (L : Set Space)
    (x : Fin 6 → ℝ) (q : ℝ) : Prop where
  forward : 0 ≤ q
  order : Monotone x
  width : x 5 ≤ x 0 + 1
  anchor : ∀ i, c i = 0 → x i = t i
  point : ∀ i, K.curve (x i) = K.curve (t i) + (q*c i) • v
  contact : ∀ i, c i ≠ 0 → K.curve (x i) ∈ connectedComponentIn L (K.curve (t i))

theorem State.initial (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (inL : ∀ i, c i ≠ 0 → K.curve (t i) ∈ L) : State K t c v L t 0 :=
  ⟨le_rfl,ord.monotone,width.le,fun _ _ => rfl,fun _ => by simp,
    fun i h => mem_connectedComponentIn (inL i h)⟩

theorem closed_state (hl : IsClosed L) (inL : ∀ i, c i ≠ 0 → K.curve (t i) ∈ L)
    {q : (Fin 6 → ℝ) → ℝ} (cq : Continuous q) :
    IsClosed {x | State K t c v L x (q x)} := by
  have eq : {x | State K t c v L x (q x)} =
      {x | 0 ≤ q x} ∩ (⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {x | x i ≤ x j}) ∩
      {x | x 5 ≤ x 0 + 1} ∩ (⋂ i, ⋂ (_ : c i = 0), {x | x i = t i}) ∩
      (⋂ i, {x | K.curve (x i) = K.curve (t i) + (q x * c i) • v}) ∩
      (⋂ i, ⋂ (_ : c i ≠ 0), {x | K.curve (x i) ∈ connectedComponentIn L (K.curve (t i))}) := by
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_iInter]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.forward,fun _ _ e => h.order e⟩,h.width⟩,h.anchor⟩,h.point⟩,h.contact⟩
    · rintro ⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩
      exact ⟨a,fun _ _ => b _ _,d,e,f,g⟩
  rw [eq]
  have ct (i : Fin 6) : Continuous (fun x : Fin 6 → ℝ => K.curve (x i)) :=
    K.continuous.comp (continuous_apply i)
  refine (((((isClosed_le continuous_const cq).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_le (continuous_apply _) ((continuous_apply _).add continuous_const)
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · exact isClosed_iInter fun i =>
      isClosed_eq (ct i) (continuous_const.add ((cq.mul continuous_const).smul continuous_const))
  · exact isClosed_iInter fun i => isClosed_iInter fun h =>
      (closed_component hl (inL i h)).preimage (ct i)

theorem maximum (ord : StrictMono t) (width : t 5 < t 0 + 1)
    (nv : v ≠ 0) (hl : IsClosed L) (inL : ∀ i, c i ≠ 0 → K.curve (t i) ∈ L)
    {a b : Fin 6} (fixed : c a = 0) (moving : c b ≠ 0) :
    ∃ x q, State K t c v L x q ∧ ∀ y r, State K t c v L y r → r ≤ q := by
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℝ nv
  let q (x : Fin 6 → ℝ) := g (K.curve (x b) - K.curve (t b)) / c b
  have cq : Continuous q := (g.continuous_of_finiteDimensional.comp
    ((K.continuous.comp (continuous_apply b)).sub continuous_const)).div_const _
  have recover (x r) (s : State K t c v L x r) : q x = r := by
    unfold q
    rw [s.point b,add_sub_cancel_left,map_smul,smul_eq_mul,hg,mul_one,mul_div_cancel_right₀ _ moving]
  let box := Icc (fun _ : Fin 6 => t a - 1) (fun _ => t a + 1)
  have bound (x r) (s : State K t c v L x r) : x ∈ box := by
    have h0 (i : Fin 6) := s.order (Fin.zero_le i)
    have h5 (i : Fin 6) := s.order (show i ≤ 5 from Fin.le_last i)
    constructor <;> intro i <;> dsimp <;> linarith [s.anchor a fixed,s.width,h0 i,h5 i,h0 a,h5 a]
  have compact : IsCompact (box ∩ {x | State K t c v L x (q x)}) :=
    isCompact_Icc.inter_right (closed_state hl inL cq)
  have init : State K t c v L t 0 := State.initial ord width inL
  have nonempty : (box ∩ {x | State K t c v L x (q x)}).Nonempty :=
    ⟨t,bound t 0 init,show State K t c v L t (q t) by rw [recover t 0 init]; exact init⟩
  obtain ⟨x,hx,maxq⟩ := compact.exists_isMaxOn nonempty cq.continuousOn
  refine ⟨x,q x,hx.2,?_⟩
  intro y r s
  have eq := recover y r s
  have sy : State K t c v L y (q y) := by rw [eq]; exact s
  exact eq ▸ (show q y ≤ q x from maxq ⟨bound y r s,sy⟩)

variable {x : Fin 6 → ℝ} {q : ℝ}

theorem State.strict (s : State K t c v L x q) (inj : Function.Injective (K.curve ∘ x)) :
    StrictMono x ∧ x 5 < x 0 + 1 := by
  refine ⟨s.order.strictMono_of_injective (fun _ _ h => inj (congrArg K.curve h)),
    lt_of_le_of_ne s.width ?_⟩
  intro eq
  apply (show (5 : Fin 6) ≠ 0 by decide)
  apply inj
  change K.curve (x 5) = K.curve (x 0)
  rw [eq,K.periodic]

theorem State.advance (s : State K t c v L x q) (ord : StrictMono x)
    (width : x 5 < x 0 + 1) (nv : v ≠ 0)
    (near : ∀ i, c i ≠ 0 → ∀ᶠ a in 𝓝 (x i), K.curve a ∈ L ∧
      K.curve a - K.curve (x i) ∈ Submodule.span ℝ {v}) :
    ∃ y r, q < r ∧ State K t c v L y r := by
  obtain ⟨ε,he,stable⟩ := Metric.eventually_nhds_iff.mp (Realization.stable_times ord width)
  have ev : ∀ᶠ r in 𝓝 q, ∀ i, ∃ a, dist a (x i) < ε ∧ (c i = 0 → a = t i) ∧
      K.curve a = K.curve (t i) + (r*c i) • v ∧
      (c i ≠ 0 → K.curve a ∈ connectedComponentIn L (K.curve (t i))) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : c i = 0
    · exact Eventually.of_forall fun r =>
        ⟨x i,by simpa using he,s.anchor i,by simp [s.anchor i h,h],fun hn => (hn h).elim⟩
    have lim : Tendsto (fun r => (r-q)*c i) (𝓝 q) (𝓝 0) := by
      simpa using ((tendsto_id (α := ℝ) (x := 𝓝 q)).sub_const q).mul_const (c i)
    filter_upwards [lim.eventually (straight_arc K nv (near i h) he)] with r hr
    obtain ⟨a,ha,eq,hmem⟩ := hr
    refine ⟨a,ha,fun hz => (h hz).elim,?_,fun _ => ?_⟩
    · rw [eq,s.point]; module
    · rw [connectedComponentIn_eq (s.contact i h)]; exact hmem
  obtain ⟨r,hr,all⟩ := ev.exists_gt
  choose y hy using all
  have close : dist y x < ε := (dist_pi_lt_iff he).mpr fun i => (hy i).1
  obtain ⟨ord',width'⟩ := stable close
  exact ⟨y,r,hr,s.forward.trans hr.le,ord'.monotone,width'.le,
    fun i => (hy i).2.1,fun i => (hy i).2.2.1,fun i => (hy i).2.2.2⟩

end
end Tame.Slide

namespace Tame.Lift.Record
open Model Set
noncomputable section
variable {K : Knot} {p : ℝ} {v w : Point} (R : Record K p v w)

def lineSection (i j : Fin 6) := {X : Space | X ∈ range K.curve ∧ X - R.P i ∈ R.Axis i j}

theorem closed_lineSection (i j : Fin 6) : IsClosed (R.lineSection i j) :=
  (Ray.knot_compact K).isClosed.inter
    ((R.Axis i j).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))

/-- Three distinct records may not share a single component of a straight
line section of the knot. -/
def NoTriple : Prop := ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
  R.P k - R.P i ∈ R.Axis i j →
  ¬ (connectedComponentIn (R.lineSection i j) (R.P i) =
       connectedComponentIn (R.lineSection i j) (R.P j) ∧
     connectedComponentIn (R.lineSection i j) (R.P i) =
       connectedComponentIn (R.lineSection i j) (R.P k))

end
end Tame.Lift.Record
