module

public import Laminar
public import Collisions

/-!
# Local orientation and distinct lifts of double circles

The continuous degree-one lift of a free deck action on an invariant
circle is strictly increasing. In particular, at every point short
positive excursions go to positive excursions. Consequently even a
single reversed local order rules out an invariant component. This
argument takes place before any choice of crossing product charts.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

section
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace E]
  {p : E → X} {d : E ≃ₜ E} {j : T → E}

theorem deck_circle_increasing (cov : IsCoveringMap p) (proj : ∀ x, p (d x) = p x)
    (ne : (d : E → E) ≠ id) (emb : IsEmbedding j) (inv : MapsTo d (range j) (range j)) :
    ∃ a : I → ℝ, Continuous a ∧ StrictMono a ∧
      (∀ t, j (modOne (a t)) = d (j (modOne t.val))) ∧ a 1 = a 0 + 1 := by
  obtain ⟨a,ca,ha,ea⟩ := deck_circle_lift_one cov d.continuous proj ne emb inv
  refine ⟨a,ca,ca.strictMono_of_inj_boundedOrder ?_ ?_,ha,ea⟩
  · change a 0 ≤ a 1
    linarith
  intro x y eq
  have e : turn x = turn y := emb.injective (d.injective ((ha x).symm.trans
    ((congrArg (j ∘ modOne) eq).trans (ha y))))
  rcases turn_identification e with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · linarith
  linarith

/-- The sign is expressed in the circle's additive coordinates. Only
the motion on an arbitrarily short right-hand arc is used. -/
theorem deck_circle_local_positive (cov : IsCoveringMap p) (proj : ∀ x, p (d x) = p x)
    (ne : (d : E → E) ≠ id) (emb : IsEmbedding j) (inv : MapsTo d (range j) (range j))
    (s t : T) (hit : d (j s) = j t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ u ∈ Ioo (0:ℝ) (1/2),
      d (j (s + modOne r)) = j (t + modOne u) := by
  let j' := j ∘ Homeomorph.addLeft s
  have rg : range j' = range j := (Homeomorph.addLeft s).surjective.range_comp j
  have stay : MapsTo d (range j') (range j') := by rw [rg]; exact inv
  obtain ⟨a,ca,mono,ha,_⟩ := deck_circle_increasing cov proj ne
    (emb.comp (Homeomorph.addLeft s).isEmbedding) stay
  have act (x : I) : j (s + modOne (a x)) = d (j (s + modOne x.val)) := ha x
  have base : s + modOne (a 0) = t := by
    apply emb.injective
    simpa using (act 0).trans (show d (j (s + modOne (0:I).val)) = j t by simpa using hit)
  obtain ⟨δ,hδ,small⟩ := Metric.continuous_iff.mp ca 0 (1/2) (by norm_num)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  rintro r ⟨hr,hm⟩
  obtain ⟨rd,ro⟩ := lt_min_iff.mp hm
  let x : I := ⟨r,hr.le,ro.le⟩
  have ds : dist x 0 < δ := by
    change dist r (0:ℝ) < δ
    simpa only [Real.dist_eq,sub_zero,abs_of_pos hr] using rd
  have pos : 0 < a x - a 0 := sub_pos.mpr (mono (show 0 < x from hr))
  have up := small x ds
  rw [Real.dist_eq,abs_of_pos pos] at up
  refine ⟨a x - a 0,⟨pos,up⟩,?_⟩
  rw [← base,add_assoc,← modOne_add,add_sub_cancel]
  exact (act x).symm

end

/-- At a self-identification the two preimage arcs locally run in
opposite directions. This is stated purely in terms of the projection.
It suffices to witness reversed order at arbitrarily close points. -/
def NegativeOrder {X : Type*} (g : T → X) : Prop :=
  ∀ s t, s ≠ t → g s = g t → ∀ δ : ℝ, 0 < δ →
    ∃ r ∈ Ioo (0:ℝ) δ, ∃ u ∈ Ioo (0:ℝ) (1/2),
      s + modOne r ≠ t + modOne (-u) ∧ g (s + modOne r) = g (t + modOne (-u))

theorem opposite_ne {u v : ℝ} (a : u ∈ Ioo (0:ℝ) (1/2)) (b : v ∈ Ioo (0:ℝ) (1/2)) :
    modOne u ≠ modOne (-v) := by
  intro e
  have h : u = -v := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := -(1/2))
    (x := u) (y := -v) ⟨by linarith [a.1],by linarith [a.2]⟩
    ⟨by linarith [b.2],by linarith [b.1]⟩).mp e
  linarith [a.1,b.1]


/-- A continuous map into finitely many disjoint compact curves carries
a whole circle to the same member as any one of its points. -/
theorem stays_on_circle {E : Type*} [TopologicalSpace E] [T2Space E] {L : Type} [Finite L]
    {J : L → T → E} (emb : ∀ i, IsEmbedding (J i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (J i)) (range (J j)))
    {h : T → E} (ch : Continuous h) (stable : ∀ s, ∃ i, h s ∈ range (J i))
    {i : L} {s : T} (m : h s ∈ range (J i)) : range h ⊆ range (J i) := by
  let R := ⋃ j : {k // i ≠ k}, range (J j.val)
  have cl (j) := (isCompact_range (emb j).continuous).isClosed
  have cr : IsClosed R := isClosed_iUnion_of_finite (fun j => cl j.val)
  have sub : range h ⊆ range (J i) ∪ R := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,p⟩ := stable t
    by_cases e : i = k
    · exact .inl (e.symm ▸ p)
    exact .inr (mem_iUnion.mpr ⟨⟨k,e⟩,p⟩)
  intro x hx
  rcases sub hx with u|u
  · exact u
  obtain ⟨z,_,za,zb⟩ := isPreconnected_closed_iff.mp (isPreconnected_range ch)
    _ _ (cl i) cr sub ⟨_,mem_range_self s,m⟩ ⟨x,hx,u⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp zb
  exact (disjoint_left.mp (sep _ _ j.property) za hj).elim

section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {d : StandardDisk → p.E} {L : Type} [Finite L] {γ : L → T → StandardDisk}

/-- The two lifts are distinct circles, each projecting homeomorphically
onto the same double curve, without assuming product neighborhoods. -/
theorem separate_double_circles (two : p.Two) (hd : IsEmbedding d)
    (emb : ∀ i, IsEmbedding (γ i))
    (sep : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j)))
    (locus : ∀ z, (∃ w, z ≠ w ∧ p.q (d z) = p.q (d w)) ↔ ∃ i s, γ i s = z)
    (sign : ∀ i, NegativeOrder (p.q ∘ d ∘ γ i)) :
    ∃ m : L → L, Involutive m ∧ ∀ i, m i ≠ i ∧ IsEmbedding (p.q ∘ d ∘ γ i) ∧
      range (p.q ∘ d ∘ γ i) = range (p.q ∘ d ∘ γ (m i)) := by
  obtain ⟨τ,inv,free,eq⟩ := double_deck p.cov (other_lift two)
  have proj (x) : p.q (τ x) = p.q x := ((eq x (τ x)).mpr (.inr rfl)).symm
  let J (i : L) := d ∘ γ i
  have ej (i) : IsEmbedding (J i) := hd.comp (emb i)
  have dj (i j) (ne : i ≠ j) : Disjoint (range (J i)) (range (J j)) := by
    unfold J
    rw [range_comp,range_comp]
    exact disjoint_image_of_injective hd.injective (sep _ _ ne)
  have stable (i s) : ∃ j, τ (J i s) ∈ range (J j) := by
    obtain ⟨w,ne,e⟩ := (locus _).mpr ⟨i,s,rfl⟩
    obtain ⟨j,t,rfl⟩ := (locus w).mp ⟨_,ne.symm,e.symm⟩
    exact ⟨j,t,((eq _ _).mp e |>.resolve_left (hd.injective.ne ne)).symm⟩
  choose m hm using (fun i => stable i 0)
  have maps (i s) : τ (J i s) ∈ range (J (m i)) :=
    stays_on_circle ej dj (τ.continuous.comp (ej i).continuous) (stable i)
      (hm i) (mem_range_self s)
  have invol : Involutive m := by
    intro i
    obtain ⟨t,ht⟩ := hm i
    have k := maps (m i) t
    rw [ht,inv] at k
    by_contra ne
    exact disjoint_left.mp (dj _ _ ne) k (mem_range_self _)
  have distinct (i) : m i ≠ i := by
    intro e
    have stay : MapsTo τ (range (J i)) (range (J i)) := by
      rintro _ ⟨s,rfl⟩
      simpa only [e] using maps i s
    obtain ⟨t,ht⟩ := stay (mem_range_self 0)
    have et : τ (J i 0) = J i t := ht.symm
    have nt : (0:T) ≠ t := by rintro rfl; exact free _ et
    have ne : (τ : p.E → p.E) ≠ id := fun h => free (J i 0) (congrFun h _)
    obtain ⟨δ,hδ,pos⟩ := deck_circle_local_positive p.cov proj ne (ej i) stay 0 t et
    obtain ⟨r,hr,u,hu,n,k⟩ := sign i 0 t nt ((eq _ _).mpr (.inr et)) δ hδ
    obtain ⟨v,hv,a⟩ := pos r hr
    have b : τ (J i (0 + modOne r)) = J i (t + modOne (-u)) :=
      ((eq _ _).mp k).resolve_left ((ej i).injective.ne n)
    exact opposite_ne hv hu (add_left_cancel ((ej i).injective (a.symm.trans b)))
  have sub (i) : range (p.q ∘ J i) ⊆ range (p.q ∘ J (m i)) := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨t,e⟩ := maps i s
    exact ⟨t,(congrArg p.q e).trans (proj _)⟩
  refine ⟨m,invol,fun i => ⟨distinct i,?_,?_⟩⟩
  · apply IsClosedEmbedding.isEmbedding
    apply (p.cov.continuous.comp (ej i).continuous).isClosedEmbedding
    intro s t h
    rcases (eq _ _).mp h with a|a
    · exact (ej i).injective a
    exact (disjoint_left.mp (dj _ _ (distinct i)) (maps i s) ⟨t,a.symm⟩).elim
  exact Subset.antisymm (sub i) (by simpa only [invol i] using sub (m i))

end
end
end WeakSakuma
end
