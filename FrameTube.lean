module
public import GeneralPosition

/-!
# A transverse frame along consecutive segments

Interpolate two transverse vectors on each oriented segment. On a
single segment the difference of two tube values is a linear combination
of the two frame vectors and a perturbed chord. Compactness keeps that
determinant nonzero for all sufficiently small transverse coordinates.
At a join, the perturbed outgoing chords still have opposite signs.
Equality of two values on distinct branches then forces both parameters
to be at the join itself.
-/
@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

namespace FrameTube

private theorem indep {D A B : R3} {t u v : ℝ} (nz : vol D A B ≠ 0)
    (eq : t • D + u • A + v • B = 0) : t = 0 ∧ u = 0 ∧ v = 0 := by
  have h (E F : R3) : t * vol D E F + u * vol A E F + v * vol B E F = 0 := by
    calc
      _ = vol (t • D + u • A + v • B) E F := by simp [vol]; ring
      _ = 0 := by rw [eq]; simp [vol]
  have self (E F : R3) : vol E E F = 0 := by simp [vol]; ring
  have self' (E F : R3) : vol F E F = 0 := by simp [vol]; ring
  have rot (E F G : R3) : vol F G E = vol E F G := by simp [vol]; ring
  have a := h A B
  have b := h B D
  have c := h D A
  simp only [self,self',mul_zero,add_zero,zero_add] at a b c
  rw [rot D A B] at b
  rw [rot A B D,rot D A B] at c
  exact ⟨(mul_eq_zero.mp a).resolve_right nz,(mul_eq_zero.mp b).resolve_right nz,
    (mul_eq_zero.mp c).resolve_right nz⟩

private theorem apart {D E A B : R3} {t s u v : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (opp : vol D A B * vol E A B < 0)
    (eq : t • D - s • E + u • A + v • B = 0) :
    t = 0 ∧ s = 0 ∧ u = 0 ∧ v = 0 := by
  have h : t * vol D A B = s * vol E A B := by
    apply sub_eq_zero.mp
    calc
      _ = vol (t • D - s • E + u • A + v • B) A B := by simp [vol]; ring
      _ = 0 := by rw [eq]; simp [vol]
  have h0 : (t * vol D A B)^2 ≤ 0 := by
    calc
      _ = t * vol D A B * (s * vol E A B) := by rw [h];ring
      _ = (t*s) * (vol D A B * vol E A B) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht hs) opp.le
  have z := sq_eq_zero_iff.mp (h0.antisymm (sq_nonneg _))
  have zs := (mul_eq_zero.mp (h.symm.trans z)).resolve_right (right_ne_zero_of_mul opp.ne)
  rw [zs,zero_smul,sub_zero] at eq
  have p := indep (left_ne_zero_of_mul opp.ne) eq
  exact ⟨p.1,zs,p.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C A B : E → R3} {a b : E}

def Along (F : E → R3) (a b : E) : Prop :=
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → s+t = 1 →
    F (s • a + t • b) = s • F a + t • F b

theorem Along.flip {F : E → R3} (h : Along F a b) : Along F b a := by
  intro s t hs ht st
  rw [add_comm,h t s ht hs (by linarith),add_comm]

private theorem expand (c : Along C a b) (ha : Along A a b) (hb : Along B a b)
    {x : E} (m : x ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ x = a + t • (b-a) ∧
      C x = C a + t • (C b-C a) ∧ A x = A a + t • (A b-A a) ∧
      B x = B a + t • (B b-B a) := by
  obtain ⟨s,t,hs,ht,st,rfl⟩ := m
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · rw [show s = 1-t by linarith];module
  · rw [c s t hs ht st,show s = 1-t by linarith];module
  · rw [ha s t hs ht st,show s = 1-t by linarith];module
  · rw [hb s t hs ht st,show s = 1-t by linarith];module

def tube (C A B : E → R3) (p : E × ℝ × ℝ) :=
  C p.1 + p.2.1 • A p.1 + p.2.2 • B p.1

def chord (C A B : E → R3) (a b : E) (w : ℝ × ℝ) :=
  C b - C a + w.1 • (A b - A a) + w.2 • (B b - B a)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem chord_cont (C A B : E → R3) (a b : E) : Continuous (chord C A B a b) := by
  unfold chord
  fun_prop

private theorem one_piece (c : Along C a b) (ha : Along A a b) (hb : Along B a b)
    (nz : ∀ x ∈ segment ℝ a b, vol (C b - C a) (A x) (B x) ≠ 0) :
    ∃ U ∈ 𝓝 ((0:ℝ),(0:ℝ)), InjOn (tube C A B) (segment ℝ a b ×ˢ U) := by
  let F := fun p : (ℝ × ℝ) × ℝ => vol (chord C A B a b p.1)
    ((1-p.2) • A a + p.2 • A b) ((1-p.2) • B a + p.2 • B b)
  have cf : Continuous F :=
    vol_cont ((chord_cont C A B a b).comp continuous_fst) (by fun_prop) (by fun_prop)
  have sub : {((0:ℝ),(0:ℝ))} ×ˢ Icc (0:ℝ) 1 ⊆ {p | F p ≠ 0} := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change p = _ at hp
    subst p
    have lo := sub_nonneg.mpr ht.2
    have eq : 1 - t + t = 1 := by ring
    have h := nz _ ⟨1-t,t,lo,ht.1,eq,rfl⟩
    rw [ha _ _ lo ht.1 eq,hb _ _ lo ht.1 eq] at h
    simpa [F,chord] using h
  have op : IsOpen {p | F p ≠ 0} := isOpen_ne_fun cf continuous_const
  obtain ⟨U,V,o,_,m,n,good⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  refine ⟨U,o.mem_nhds (m rfl),?_⟩
  rintro ⟨x,u,v⟩ ⟨hx,hu⟩ ⟨y,r,w⟩ ⟨hy,_⟩ eq
  have nz' : vol (chord C A B a b (u,v)) (A y) (B y) ≠ 0 := by
    obtain ⟨s,t,hs,ht,st,rfl⟩ := hy
    rw [ha _ _ hs ht st,hb _ _ hs ht st]
    have h := good (show ((u,v),t) ∈ U ×ˢ V from ⟨hu,n ⟨ht,by linarith⟩⟩)
    rw [show s = 1-t by linarith]
    exact h
  obtain ⟨t,_,xt,ct,at',bt⟩ := expand c ha hb hx
  obtain ⟨s,_,ys,cs,as',bs⟩ := expand c ha hb hy
  have h : (t-s) • chord C A B a b (u,v) + (u-r) • A y + (v-w) • B y = 0 := by
    calc
      _ = tube C A B (x,u,v) - tube C A B (y,r,w) := by
        simp only [tube,chord,ct,at',bt,cs,as',bs]
        module
      _ = 0 := sub_eq_zero.mpr eq
  obtain ⟨l,p,q⟩ := indep nz' h
  exact Prod.ext (xt.trans (by rw [sub_eq_zero.mp l,ys]))
    (Prod.ext (sub_eq_zero.mp p) (sub_eq_zero.mp q))

private theorem two_pieces {x y z : E}
    (c : Along C x y) (ha : Along A x y) (hb : Along B x y)
    (d : Along C x z) (ka : Along A x z) (kb : Along B x z)
    (opp : vol (C y - C x) (A x) (B x) * vol (C z - C x) (A x) (B x) < 0) :
    ∀ᶠ w : (E × ℝ × ℝ) × E × ℝ × ℝ in 𝓝 ((x,0,0),x,0,0),
      w.1.1 ∈ segment ℝ x y → w.2.1 ∈ segment ℝ x z →
      tube C A B w.1 = tube C A B w.2 → w.1 = w.2 := by
  let F := fun w : (E × ℝ × ℝ) × E × ℝ × ℝ =>
    vol (chord C A B x y w.1.2) (A x) (B x) * vol (chord C A B x z w.2.2) (A x) (B x)
  have cf : Continuous F := (vol_cont ((chord_cont C A B x y).comp continuous_fst.snd)
      continuous_const continuous_const).mul
    (vol_cont ((chord_cont C A B x z).comp continuous_snd.snd)
      continuous_const continuous_const)
  have h : ∀ᶠ w in 𝓝 ((x,0,0),x,0,0), F w < 0 :=
    cf.continuousAt (isOpen_Iio.mem_nhds (by simpa [F,chord] using opp))
  filter_upwards [h] with w hw
  rcases w with ⟨⟨p,u,v⟩,q,r,l⟩
  intro hp hq eq
  dsimp only at hp hq
  obtain ⟨t,ht,pt,ct,at',bt⟩ := expand c ha hb hp
  obtain ⟨s,hs,qs,cs,as',bs⟩ := expand d ka kb hq
  have e : t • chord C A B x y (u,v) - s • chord C A B x z (r,l) +
      (u-r) • A x + (v-l) • B x = 0 := by
    calc
      _ = tube C A B (p,u,v) - tube C A B (q,r,l) := by
        simp only [tube,chord,ct,at',bt,cs,as',bs]
        module
      _ = 0 := sub_eq_zero.mpr eq
  obtain ⟨h1,h2,h3,h4⟩ := apart ht hs hw e
  exact Prod.ext (by change p = q; rw [pt,qs,h1,h2,zero_smul,zero_smul])
    (Prod.ext (sub_eq_zero.mp h3) (sub_eq_zero.mp h4))

private theorem orient {x : E} (h : x = a ∨ x = b)
    (c : Along C a b) (ha : Along A a b) (hb : Along B a b) :
    ∃ y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ segment ℝ a b = segment ℝ x y ∧
      Along C x y ∧ Along A x y ∧ Along B x y := by
  rcases h with rfl | rfl
  · exact ⟨b,.inl ⟨rfl,rfl⟩,rfl,c,ha,hb⟩
  exact ⟨a,.inr ⟨rfl,rfl⟩,segment_symm ..,c.flip,ha.flip,hb.flip⟩

end FrameTube

open FrameTube in
theorem frame_tube {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {Z : Set E} (a b : J → E) (cover : Z = ⋃ i, segment ℝ (a i) (b i))
    (meet : ∀ i j, i ≠ j → ∀ x ∈ segment ℝ (a i) (b i),
      x ∈ segment ℝ (a j) (b j) → x = a i ∨ x = b i)
    (C A B : E → R3)
    (c : ∀ i (s t : ℝ), 0 ≤ s → 0 ≤ t → s+t = 1 →
      C (s • a i + t • b i) = s • C (a i) + t • C (b i))
    (ha : ∀ i (s t : ℝ), 0 ≤ s → 0 ≤ t → s+t = 1 →
      A (s • a i + t • b i) = s • A (a i) + t • A (b i))
    (hb : ∀ i (s t : ℝ), 0 ≤ s → 0 ≤ t → s+t = 1 →
      B (s • a i + t • b i) = s • B (a i) + t • B (b i))
    (nz : ∀ i, ∀ x ∈ segment ℝ (a i) (b i), vol (C (b i)-C (a i)) (A x) (B x) ≠ 0)
    (adj : ∀ i j, i ≠ j → ∀ x y z,
      (x = a i ∧ y = b i ∨ x = b i ∧ y = a i) →
      (x = a j ∧ z = b j ∨ x = b j ∧ z = a j) →
      vol (C y - C x) (A x) (B x) * vol (C z - C x) (A x) (B x) < 0) :
    ∀ x ∈ Z, ∃ O ∈ 𝓝 (x,(0:ℝ),(0:ℝ)),
      InjOn (fun p : E × ℝ × ℝ => C p.1 + p.2.1 • A p.1 + p.2.2 • B p.1)
        (O ∩ (Prod.fst ⁻¹' Z)) := by
  intro x _
  have closed (i : J) : IsClosed (segment ℝ (a i) (b i)) := by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  let p := (x,(0:ℝ),(0:ℝ))
  have ev : ∀ᶠ w in 𝓝 (p,p), ∀ i j, w.1.1 ∈ segment ℝ (a i) (b i) →
      w.2.1 ∈ segment ℝ (a j) (b j) → tube C A B w.1 = tube C A B w.2 → w.1 = w.2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · subst j
      obtain ⟨U,m,k⟩ := one_piece (c i) (ha i) (hb i) (nz i)
      have l : ∀ᶠ w in 𝓝 (p,p), w.1.2 ∈ U := continuous_fst.snd.continuousAt m
      have r : ∀ᶠ w in 𝓝 (p,p), w.2.2 ∈ U := continuous_snd.snd.continuousAt m
      filter_upwards [l,r] with w a b
      exact fun u v e => k ⟨u,a⟩ ⟨v,b⟩ e
    by_cases hi : x ∈ segment ℝ (a i) (b i)
    · by_cases hj : x ∈ segment ℝ (a j) (b j)
      · obtain ⟨y,ey,sy,cy,ay,by'⟩ := orient (meet i j h x hi hj) (c i) (ha i) (hb i)
        obtain ⟨z,ez,sz,cz,az,bz⟩ := orient (meet j i (Ne.symm h) x hj hi) (c j) (ha j) (hb j)
        rw [sy,sz]
        exact two_pieces cy ay by' cz az bz (adj i j h x y z ey ez)
      have out : ∀ᶠ w in 𝓝 (p,p), w.2.1 ∉ segment ℝ (a j) (b j) :=
        continuous_snd.fst.continuousAt (x := (p,p)) ((closed j).isOpen_compl.mem_nhds hj)
      exact out.mono fun _ k _ m => (k m).elim
    have out : ∀ᶠ w in 𝓝 (p,p), w.1.1 ∉ segment ℝ (a i) (b i) :=
      continuous_fst.fst.continuousAt (x := (p,p)) ((closed i).isOpen_compl.mem_nhds hi)
    exact out.mono fun _ k m => (k m).elim
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp ev
  refine ⟨U ∩ V,inter_mem hu hv,?_⟩
  rintro u ⟨a,h⟩ v ⟨b,k⟩ eq
  rw [mem_preimage,cover] at h k
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨j,hj⟩ := mem_iUnion.mp k
  exact sub (show (u,v) ∈ U ×ˢ V from ⟨a.1,b.2⟩) i j hi hj eq

end
end WeakSakuma.Position
end
