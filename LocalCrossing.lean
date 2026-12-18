module

public import LocalSign

/-!
# Assembling one product chart per embedded double curve

The local input is available on an arbitrary neighborhood of a single
embedded projected curve with its two preimages. We select the pairs,
separate their images by compactness, choose one chart for each pair,
and recover both coordinate systems and the disjoint source annuli.
-/
@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

/-- A source annulus about a prescribed curve, together with a
Schoenflies filling at its inner rim. The center is specified as a set. -/
structure OneBand (γ : T → StandardDisk) where
  band : T × I → StandardDisk
  emb : IsEmbedding band
  center : range (fun s => band (s,halfLevel)) = range γ
  cap : StandardDisk → StandardDisk
  disk : IsEmbedding cap
  seam : range (fun s => band (s,1)) = range (cap ∘ diskBoundary)
  clean : ∀ z, ‖z.val‖ < 1 → cap z ∉ range band
  open_inside : IsOpen ((range band ∪ range cap) \ range (fun s => band (s,0)))
  inner : ∀ s, diskBoundary s ∉ range band ∪ range cap

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem finite_disjoint_neighborhoods {K : Type} [Finite K] (S : K → Set X)
    (co : ∀ k, IsCompact (S k)) (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ W : K → Set X, (∀ k, IsOpen (W k)) ∧ (∀ k, S k ⊆ W k) ∧
      ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
  have aux (i j) : ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ S i ⊆ u ∧ S j ⊆ v ∧
      (i ≠ j → Disjoint u v) := by
    by_cases e : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun h => (h e).elim⟩
    obtain ⟨u,v,a,b,c,d,h⟩ := SeparatedNhds.of_isCompact_isCompact (co i) (co j) (dis i j e)
    exact ⟨u,v,a,b,c,d,fun _ => h⟩
  choose u v h using aux
  refine ⟨fun k => ⋂ j, u k j ∩ v j k,?_,?_,?_⟩
  · exact fun k => isOpen_iInter_of_finite fun j => (h k j).1.inter (h j k).2.1
  · exact fun k _ m => mem_iInter.mpr fun j => ⟨(h k j).2.2.1 m,(h j k).2.2.2.1 m⟩
  exact fun i j e => disjoint_left.mpr fun _ a b => disjoint_left.mp ((h i j).2.2.2.2 e)
    (mem_iInter.mp a j).1 (mem_iInter.mp b i).2

/-- A single crossing chart for the two sides of one curve. The
horizontal and vertical coordinates are the old sheets. -/
structure LocalCrossing (f : StandardDisk → X) (U : Set X) (γ η : T → StandardDisk) where
  left : OneBand γ
  right : OneBand η
  chart : T × I × I → X
  emb : IsEmbedding chart
  horizontal : ∀ s u, chart (s,u,halfLevel) = f (left.band (s,u))
  vertical : ∀ s v, chart (s,halfLevel,v) = f (right.band (s,v))
  axes : ∀ s u v, 0 < u → u < 1 → 0 < v → v < 1 →
    chart (s,u,v) ∈ range f → u = halfLevel ∨ v = halfLevel
  safe : range chart ⊆ U

namespace LocalCrossing
variable {f : StandardDisk → X} {U : Set X} {γ η : T → StandardDisk}
    (G : LocalCrossing f U γ η)

section
omit [T2Space X]

theorem disjoint (h : Disjoint (range γ) (range η)) :
    Disjoint (range G.left.band) (range G.right.band) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨s,u⟩,rfl⟩ ⟨⟨t,v⟩,e⟩
  have eq := G.emb.injective ((G.vertical t v).trans
    ((congrArg f e).trans (G.horizontal s u).symm))
  have a : u = halfLevel := congrArg Prod.fst (congrArg Prod.snd eq.symm)
  have b : v = halfLevel := congrArg Prod.snd (congrArg Prod.snd eq)
  subst u v
  rw [← G.left.center,← G.right.center] at h
  exact disjoint_left.mp h (mem_range_self s) ⟨t,e⟩

def side : Bool → T → StandardDisk
  | false => γ
  | true => η

def ann : (b : Bool) → OneBand (side (γ := γ) (η := η) b)
  | false => G.left
  | true => G.right

def box : Bool → T × I × I → X
  | false => G.chart
  | true => G.chart ∘ (Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)

theorem box_emb (b : Bool) : IsEmbedding (G.box b) := by
  cases b
  · exact G.emb
  exact G.emb.comp ((Homeomorph.refl T).prodCongr (Homeomorph.prodComm I I)).isEmbedding

theorem sub (b : Bool) : range (G.box b) ⊆ range G.chart := by
  rintro _ ⟨x,rfl⟩
  cases b <;> exact ⟨_,rfl⟩

theorem axis (b : Bool) (s : T) (t : I) :
    G.box b (s,t,halfLevel) = f ((G.ann b).band (s,t)) := by
  cases b
  · exact G.horizontal _ _
  exact G.vertical _ _

theorem band_sub (b : Bool) {x : StandardDisk} (h : x ∈ range (G.ann b).band) :
    f x ∈ range G.chart := by
  obtain ⟨⟨s,t⟩,rfl⟩ := h
  exact G.sub b ⟨_,G.axis b s t⟩

theorem axis_test (b : Bool) (s : T) (u v : I) (lo : 0 < u) (hi : u < 1)
    (p : 0 < v) (q : v < 1) (m : G.box b (s,u,v) ∈ range f) :
    u = halfLevel ∨ v = halfLevel := by
  cases b
  · exact G.axes s u v lo hi p q m
  exact (G.axes s v u p q lo hi m).symm

theorem central (b : Bool) (s : T) :
    G.box b (s,halfLevel,halfLevel) = G.chart (s,halfLevel,halfLevel) := by
  cases b <;> rfl

theorem flip (a b : Bool) (ne : a ≠ b) (s t : T)
    (eq : G.box a (s,halfLevel,halfLevel) = G.box b (t,halfLevel,halfLevel))
    (u v : I) : G.box a (s,u,v) = G.box b (t,v,u) := by
  rw [G.central,G.central] at eq
  have e : s = t := congrArg Prod.fst (G.emb.injective eq)
  subst t
  cases a <;> cases b <;> first | rfl | exact (ne rfl).elim

end

section
variable {K : Type} [Fintype K] {a b : K → T → StandardDisk}
    (g : ∀ i, LocalCrossing f U (a i) (b i))
    (dis : ∀ i, Disjoint (range (a i)) (range (b i)))
    (apart : ∀ i j, i ≠ j → Disjoint (range (g i).chart) (range (g j).chart))

def annuli : Annuli (K × Bool) where
  band k := ((g k.1).ann k.2).band
  emb k := ((g k.1).ann k.2).emb
  separate := by
    rintro ⟨i,r⟩ ⟨j,s⟩ ne
    by_cases e : i = j
    · subst j
      cases r <;> cases s
      · exact (ne rfl).elim
      · exact (g i).disjoint (dis i)
      · exact ((g i).disjoint (dis i)).symm
      exact (ne rfl).elim
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp (apart _ _ e)
      ((g i).band_sub r x) ((g j).band_sub s y)
  cap k := ((g k.1).ann k.2).cap
  disk k := ((g k.1).ann k.2).disk
  seam k := ((g k.1).ann k.2).seam
  clean k := ((g k.1).ann k.2).clean
  open_inside k := ((g k.1).ann k.2).open_inside
  inner k := ((g k.1).ann k.2).inner

def assemble (locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔
    ∃ i, z ∈ range (a i) ∪ range (b i)) : BandProjection f U where
  L := K × Bool
  A := annuli g dis apart
  locus z := by
    rw [locus]
    constructor
    · rintro ⟨i,h|h⟩
      · rw [← (g i).left.center] at h
        exact ⟨(i,false),h⟩
      rw [← (g i).right.center] at h
      exact ⟨(i,true),h⟩
    rintro ⟨⟨i,r⟩,s,e⟩
    cases r
    · exact ⟨i,.inl (by rw [← (g i).left.center]; exact ⟨s,e⟩)⟩
    exact ⟨i,.inr (by rw [← (g i).right.center]; exact ⟨s,e⟩)⟩
  chart k := (g k.1).box k.2
  emb k := (g k.1).box_emb _
  axis k := (g k.1).axis k.2
  apart := by
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    by_cases e : i = j
    · subst j
      exact (disjoint_left.mp h (mem_range_self 0)
        ⟨0,((g i).central s _).trans ((g i).central r _).symm⟩).elim
    exact (apart _ _ e).mono ((g i).sub r) ((g j).sub s)
  compatible := by
    rintro ⟨i,r⟩ ⟨j,s⟩ ne t u eq
    by_cases e : i = j
    · subst j
      exact (g i).flip r s (fun h => ne (Prod.ext rfl h)) _ _ eq
    exact (disjoint_left.mp (apart _ _ e) ((g i).sub r (mem_range_self _))
      ((g j).sub s ⟨_,eq.symm⟩)).elim
  axes k := (g k.1).axis_test k.2
  safe k := ((g k.1).sub k.2).trans (g k.1).safe

end

/-- The reverse ordering requires no further chart. -/
def transpose : LocalCrossing f U η γ where
  left := G.right
  right := G.left
  chart := G.box true
  emb := G.box_emb _
  horizontal := G.vertical
  vertical := G.horizontal
  axes := G.axis_test _
  safe := (G.sub _).trans G.safe

end LocalCrossing

/-- A finite transverse double locus. Local data are requested only
when two distinct source curves already project homeomorphically to the
same curve. There is no advance choice of mates, disjoint neighborhoods,
cut pieces, or identifications between different product charts. -/
structure TransverseCircles (f : StandardDisk → X) (U : Set X) where
  L : Type
  [finite : Fintype L]
  γ : L → T → StandardDisk
  emb : ∀ i, IsEmbedding (γ i)
  sep : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j))
  locus : ∀ z, (∃ w, z ≠ w ∧ f z = f w) ↔ ∃ i s, γ i s = z
  sign : ∀ i, LocalSign (f ∘ γ i)
  crossing : ∀ i j, i ≠ j → IsEmbedding (f ∘ γ i) → IsEmbedding (f ∘ γ j) →
    range (f ∘ γ i) = range (f ∘ γ j) → ∀ W : Set X, IsOpen W → range (f ∘ γ i) ⊆ W →
      ∃ g : LocalCrossing f U (γ i) (γ j), range g.chart ⊆ W

attribute [instance] TransverseCircles.finite

namespace TransverseCircles
variable {f : StandardDisk → X} {U : Set X} (H : TransverseCircles f U)

omit [T2Space X] in
theorem curve_disjoint (two : AtMostTwo f) {i j k : H.L}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (same : range (f ∘ H.γ i) = range (f ∘ H.γ j)) :
    Disjoint (range (f ∘ H.γ i)) (range (f ∘ H.γ k)) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨u,e⟩
  obtain ⟨t,eq⟩ := (show (f ∘ H.γ i) s ∈ range (f ∘ H.γ j) by
    rw [← same]; exact mem_range_self _)
  have p := two _ _ _
    (fun h => disjoint_left.mp (H.sep _ _ ij) (mem_range_self _) ⟨_,h.symm⟩)
    (fun h => disjoint_left.mp (H.sep _ _ ik) (mem_range_self _) ⟨_,h.symm⟩) eq.symm e.symm
  exact disjoint_left.mp (H.sep _ _ jk) (mem_range_self _) ⟨_,p.symm⟩

theorem assemble (two : AtMostTwo f) (m : H.L → H.L) (inv : Involutive m)
    (paired : ∀ i, m i ≠ i ∧ IsEmbedding (f ∘ H.γ i) ∧
      range (f ∘ H.γ i) = range (f ∘ H.γ (m i))) :
    Nonempty (BandProjection f U) := by
  classical
  let e := Fintype.equivFin H.L
  let K := {i : H.L // e i < e (m i)}
  let S (i : K) := range (f ∘ H.γ i.val)
  have co (i : K) : IsCompact (S i) := isCompact_range (paired _).2.1.continuous
  have ap (i j : K) (ne : i ≠ j) : Disjoint (S i) (S j) := by
    have g : m i.val ≠ j.val := by
      intro h
      have n := j.property
      rw [← h,inv] at n
      exact i.property.not_ge n.le
    exact H.curve_disjoint two (paired i.val).1.symm
      (fun h => ne (Subtype.ext h)) g (paired _).2.2
  obtain ⟨W,op,sub,dis⟩ := finite_disjoint_neighborhoods S co ap
  choose g bound using (fun i : K => H.crossing i.val (m i.val)
    (paired _).1.symm (paired _).2.1 (paired _).2.1 (paired _).2.2 (W i) (op i) (sub i))
  have loc (z) : (∃ w, z ≠ w ∧ f z = f w) ↔
      ∃ i : K, z ∈ range (H.γ i.val) ∪ range (H.γ (m i.val)) := by
    rw [H.locus]
    constructor
    · rintro ⟨i,s,h⟩
      rcases lt_or_gt_of_ne (e.injective.ne (paired i).1.symm) with l|l
      · exact ⟨⟨i,l⟩,.inl ⟨s,h⟩⟩
      exact ⟨⟨m i,by rwa [inv]⟩,.inr ⟨s,by simpa only [inv i] using h⟩⟩
    rintro ⟨i,a|b⟩
    · exact ⟨i.val,a⟩
    exact ⟨m i.val,b⟩
  exact ⟨LocalCrossing.assemble (a := fun i : K => H.γ i.val)
    (b := fun i => H.γ (m i.val)) g (fun i => H.sep _ _ (paired _).1.symm)
    (fun i j ne => (dis i j ne).mono (bound i) (bound j)) loc⟩

end TransverseCircles

section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {d : StandardDisk → p.E} {C : T → X} {U : Set X}

theorem TransverseCircles.bands (H : TransverseCircles (p.q ∘ d) U)
    (two : p.Two) (hd : IsEmbedding d) : Nonempty (BandProjection (p.q ∘ d) U) := by
  have sign := negative_double_circles two hd H.emb H.sep H.locus H.sign
  obtain ⟨m,inv,pairs⟩ := separate_double_circles two hd H.emb H.sep H.locus sign
  exact H.assemble (AtMostTwo.proj two hd.injective) m inv pairs

theorem TransverseCircles.resolve (H : TransverseCircles (p.q ∘ d) U)
    (two : p.Two) (hd : IsEmbedding d)
    (bd : ∀ s, p.q (d (diskBoundary s)) = C s)
    (prop : ∀ z : StandardDisk, ‖z.val‖ < 1 → p.q (d z) ∈ U) :
    ∃ e : StandardDisk → X, IsClosedEmbedding e ∧
      (∀ s, e (diskBoundary s) = C s) ∧
      ∀ z : StandardDisk, ‖z.val‖ < 1 → e z ∈ U := by
  obtain ⟨G⟩ := H.bands two hd
  exact G.resolve (p.cov.continuous.comp hd.continuous) (AtMostTwo.proj two hd.injective) bd prop

end
end
end WeakSakuma
end
