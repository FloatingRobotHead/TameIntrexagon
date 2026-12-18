module

public import WeakSakuma

/-!
# Finite affine formulas in two real variables

The predicate records only a finite list of candidate formulas.
It does not require a choice of cells, or even continuity of the function.
-/

@[expose] public section
namespace WeakSakuma

def FiniteAffine (S : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c a b : ι → ℝ),
    ∀ x ∈ S, ∃ i, f x = c i + a i * x.1 + b i * x.2

namespace FiniteAffine

variable {S : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → ℝ}

theorem affine (S : Set (ℝ × ℝ)) (c a b : ℝ) :
    FiniteAffine S (fun x => c + a * x.1 + b * x.2) :=
  ⟨Unit,inferInstance,fun _ => c,fun _ => a,fun _ => b,fun _ _ => ⟨(),rfl⟩⟩

theorem const (S : Set (ℝ × ℝ)) (r : ℝ) : FiniteAffine S (fun _ => r) := by
  simpa using affine S r 0 0

theorem fst (S : Set (ℝ × ℝ)) : FiniteAffine S (fun x => x.1) := by
  simpa using affine S 0 1 0

theorem snd (S : Set (ℝ × ℝ)) : FiniteAffine S (fun x => x.2) := by
  simpa using affine S 0 0 1

theorem mono {T : Set (ℝ × ℝ)} (hf : FiniteAffine S f) (h : T ⊆ S) : FiniteAffine T f := by
  obtain ⟨ι,hι,c,a,b,hf⟩ := hf
  exact ⟨ι,hι,c,a,b,fun x hx => hf x (h hx)⟩

theorem congr (hf : FiniteAffine S f) (h : Set.EqOn f g S) : FiniteAffine S g := by
  obtain ⟨ι,hι,c,a,b,hf⟩ := hf
  refine ⟨ι,hι,c,a,b,?_⟩
  intro x hx
  rw [← h hx]
  exact hf x hx

theorem select {ι : Type} [Finite ι] (g : ι → (ℝ × ℝ) → ℝ)
    (hg : ∀ i, FiniteAffine S (g i)) (h : ∀ x ∈ S, ∃ i, f x = g i x) :
    FiniteAffine S f := by
  unfold FiniteAffine at hg
  choose J hJ c a b h₀ using hg
  letI : ∀ i, Finite (J i) := hJ
  refine ⟨(Σ i, J i),inferInstance,fun p => c p.1 p.2,fun p => a p.1 p.2,
    fun p => b p.1 p.2,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := h x hx
  obtain ⟨j,hj⟩ := h₀ i x hx
  exact ⟨⟨i,j⟩,hi.trans hj⟩

theorem either {k : (ℝ × ℝ) → ℝ} (hf : FiniteAffine S f) (hg : FiniteAffine S g)
    (h : ∀ x ∈ S, k x = f x ∨ k x = g x) : FiniteAffine S k := by
  refine select (fun i : Bool => if i then f else g) (by
    intro i
    cases i
    · exact hg
    exact hf) ?_
  intro x hx
  exact (h x hx).elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)

theorem add (hf : FiniteAffine S f) (hg : FiniteAffine S g) :
    FiniteAffine S (fun x => f x + g x) := by
  obtain ⟨ι,hι,c,a,b,hf⟩ := hf
  obtain ⟨κ,hκ,d,u,v,hg⟩ := hg
  refine ⟨ι × κ,inferInstance,fun p => c p.1 + d p.2,fun p => a p.1 + u p.2,
    fun p => b p.1 + v p.2,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hf x hx
  obtain ⟨j,hj⟩ := hg x hx
  refine ⟨(i,j),?_⟩
  simp only [hi,hj]
  ring

theorem smul (hf : FiniteAffine S f) (r : ℝ) : FiniteAffine S (fun x => r * f x) := by
  obtain ⟨ι,hι,c,a,b,hf⟩ := hf
  refine ⟨ι,hι,fun i => r * c i,fun i => r * a i,fun i => r * b i,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hf x hx
  refine ⟨i,?_⟩
  simp only [hi]
  ring

theorem neg (hf : FiniteAffine S f) : FiniteAffine S (fun x => -f x) := by
  simpa using hf.smul (-1)

theorem sub (hf : FiniteAffine S f) (hg : FiniteAffine S g) :
    FiniteAffine S (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem max (hf : FiniteAffine S f) (hg : FiniteAffine S g) :
    FiniteAffine S (fun x => max (f x) (g x)) :=
  hf.either hg (fun x _ => (le_total (f x) (g x)).elim
    (fun h => .inr (max_eq_right h)) (fun h => .inl (max_eq_left h)))

theorem min (hf : FiniteAffine S f) (hg : FiniteAffine S g) :
    FiniteAffine S (fun x => min (f x) (g x)) :=
  hf.either hg (fun x _ => (le_total (f x) (g x)).elim
    (fun h => .inl (min_eq_left h)) (fun h => .inr (min_eq_right h)))

theorem abs (hf : FiniteAffine S f) : FiniteAffine S (fun x => |f x|) := by
  simpa only [abs_eq_max_neg] using hf.max hf.neg

theorem norm (S : Set (ℝ × ℝ)) : FiniteAffine S (fun x => ‖x‖) := by
  simpa only [Prod.norm_def,Real.norm_eq_abs] using (fst S).abs.max (snd S).abs

end FiniteAffine
end WeakSakuma
