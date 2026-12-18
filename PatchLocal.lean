module
public import RawChart
public import ThinBand
public import ShrinkTube
public import PatchAvoid

/-!
# Localize and fill a product chart

Shrink both axes together to keep the chart in the desired open set
and away from the compact remainder of the source. Each shrunken
annulus can then be thinned and oriented independently to accommodate
the two fillings. Only the central level has to agree.
-/
@[expose] public section
namespace WeakSakuma.CrossingPatch
open Set Function Topology
noncomputable section

theorem shrink_axis {γ : T → StandardDisk} {b : T × I → StandardDisk}
    (eb : IsEmbedding b) (center : range (fun s => b (s,halfLevel)) = range γ)
    (cap : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    {r : I → I} (er : IsEmbedding r) (fix : r halfLevel = halfLevel) :
    ∃ (B : OneBand γ) (p : I → I), IsEmbedding p ∧ p halfLevel = halfLevel ∧
      ∀ s t, B.band (s,t) = b (s,r (p t)) := by
  have e : IsEmbedding (b ∘ Prod.map id r) := eb.comp (IsEmbedding.id.prodMap er)
  have c : range (fun s => (b ∘ Prod.map id r) (s,halfLevel)) = range γ := by
    change range (fun s => b (s,r halfLevel)) = _
    rw [fix,center]
  obtain ⟨B,p,ep,hp,_,eq⟩ := thin_band e c cap
  exact ⟨B,p,ep,hp,eq⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X}
  {γ η : T → StandardDisk}

theorem localize (P : CrossingPatch f γ η) (c : Continuous f) (two : AtMostTwo f)
    (sep : Disjoint (range γ) (range η))
    (capγ : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = γ s)
    (capη : ∃ d : StandardDisk → StandardDisk, IsClosedEmbedding d ∧
      ∀ s, d (diskBoundary s) = η s)
    (U : Set X) (opU : IsOpen U) (subU : range (f ∘ γ) ⊆ U)
    (W : Set X) (opW : IsOpen W) (subW : range (f ∘ γ) ⊆ W) :
    ∃ g : LocalCrossing f U γ η, range g.chart ⊆ W := by
  obtain ⟨V,opV,subV,axes⟩ := P.avoid c two sep
  let O := P.j ⁻¹' (V ∩ U ∩ W)
  have op : IsOpen O := ((opV.inter opU).inter opW).preimage P.ej.continuous
  have center (s) : (s,halfLevel,halfLevel) ∈ O := by
    have m : P.j (s,halfLevel,halfLevel) ∈ range (f ∘ γ) := by
      rw [P.hor,range_comp,← P.centerA]
      exact mem_image_of_mem f (mem_range_self s)
    exact ⟨⟨subV m,subU m⟩,subW m⟩
  obtain ⟨r,er,fix,small⟩ := shrink_tube op center
  obtain ⟨L,p,ep,hp,l⟩ := shrink_axis P.ea P.centerA capγ er fix
  obtain ⟨R,q,eq,hq,k⟩ := shrink_axis P.eb P.centerB capη er fix
  let j := P.j ∘ Prod.map id (Prod.map (r ∘ p) (r ∘ q))
  have ej : IsEmbedding j := P.ej.comp
    (IsEmbedding.id.prodMap ((er.comp ep).prodMap (er.comp eq)))
  have hor (s u) : j (s,u,halfLevel) = f (L.band (s,u)) := by
    change P.j (s,r (p u),r (q halfLevel)) = _
    rw [hq,fix,P.hor,l]
  have vert (s v) : j (s,halfLevel,v) = f (R.band (s,v)) := by
    change P.j (s,r (p halfLevel),r (q v)) = _
    rw [hp,fix,P.vert,k]
  have loc (s u v) : j (s,u,v) ∈ V ∩ U ∩ W := small s (p u) (q v)
  have axis (s u v) (h : j (s,u,v) ∈ range f) : u = halfLevel ∨ v = halfLevel := by
    rcases axes s (r (p u)) (r (q v)) (loc s u v).1.1 h with x|y
    · exact Or.inl (ep.injective (er.injective (by rw [x,hp,fix])))
    exact Or.inr (eq.injective (er.injective (by rw [y,hq,fix])))
  refine ⟨⟨L,R,j,ej,hor,vert,fun s u v _ _ _ _ => axis s u v,?_⟩,?_⟩
  · rintro _ ⟨⟨s,u,v⟩,rfl⟩
    exact (loc s u v).1.2
  rintro _ ⟨⟨s,u,v⟩,rfl⟩
  exact (loc s u v).2

end
end WeakSakuma.CrossingPatch
end
