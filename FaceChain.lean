module
public import EdgeCycle
public import MinimalFill
public import MarkDegree
public import CircleGraph
public import TerminalNerve

/-!
# A relative two-chain for the lifted slope

The selected triangles have odd multiplicity at exactly the marked edges.
No nonempty subset of the selected triangles is a mod-two cycle. The
triangles belong to the last three-dimensional space, with no assertion
yet that they make a surface or are contained in its boundary.
-/
@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation.Numbering
open Set Topology Tower Radial Terminal
noncomputable section
variable {F : Domain → R3} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} {H : P.Rise f} {D : H.Triangulation} (N : D.Numbering)

abbrev rimEdges := D.curveEdges N.sk N.v

structure ChainFilling (B : Finset (Fin N.sk.f)) : Prop where
  marked : N.rimEdges.Nonempty
  valence : ∀ v,
    (N.rimEdges.filter (fun i => N.sk.left i = v ∨ N.sk.right i = v)).card = 0 ∨
    (N.rimEdges.filter (fun i => N.sk.left i = v ∨ N.sk.right i = v)).card = 2
  boundary : ∀ x : Vec N.sk.e, (∑ t ∈ B, N.sk.d₁ x t) = ∑ i ∈ N.rimEdges, x i
  parity : ∀ i, Odd (B.filter (fun t => i ∈ N.sk.sidesOf t)).card ↔ i ∈ N.rimEdges
  noClosed : ∀ C ⊆ B, (∀ x : Vec N.sk.e, (∑ t ∈ C, N.sk.d₁ x t) = 0) → C = ∅
  minimal : ∀ C ⊂ B, ¬ (∀ x : Vec N.sk.e, (∑ t ∈ C, N.sk.d₁ x t) = ∑ i ∈ N.rimEdges, x i)

theorem fill (em : IsClosedEmbedding H.curve) : ∃ B, N.ChainFilling B := by
  have v := D.valence em
  have ne := D.curveEdges_nonempty N.sk N.v N.nerve v
  have deg := D.edge_degree N.sk N.v N.nerve v
  have gen := N.sk.fill_cycle N.triangles N.exactness N.rimEdges deg N.nerve.distinct
  obtain ⟨B,b,c,d⟩ := N.sk.minimal_fill_strict N.rimEdges gen
  exact ⟨B,ne,deg,b,N.sk.fill_parity N.distinct b,c,d⟩

end
end WeakSakuma.Presentation.Rise.Triangulation.Numbering
end
