import MonopoleEquations.BubbleTreeModels.TreeChartFamilies
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_param_of_coords {N q : ℕ} {Dt : TreeChartData B N q} {k : ℕ} (ix : CoverIndex Dt k) (ζ : StandardInnerSpace ix.rootParamDim)
    (xv : ∀ v, StandardInnerSpace (ix.combinatorics.vertexKind v).dim) (att : Fin ix.combinatorics.numVertices → RealFourSpace) (h1 : ∀ v, ix.combinatorics.attachingKind v = 1 → att v = 0)
    (h2 : ∀ v, ix.combinatorics.attachingKind v = 2 → att v = EuclideanSpace.single 0 1) :
    ∃ x : StandardInnerSpace ix.paramDim, ix.rootParamProj x = ζ ∧ (∀ v, ix.vertexParamProj v x = xv v) ∧ ∀ v, ix.attachingPoint x v = att v := by
  refine ⟨WithLp.toLp 2 fun i => Sum.elim (fun j => ζ j) (Sum.elim (fun a => xv a.1 a.2)
    (fun a => att a.1.1 a.2)) (ix.paramCoordEquiv.symm i), ?_, fun v => ?_, fun v => ?_⟩
  · ext j; simp [CoverIndex.rootParamProj]
  · ext j; simp [CoverIndex.vertexParamProj]
  · unfold CoverIndex.attachingPoint
    split_ifs with h h'
    · ext j; simp
    · exact (h1 v h').symm
    · refine (h2 v ?_).symm
      revert h h'
      generalize ix.combinatorics.attachingKind v = a
      revert a
      decide

theorem card_coordinates {N q : ℕ} {Dt : TreeChartData B N q} (c : TreeCombinatorics Dt) (d0 : ℕ) :
    Fintype.card (c.ParameterCoordinate d0) = d0 + ∑ v, (c.vertexKind v).dim + 4 * (Finset.univ.filter fun v => c.attachingKind v = 0).card := by
  simp only [TreeCombinatorics.ParameterCoordinate, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_subtype]
  ring

open Classical in
def attachmentKind {N k : ℕ} (T' : BubbleTree B N k) (v : Fin T'.numVertices) : Fin 3 :=
  if ∃ u, T'.parent v = some u ∧ (T'.bubble u).energy = 0 then
    (if T'.attachingPoint v = 0 then 1 else if T'.attachingPoint v = EuclideanSpace.single 0 1 then 2 else 0)
  else 0

theorem two_mul_card_energy_eq_zero_le_card_attach_ne_zero [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {ε₀ : ℝ}
    (T' : BubbleTree B p.numWords k) (hT : T'.IsAdmissible 𝒟 ε₀) (hN : T'.IsNormalized) :
    2 * (Finset.univ.filter fun v => (T'.bubble v).energy = 0).card ≤
      (Finset.univ.filter fun v => attachmentKind T' v ≠ 0).card := by
  classical
  have he : (EuclideanSpace.single 0 1 : RealFourSpace) ≠ 0 := by
    intro h
    have := congrArg (fun y : RealFourSpace => y 0) h
    simp at this
  have key : ∀ a : Fin 3, (∀ v, (T'.bubble v).energy = 0 → ∃ c, T'.parent c = some v ∧ attachmentKind T' c = a) →
      (Finset.univ.filter fun v => (T'.bubble v).energy = 0).card ≤
        (Finset.univ.filter fun v => attachmentKind T' v = a).card := by
    intro a ha
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := fun c => (T'.parent c).getD c))
    intro v hv
    obtain ⟨c, hc, hc'⟩ := ha v (Finset.mem_filter.1 hv).2
    exact Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc'⟩, by simp [hc]⟩
  have k1 := key 1 fun v hv => by
    obtain ⟨c, c', hc, -, ha, -⟩ := hN.exists_two_children_of_mass_eq_zero v hv
    refine ⟨c, hc, ?_⟩
    unfold attachmentKind
    rw [if_pos ⟨v, hc, hv⟩, if_pos ha]
  have k2 := key 2 fun v hv => by
    obtain ⟨c, c', -, hc, -, ha⟩ := hN.exists_two_children_of_mass_eq_zero v hv
    refine ⟨c', hc, ?_⟩
    unfold attachmentKind
    rw [if_pos ⟨v, hc, hv⟩, if_neg (by rw [ha]; exact he), if_pos ha]
  have hd : Disjoint (Finset.univ.filter fun v => attachmentKind T' v = 1)
      (Finset.univ.filter fun v => attachmentKind T' v = 2) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hu := Finset.card_union_of_disjoint hd
  have hs : ((Finset.univ.filter fun v => attachmentKind T' v = 1) ∪ (Finset.univ.filter fun v => attachmentKind T' v = 2)).card ≤
      (Finset.univ.filter fun v => attachmentKind T' v ≠ 0).card := by
    refine Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hv with h | h <;> rw [(Finset.mem_filter.1 h).2] <;> decide
  omega

theorem exists_root_same_point_and_chart [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {ε₀ : ℝ}
    (T' : BubbleTree B p.numWords k) (hT : T'.IsAdmissible 𝒟 ε₀) (v : Fin T'.numVertices) :
    ∃ w, T'.parent w = none ∧ T'.basePoint w = T'.basePoint v ∧ T'.chartIndex w = T'.chartIndex v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases h : T'.parent v with _ | u
    · exact ⟨v, h, rfl, rfl⟩
    · obtain ⟨hl, hp, hc, -⟩ := hT.parent_lt_and_basePoint_eq v u h
      obtain ⟨w, hw, hp', hc'⟩ := ih u hl
      exact ⟨w, hw, hp'.trans hp.symm, hc'.trans hc.symm⟩

end BubbleTreeCover
end MonopoleEquations
