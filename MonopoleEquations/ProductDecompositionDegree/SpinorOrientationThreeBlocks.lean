import MonopoleEquations.ProductDecompositionDegree.ThreeBlockProjections
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open SpinorPairIsomorphism UnitChargeBlockCriterion ThreeBlockProjections

namespace ThreeBlockProjections
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isSpinorPairIsoSignOne_of_three_blocks [Fact OrientationSignHomomorphism] [Fact BundlePairAxioms] (hP : P.IsQuaternionicUnitary) {M : CompatibleMetric B} {k : ℕ}
    {p₀ p₁ p₂ : V →L[ℝ] V} (hs : p₀ + p₁ + p₂ = 1) (h0 : p₀ * p₀ = p₀) (h1 : p₁ * p₁ = p₁)
    (h01 : p₀ * p₁ = 0) (h10 : p₁ * p₀ = 0) (c0 : ∀ h, Commute p₀ (P.groupAction h))
    (c1 : ∀ h, Commute p₁ (P.groupAction h)) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (G0 : IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (g a x) * p₀ + (1 - p₀)))
    (G1 : IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (g a x) * p₁ + (1 - p₁)))
    (G2 : IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (g a x) * p₂ + (1 - p₂))) :
    IsSpinorPairIsoSignOne M k (fun a x => P.groupAction (g a x)) :=
  isSpinorPairIsoSignOne_congr (isSpinorPairIsoSignOne_mul hP (isSpinorPairIsoSignOne_mul hP G0 G1) G2) fun _ _ => mul_add_one_sub_three_eq_of_sum_eq_one hs h0 h1 h01 h10 (c0 _) (c1 _)
end ThreeBlockProjections

theorem bifundamentalRepsPreserveSpinorOrientation_holds [Fact BundlePairAxioms] [Fact OrientationSignHomomorphism] [Fact ComplexBlockSignEqOne] [Fact DoubletBlockSignEqOne] [Fact JointRepresentationAlgebraThreeBlock] [Fact JointRepresentationAlgebraTwoBlock] :
    BifundamentalRepsPreserveSpinorOrientation := by
  obtain ⟨_, _, _, _, _, _, hJ, -, -, -, -, -, -, hb0, hb1, hb2, -, -⟩ := (Fact.out : JointRepresentationAlgebraThreeBlock)
  obtain ⟨_, _, _, _, _, _, hJa, -, -, -, -, -, -, hc1, hc2, -, -⟩ := (Fact.out : JointRepresentationAlgebraTwoBlock)
  refine ⟨?_, ?_⟩
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    have hv := hJ.isQuaternionicUnitary.1
    have hs : twoScalarBlockProjections 0 + twoScalarBlockProjections 1 + twoScalarBlockProjections 2 = 1 := by simpa [Fin.sum_univ_three] using hJ.irreducibleDecomposition.sum_eq_one
    exact (isSpinorPairIsoSignOne_of_three_blocks hv hs (hJ.irreducibleDecomposition.isEquivariantProjection 0).1 (hJ.irreducibleDecomposition.isEquivariantProjection 1).1 twoScalarBlockProjections_zero_mul_one twoScalarBlockProjections_one_mul_zero
      (fun h => (hJ.irreducibleDecomposition.isEquivariantProjection 0).2.2.2 h) (fun h => (hJ.irreducibleDecomposition.isEquivariantProjection 1).2.2.2 h)
      (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hb0 hg) (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hb1 hg) (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hb2 hg)).2
  · intro X _ _ _ _ _ _ _ 𝒜 B M k g hg
    have hv := hJa.isQuaternionicUnitary.1
    have hs : connectionBlockProjections 0 + connectionBlockProjections 1 + connectionBlockProjections 2 = 1 := by simpa [Fin.sum_univ_three] using hJa.irreducibleDecomposition.sum_eq_one
    have hb := hJa.irreducibleDecomposition.isEquivariantProjection 0
    have c0 : ∀ h, Commute (connectionBlockProjections 0) (bifundamentalTrifundamentalDoubletRep.groupAction h) := fun h => hb.2.2.2 h
    have G0 : IsSpinorPairIsoSignOne M k (fun a x => bifundamentalTrifundamentalDoubletRep.groupAction (g a x) * connectionBlockProjections 0 + (1 - connectionBlockProjections 0)) := by
      have g0 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 0) (j := 1) (by decide) (isDoubletBlock_connectionBlockProjections_zero hv hb (generatorSqEqNegNormSq_one 2)) hg
      have g1 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 1) (j := 0) (by decide) (isDoubletBlock_connectionBlockProjections_zero hv hb (generatorSqEqNegNormSq_zero 2)) hg
      have g2 := isSpinorPairIsoSignOne_mulSingle_of_isDoubletProjection hv M k (i := 2) (j := 0) (by decide) (isDoubletBlock_connectionBlockProjections_zero hv hb (generatorSqEqNegNormSq_zero 2)) hg
      refine isSpinorPairIsoSignOne_congr (isSpinorPairIsoSignOne_mul hv (isSpinorPairIsoSignOne_mul hv g0 g1) g2) fun a x => ?_
      rw [mul_add_one_sub_mul_mul_add_one_sub_of_idempotent hb.1 (c0 _) (c0 _), mul_add_one_sub_mul_mul_add_one_sub_of_idempotent hb.1 ((c0 _).mul_right (c0 _)) (c0 _), ← groupAction_mul_connectionBlockProjections_zero hv hc1 hc2]
    exact (isSpinorPairIsoSignOne_of_three_blocks hv hs hb.1 (hJa.irreducibleDecomposition.isEquivariantProjection 1).1 connectionBlockProjections_zero_mul_one connectionBlockProjections_one_mul_zero c0
      (fun h => (hJa.irreducibleDecomposition.isEquivariantProjection 1).2.2.2 h) G0 (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hc1 hg) (isSpinorPairIsoSignOne_groupAction_mul_proj_of_isUnitChargeBlock hv M k hc2 hg)).2

instance instFactBifundamentalRepsPreserveSpinorOrientation
    [Fact BundlePairAxioms] [Fact OrientationSignHomomorphism] [Fact ComplexBlockSignEqOne] [Fact DoubletBlockSignEqOne] [Fact JointRepresentationAlgebraThreeBlock] [Fact JointRepresentationAlgebraTwoBlock] :
    Fact BifundamentalRepsPreserveSpinorOrientation :=
  ⟨bifundamentalRepsPreserveSpinorOrientation_holds⟩

end MonopoleEquations
