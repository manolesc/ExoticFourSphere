import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.BundlePairOrientation.StandingFactInstances

open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace MonopoleEquations

namespace DoubletBlockIndex

open StandardCoordinateCocycle DeformationIndexSign

theorem jointSecondDoubletRep_isQuaternionicUnitary [Fact JointRepresentationAlgebraThreeBlock] : jointSecondDoubletRep.IsQuaternionicUnitary := by
  obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := (Fact.out : JointRepresentationAlgebraThreeBlock)
  exact hP.isQuaternionicUnitary.2.2

theorem jointTrifundamentalDoubletRep_isQuaternionicUnitary [Fact JointRepresentationAlgebraTwoBlock] : jointTrifundamentalDoubletRep.IsQuaternionicUnitary := by
  obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := (Fact.out : JointRepresentationAlgebraTwoBlock)
  exact hP.isQuaternionicUnitary.2.2

section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem isRealMatrixTwist_of_groupAction_eq_doubletMatrix {r s : ℕ} {P : QuaternionicRepresentation r s (QuaternionInnerProductSpace (Fin 2))} (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B)
    (hact : ∀ a b, ∀ x ∈ 𝒜.overlap a b, P.groupAction (B.liftedTransition a b x).2.2 = QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix (B.liftedTransition a b x).1 1)) :
    B.IsRealMatrixTwist ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (TransitionCocycle.trivial 𝒜 ℝ)) 1 1 := by
  refine isRealMatrixTwist_of_groupAction_eq B (isOrthogonalCocycle_orthogonalSum M.frameGeometry (isOrthogonalCocycle_trivial M.frameGeometry) (isOrthogonalCocycle_trivial M.frameGeometry)) realPairIsometry _ _ ?_ ?_
  · simp only [matrixEntry_one]
    exact rightMatrixAction_identityMatrix
  · intro a b x hx
    rw [hact a b x hx]
    congr 1
    funext i j
    exact doubletMatrix_one_eq_matrixEntry _ i j

theorem index_spinorPair_eq_neg_two_mul_of_doubletMatrix {r s : ℕ} {P : QuaternionicRepresentation r s (QuaternionInnerProductSpace (Fin 2))} (hP : P.IsQuaternionicUnitary) (hq : P.quaternionMul = QuaternionInnerProductSpace.leftMul) (B : LiftedPrincipalBundle P 𝒜)
    (M : CompatibleMetric B)
    (hact : ∀ a b, ∀ x ∈ 𝒜.overlap a b, P.groupAction (B.liftedTransition a b x).2.2 = QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix (B.liftedTransition a b x).1 1)) :
    B.spinorPair.index M.frameGeometry = -2 * M.trivialCodiffSelfDualIndex := by
  have ht := isOrthogonalCocycle_trivial (W := ℝ) M.frameGeometry
  have hd0 : M.trivialCodiffSelfDualIndex = M.codiffSelfDualIndex (TransitionCocycle.trivial 𝒜 ℝ) := rfl
  rw [spinorPair_index_eq_neg_codiffSelfDualIndex hP hq M (isRealMatrixTwist_of_groupAction_eq_doubletMatrix B M hact), codiffSelfDualIndex_orthogonalSum hP M ht ht, hd0]
  ring

end

end DoubletBlockIndex

open DoubletBlockIndex in
theorem doubletSpinorIndexFormula_holds [Fact JointRepresentationAlgebraThreeBlock] [Fact JointRepresentationAlgebraTwoBlock] : DoubletSpinorIndexFormula := by
  intro X _ _ _ _ _ _ _ 𝒜
  refine ⟨fun B M h1 ht => ?_, fun B M h0 ht => ?_⟩
  · refine index_spinorPair_eq_neg_two_mul_of_doubletMatrix jointSecondDoubletRep_isQuaternionicUnitary rfl B M fun a b x hx => ?_
    show QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix _ _) = _
    rw [h1 a b x hx, ht a b x hx]
    rfl
  · refine index_spinorPair_eq_neg_two_mul_of_doubletMatrix jointTrifundamentalDoubletRep_isQuaternionicUnitary rfl B M fun a b x hx => ?_
    show QuaternionInnerProductSpace.rightMatrixAction (doubletMatrix _ _) = _
    rw [h0 a b x hx, ht a b x hx]
    rfl

instance instFactDoubletSpinorIndexFormula [Fact JointRepresentationAlgebraThreeBlock] [Fact JointRepresentationAlgebraTwoBlock] : Fact DoubletSpinorIndexFormula := ⟨doubletSpinorIndexFormula_holds⟩

end MonopoleEquations
