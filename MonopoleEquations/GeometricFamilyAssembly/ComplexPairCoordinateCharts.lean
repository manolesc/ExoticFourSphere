import MonopoleEquations.GeometricFamilyAssembly.LocalDiffeomorphCriteria
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedChartAtlas
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem isLocalDiffeomorphAt_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] (z : ℂ × ℂ) : IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ complexPairToRealFourSpace z := by
  obtain ⟨L, h1, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := isLocalDiffeomorphAt_continuousLinearEquiv L z; rwa [h1] at this

theorem isLocalDiffeomorphAt_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] (x : RealFourSpace) : IsLocalDiffeomorphAt (𝓡 4) modelComplexTwoSpace ∞ realFourSpaceToComplexPair x := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := isLocalDiffeomorphAt_continuousLinearEquiv L.symm x; rwa [h2] at this

theorem isLocalDiffeomorphAt_expChart [Fact OrthogonalComplexStructureFacts] [Fact LocalDiffeomorphCriteria] (x : RealFourSpace) : IsLocalDiffeomorphAt (𝓡 4) modelComplexTwoSpace ∞ expChart x :=
  isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_prodMap (isLocalDiffeomorphAt_complexExp _) (isLocalDiffeomorphAt_id _)) (isLocalDiffeomorphAt_realFourSpaceToComplexPair x) rfl

def coordPairsLinearEquiv : RealFourSpace ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) where
  toFun x := ((x 2, x 3), (x 1, x 0))
  invFun p := WithLp.toLp 2 ![p.2.2, p.2.1, p.1.1, p.1.2]
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := rfl

def coordPairsContinuousLinearEquiv : RealFourSpace ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := coordPairsLinearEquiv.toContinuousLinearEquiv

theorem isLocalDiffeomorphAt_collarChart [Fact OrthogonalComplexStructureFacts] [Fact LocalDiffeomorphCriteria] {g : GluingData} (X : ExtendedCollar g) (x : RealFourSpace)
    (h0 : |x 0| < 11) (h2 : |x 2| < 11) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ X.collarChart x := by
  have hH : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℝ => (X.heightFunction p.1 : ℂ) + p.2 * Complex.I) (x 2, x 3) := by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_continuousLinearEquiv Complex.equivRealProdCLM.symm _)
      (isLocalDiffeomorphAt_prodMap (isLocalDiffeomorphAt_of_deriv_pos (s := Ioo (-11) 11) isOpen_Ioo (mem_Ioo.2 (abs_lt.1 h2)) X.contDiffOn_heightFunction
        (X.deriv_heightFunction_pos _ h2)) (isLocalDiffeomorphAt_id (x 3))) rfl) (Filter.Eventually.of_forall fun p => ?_)
    apply Complex.ext <;> simp
  have hP := isLocalDiffeomorphAt_prodMap hH (X.isLocalDiffeomorphAt_collarMap (x 1) (x 0) h0)
  exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_complexPairToRealFourSpace _) (isLocalDiffeomorphAt_comp hP (isLocalDiffeomorphAt_continuousLinearEquiv coordPairsContinuousLinearEquiv x) rfl) rfl)
    (Filter.Eventually.of_forall fun y => rfl)

end MonopoleEquations.GluedChartAtlas
