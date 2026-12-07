import MonopoleEquations.ProductDecompositionDegree.CircleOperatorIndex
noncomputable section
namespace MonopoleEquations
open ProductDecompositionIndex

theorem productInvertibleCoulombGauge_holds [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] [Fact IndexCalculus] [Fact IndexStability] [Fact ProductStructureProperties] :
    ProductInvertibleCoulombGauge := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R h₁ h hD hy
  obtain ⟨y, hyO, hyΩ⟩ := hy
  obtain ⟨⟨hB, hBi⟩, ⟨hL, hLi⟩⟩ := circleOperators_isFiniteIndex_and_index D 𝒢₁ t₁ 𝒢 t R₁ R h₁ h hD y hyO hyΩ
  have hPsi := augmentedFormOperator_isInvertible D.toLinearPairingData hD.linearData_spec hB hBi
  have hLap := augmentedSecondOrderOperator_isInvertible D.toLinearPairingData hD.linearData_spec hL hLi
  exact ⟨⟨hPsi, hLap⟩, exists_gaugeFixingProjection D.toLinearPairingData hD.linearData_spec hLap⟩

instance instFactProductInvertibleCoulombGauge
    [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] [Fact IndexCalculus] [Fact IndexStability] [Fact ProductStructureProperties] :
    Fact ProductInvertibleCoulombGauge := ⟨productInvertibleCoulombGauge_holds⟩

end MonopoleEquations
