import MonopoleEquations.BundlePairOrientation.CodiffSelfDualOrthogonalSumIso
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open CodiffSelfDualFunctoriality

theorem codiffSelfDualFunctorial_holds : CodiffSelfDualFunctorial := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M _ W _ _ _ W₁ _ _ _ κ κ₁ _ _
  exact ⟨fun L h => ⟨codiffSelfDualPair_isIso_of_isBundleIsomorphism B κ κ₁ L h, codiffSelfDualPair_adjoint_isIso_of_isBundleIsomorphism B κ κ₁ L h⟩,
    fun W₂ _ _ _ L L' => ⟨oneFormMap_comp L L', scalarSelfDualMap_comp L L'⟩,
    ⟨oneFormMap_one, scalarSelfDualMap_one, fun c L L' => ⟨oneFormMap_add_smul c L L', scalarSelfDualMap_add_smul c L L'⟩⟩,
    cotangentTensorSumMap, selfDualComplexSumMap, codiffSelfDualPair_orthogonalSum_isIso B κ κ₁, codiffSelfDualPair_adjoint_orthogonalSum_isIso B κ κ₁, fun L L₁ => ⟨oneFormMap_orthogonalSumMap_comp_cotangentTensorSumMap L L₁, scalarSelfDualMap_orthogonalSumMap_comp_selfDualComplexSumMap L L₁⟩⟩

instance instFactCodiffSelfDualFunctorial : Fact CodiffSelfDualFunctorial := ⟨codiffSelfDualFunctorial_holds⟩
end MonopoleEquations
