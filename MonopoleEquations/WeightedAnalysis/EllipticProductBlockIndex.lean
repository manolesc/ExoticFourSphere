import MonopoleEquations.WeightedAnalysis.OrderOneOperatorComposition
noncomputable section
namespace MonopoleEquations
open InnerProductScale OrderOneOperatorIndex

theorem ellipticProductBlockIndex_holds [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] [Fact HypoellipticLowerOrderPerturbation] [Fact RegularityIndexComp] [Fact RegularityIndexBlockDiagonal]
    [Fact OperatorPathLaws] : EllipticProductBlockIndex := by
  intro S _ _ σ W _ _ σW Y _ _ σY M _ _ σM W' _ _ σW' Y' _ _ σY' L _ _ σL T Ts T' Ts'
    pY pM iY iM qY qL jY jL hσ hW hY hM hW' hY' hL hT hT' hs hs' hB1 hB2 hC1 hC2
  obtain ⟨hT1, -, -, hTi⟩ := (Fact.out : EllipticRangeKernelDecomposition) S σ W σW T Ts hσ hW hT
  obtain ⟨hTs1, -, -, hTsi⟩ := (Fact.out : EllipticRangeKernelDecomposition) W σW S σ Ts T hW hσ (isElliptic_symm hT)
  obtain ⟨hT'1, -, -, hT'i⟩ := (Fact.out : EllipticRangeKernelDecomposition) W' σW' S σ T' Ts' hW' hσ hT'
  obtain ⟨hTs'1, -, -, hTs'i⟩ := (Fact.out : EllipticRangeKernelDecomposition) S σ W' σW' Ts' T' hσ hW' (isElliptic_symm hT')
  obtain ⟨hP, hPi⟩ := (Fact.out : RegularityIndexComp) W' σW' S σ W σW T' T hW' hσ hW hT'1 hT1
  obtain ⟨hPs, hPsi⟩ := (Fact.out : RegularityIndexComp) W σW S σ W' σW' Ts Ts' hW hσ hW' hTs1 hTs'1
  obtain ⟨hA, hQ, hPb⟩ := blockDiagonal_hasEllipticRegularity_and_index_add σW' σY' σL σW σY σM hW' hY' hL hW hY hM hs' hs (T ∘ₗ T') hP
    (by simpa only [LinearMap.comp_assoc] using hB1) (by simpa only [LinearMap.comp_assoc] using hB2)
  obtain ⟨hAs, hQs, hPsb⟩ := blockDiagonal_hasEllipticRegularity_and_index_add σW σY σM σW' σY' σL hW hY hM hW' hY' hL hs hs' (Ts' ∘ₗ Ts) hPs
    (by simpa only [LinearMap.comp_assoc] using hC2) (by simpa only [LinearMap.comp_assoc] using hC1)
  simp only [LinearMap.comp_assoc] at hA hQ hPb hAs hQs hPsb
  have aQ := adjoint_compressedComp hT.overdetermined_elliptic.toHasEllipticEstimate hT'.overdetermined_elliptic.toHasEllipticEstimate hs.isOrderZeroWithAdjoint_right hs'.isOrderZeroWithAdjoint_right
  have aA := adjoint_compressedComp hT.overdetermined_elliptic.toHasEllipticEstimate hT'.overdetermined_elliptic.toHasEllipticEstimate hs.isOrderZeroWithAdjoint_left hs'.isOrderZeroWithAdjoint_left
  obtain ⟨-, fkQ, fcQ, -⟩ := (Fact.out : HypoellipticConsequences) L σL M σM 2 _ hL hM hQ
  obtain ⟨-, fkQs, fcQs, -⟩ := (Fact.out : HypoellipticConsequences) M σM L σL 2 _ hM hL hQs
  obtain ⟨-, -, fcA, -⟩ := (Fact.out : HypoellipticConsequences) Y' σY' Y σY 2 _ hY' hY hA
  obtain ⟨-, -, fcAs, -⟩ := (Fact.out : HypoellipticConsequences) Y σY Y' σY' 2 _ hY hY' hAs
  have iQ := algebraicIndex_le aQ fcQ
  have iQs := algebraicIndex_le (adjoint_symm aQ) fcQs
  have iA := algebraicIndex_le aA fcA
  have iAs := algebraicIndex_le (adjoint_symm aA) fcAs
  refine ⟨hQ, fkQs, ?_⟩
  linarith

instance instFactSecondOrderRegularity
    [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] [Fact HypoellipticLowerOrderPerturbation] [Fact RegularityIndexComp] [Fact RegularityIndexBlockDiagonal]
    [Fact OperatorPathLaws] : Fact EllipticProductBlockIndex := ⟨ellipticProductBlockIndex_holds⟩

end MonopoleEquations
