import MonopoleEquations.BundlePairOrientation.StandardCocycleMatrixEntries
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace StandardCoordinateCocycle

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {P : QuaternionicRepresentation r s (QuaternionInnerProductSpace ι)}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem conjugate_comp_linearIsometryEquivCLM (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (l : W →L[ℝ] W) :
    (linearIsometryEquivCLM e ∘L l ∘L linearIsometryEquivCLM e.symm) ∘L linearIsometryEquivCLM e = linearIsometryEquivCLM e ∘L l := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, linearIsometryEquivCLM_apply, LinearIsometryEquiv.symm_apply_apply]

theorem cocycleConj_single_apply (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (κ : TransitionCocycle 𝒜 W) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (i j : ι) :
    cocycleConj e κ a b x (EuclideanSpace.single j 1) i = coordinateMatrixEntry e (κ a b x) j i := by
  rw [cocycleConj_apply]; rfl

theorem isRealMatrixTwist_of_groupAction_eq (B : LiftedPrincipalBundle P 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (l : W →L[ℝ] W) (c : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι) (hc : QuaternionInnerProductSpace.rightMatrixAction (fun i j => ((coordinateMatrixEntry e l j i : ℝ) : ℍ)) = c)
    (hact : ∀ a b, ∀ x ∈ 𝒜.overlap a b, P.groupAction (B.liftedTransition a b x).2.2 =
      QuaternionInnerProductSpace.rightMatrixAction (fun i j => coordinateMatrixEntry e (κ a b x) j i • star (B.liftedTransition a b x).1)) :
    B.IsRealMatrixTwist κ l c := by
  refine ⟨cocycleConj e κ, linearIsometryEquivCLM e, linearIsometryEquivCLM e ∘L l ∘L linearIsometryEquivCLM e.symm, isOrthogonalCocycle_cocycleConj e hκ, hκ, isBundleIsomorphism_cocycleConj e κ, ?_, ?_, ?_⟩
  · exact conjugate_comp_linearIsometryEquivCLM e l
  · rw [realMatrixAction_conj_eq_rightMatrixAction]; exact hc.symm
  · intro a b x hx v i
    rw [hact a b x hx]
    exact rightMatrixAction_eq_realMatrixAction_mul_star _ _ _ (fun i j => by rw [cocycleConj_single_apply]) v i
end

theorem doubletMatrix_one_eq_matrixEntry (p : ℍ) (i j : Fin 2) : doubletMatrix p 1 i j = coordinateMatrixEntry realPairIsometry (orthogonalSumMap 1 1) j i • star p := by
  rw [orthogonalSumMap_one, matrixEntry_one]
  simp [doubletMatrix, complexMulMatrix_one]

theorem rightMatrixAction_matrixEntry_eq_bifundamentalSumConj {κ : Type} [Fintype κ] [DecidableEq κ] {W₂ : Type} [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] (e₂ : W₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    QuaternionInnerProductSpace.rightMatrixAction (fun i j => ((coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv selfDualPairIsometry e₂) (orthogonalSumMap (orthogonalSumMap 1 (-1)) 1) j i : ℝ) : ℍ)) = bifundamentalSumConj := by
  show _ = QuaternionInnerProductSpace.rightMatrixAction _
  congr 1
  funext i j
  refine (blockDiagonal_eq_coe_matrixEntry selfDualPairIsometry e₂ _ _ _ _ (fun i j => bifundamentalConjSign_eq_matrixEntry i j) (fun i j => ?_) i j).symm
  rw [matrixEntry_one]
  split_ifs <;> simp

end StandardCoordinateCocycle

open StandardCoordinateCocycle in
theorem positiveSpinBundlesRealMatrixTwist [Fact BundlePairAxioms] [Fact HasSmoothSectionCalculus] : PositiveSpinBundlesRealMatrixTwist := by
  intro X _ _ _ _ _ _ _ 𝒜
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B M h0 ht
    have hV := ((@Fact.out BundlePairAxioms _) X 𝒜 2 1 (QuaternionInnerProductSpace BifundamentalIndex) bifundamentalRep B M (@Fact.out BifundamentalRepIsQuaternionicUnitary _)).2.2.2.1 1
    have hA := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualAdjointCocycle 1) (B.selfDualAdjointCocycle 1)
    refine isRealMatrixTwist_of_groupAction_eq B (hA.orthogonalSum_isOrthogonalCocycle hV.2 hV.2) selfDualPairIsometry _ _ ?_ ?_
    · show _ = QuaternionInnerProductSpace.rightMatrixAction bifundamentalConjSign
      congr 1
      funext i j
      exact (bifundamentalConjSign_eq_matrixEntry i j).symm
    · intro a b x hx
      show QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix _ _ _) = _
      rw [h0 a b x hx, ht a b x hx]
      congr 1
      funext i j
      exact bifundamentalMatrix_one_eq_matrixEntry_smul_star _ _ i j
  · intro B M h0 ht
    have hV := ((@Fact.out BundlePairAxioms _) X 𝒜 2 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) bifundamentalDoubletFirstRep B M (@Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _)).2.2.2.1 1
    have hA := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualAdjointCocycle 1) (B.selfDualAdjointCocycle 1)
    have hT := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
    have hS := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)) ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (TransitionCocycle.trivial 𝒜 ℝ))
    refine isRealMatrixTwist_of_groupAction_eq B (hS.orthogonalSum_isOrthogonalCocycle (hA.orthogonalSum_isOrthogonalCocycle hV.2 hV.2) (hT.orthogonalSum_isOrthogonalCocycle hT.trivial_isOrthogonalCocycle hT.trivial_isOrthogonalCocycle)) (orthogonalSumLinearIsometryEquiv selfDualPairIsometry realPairIsometry) _ _
      (rightMatrixAction_matrixEntry_eq_bifundamentalSumConj realPairIsometry) ?_
    intro a b x hx
    show QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix _ _ _) (doubletMatrix _ _)) = _
    rw [h0 a b x hx, ht a b x hx]
    congr 1
    funext i j
    refine blockDiagonal_eq_matrixEntry_smul_star selfDualPairIsometry realPairIsometry _ _ _ _ (B.liftedTransition a b x).1 (fun i j => ?_) (fun i j => ?_) i j
    · exact bifundamentalMatrix_one_eq_matrixEntry_smul_star _ _ i j
    · exact doubletMatrix_one_eq_matrixEntry _ i j
  · intro B M h0 h1 ht
    have hV := ((@Fact.out BundlePairAxioms _) X 𝒜 2 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) bifundamentalDoubletSecondRep B M (@Fact.out BifundamentalDoubletSecondRepIsQuaternionicUnitary _)).2.2.2.1 1
    have hA := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualAdjointCocycle 1) (B.selfDualAdjointCocycle 1)
    have hT := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
    have hS := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)) ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (TransitionCocycle.trivial 𝒜 ℝ))
    refine isRealMatrixTwist_of_groupAction_eq B (hS.orthogonalSum_isOrthogonalCocycle (hA.orthogonalSum_isOrthogonalCocycle hV.2 hV.2) (hT.orthogonalSum_isOrthogonalCocycle hT.trivial_isOrthogonalCocycle hT.trivial_isOrthogonalCocycle)) (orthogonalSumLinearIsometryEquiv selfDualPairIsometry realPairIsometry) _ _
      (rightMatrixAction_matrixEntry_eq_bifundamentalSumConj realPairIsometry) ?_
    intro a b x hx
    show QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix _ _ _) (doubletMatrix _ _)) = _
    rw [h0 a b x hx, ht a b x hx]
    congr 1
    funext i j
    refine blockDiagonal_eq_matrixEntry_smul_star selfDualPairIsometry realPairIsometry _ _ _ _ (B.liftedTransition a b x).1 (fun i j => ?_) (fun i j => ?_) i j
    · exact bifundamentalMatrix_one_eq_matrixEntry_smul_star _ _ i j
    · rw [h1 a b x hx]; exact doubletMatrix_one_eq_matrixEntry _ i j
  · intro B M h0 h1 h2 ht
    have hV := ((@Fact.out BundlePairAxioms _) X 𝒜 3 1 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) bifundamentalTrifundamentalRep B M (@Fact.out BifundamentalTrifundamentalRepIsQuaternionicUnitary _)).2.2.2.1 1
    have hA := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.selfDualAdjointCocycle 1) (B.selfDualAdjointCocycle 1)
    have hS := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((B.selfDualAdjointCocycle 1).orthogonalSum (B.selfDualAdjointCocycle 1)) (B.quaternionConjugationCocycle 1)
    refine isRealMatrixTwist_of_groupAction_eq B (hS.orthogonalSum_isOrthogonalCocycle (hA.orthogonalSum_isOrthogonalCocycle hV.2 hV.2) hV.1.1) (orthogonalSumLinearIsometryEquiv selfDualPairIsometry quaternionIsometry) _ _ (rightMatrixAction_matrixEntry_eq_bifundamentalSumConj quaternionIsometry) ?_
    intro a b x hx
    show QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix _ _ _) (trifundamentalHalfMatrix _ _ _)) = _
    rw [h0 a b x hx, ht a b x hx]
    congr 1
    funext i j
    refine blockDiagonal_eq_matrixEntry_smul_star selfDualPairIsometry quaternionIsometry _ _ _ _ (B.liftedTransition a b x).1 (fun i j => ?_) (fun m n => ?_) i j
    · exact bifundamentalMatrix_one_eq_matrixEntry_smul_star _ _ i j
    · rw [show coordinateMatrixEntry quaternionIsometry (B.quaternionConjugationCocycle 1 a b x) n m = leftRightMulMatrix ((B.liftedTransition a b x).2.2.1 1) ((B.liftedTransition a b x).2.2.1 1) m n from
        matrixEntry_quaternionIsometry_mulLeftRight _ m n, h1 a b x hx, h2 a b x hx]
      rfl
  · intro B M h0 h1 h2
    have hV := ((@Fact.out BundlePairAxioms _) X 𝒜 3 0 (QuaternionInnerProductSpace (Fin 4)) trifundamentalRep B M (@Fact.out TrifundamentalRepValidAndMomentNormSq _).1).2.2.2.1 1
    refine isRealMatrixTwist_of_groupAction_eq B hV.1.1 quaternionIsometry _ _ ?_ ?_
    · simp only [matrixEntry_one]
      exact rightMatrixAction_identityMatrix
    · intro a b x hx
      show QuaternionInnerProductSpace.rightMatrixAction (trifundamentalHalfMatrix _ _ _) = _
      congr 1
      funext m n
      rw [show coordinateMatrixEntry quaternionIsometry (B.quaternionConjugationCocycle 1 a b x) n m = leftRightMulMatrix ((B.liftedTransition a b x).2.2.1 1) ((B.liftedTransition a b x).2.2.1 1) m n from
        matrixEntry_quaternionIsometry_mulLeftRight _ m n, h0 a b x hx, h1 a b x hx, h2 a b x hx]
      rfl

instance instFactCanonicalOfBundlePairAxioms [Fact BundlePairAxioms] [Fact HasSmoothSectionCalculus] : Fact PositiveSpinBundlesRealMatrixTwist := ⟨positiveSpinBundlesRealMatrixTwist⟩

end MonopoleEquations
