import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorCoefficients
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace OperatorCoefficientsAlongPath

theorem path_and_isFirstOrder_of_contDiffOn_coeff [Fact ContDiffFamilyDifferentialOperator] [Fact CoordinateScaleDifferentialBounds] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {𝒜 : FiniteAtlas X} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] {κ' : TransitionCocycle 𝒜 W'} (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (P : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (A : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')) (B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W'))
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hB : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hR : ∀ t, IsFirstOrderRepresentedBy (P t) (A t) (B t)) : σ.IsSmoothFirstOrderPath σ' P ∧ ∀ t, IsFirstOrderDiffOp (P t) := by
  have hD : ∀ t, IsFirstOrderDiffOp (P t) := fun t =>
    ⟨A t, B t, fun a => contDiffOn_slice (hA a) t, fun a => contDiffOn_slice (hB a) t, hR t⟩
  exact ⟨fun k => ⟨fun t => ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' (P t) k).1 (hD t),
    ((Fact.out : ContDiffFamilyDifferentialOperator) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' P A B hA hB hR k).1⟩, hD⟩

theorem differentiableAt_smoothSections {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (u.1 a) x :=
  ((u.2.1.1 a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)

end OperatorCoefficientsAlongPath
open OperatorCoefficientsAlongPath

theorem operatorsSmoothAlongPath_holds [Fact ContDiffFamilyDifferentialOperator] [Fact ContDiffFamilyBilinearAndSection] [Fact CoordinateScaleDifferentialBounds] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] :
    OperatorsSmoothAlongPath := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG
  obtain ⟨⟨Lm, hLm⟩, -, -, -, -, -, -, -, ⟨Lmk, hLmk⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨hvX, hvY, hvAd, hvA, hvT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (𝒜.chart a).open_target
  have he : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (𝒟.metric z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.isSmoothFamily_metric
  have hinv : ∀ a t, ∀ x ∈ 𝒜.chartTarget a, ((𝒟.metric t).frame a x).IsInvertible := fun a t => ((𝒟.metric t).frame_isSmoothOn a).isInvertible
  have hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => 𝒟.referencePotential z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a) := 𝒟.contDiffOn_referencePotential
  obtain ⟨hnab, -⟩ := path_and_isFirstOrder_of_contDiffOn_coeff hvA hvT hG.algebraScale_isEquivalent hG.formScale_isEquivalent 𝒮.covDeriv
    (fun t a x => covDerivSymbol ((𝒟.metric t).frame a) x) (fun t a x => connectionCommutator Lm Lmk P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x)
    (fun a => contDiffOn_covDerivSymbol (e := fun t => (𝒟.metric t).frame a) (he a))
    (fun a => contDiffOn_connectionCommutator (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a)
      Lm Lmk P)
    (fun t g a x hx => by rw [hG.covDeriv_apply t g a x hx]; exact fibreAlgebraCovariantDeriv_eq_firstOrderOp Lm hLm Lmk hLmk P _ _ _ x)
  obtain ⟨hPp, hPd⟩ := path_and_isFirstOrder_of_contDiffOn_coeff hvX hvY hG.configScale_isEquivalentToCoordinateNorm hG.equationScale_isEquivalentToCoordinateNorm 𝒮.linearTerm
    (fun t a x => linearizedEquationSymbol P ((𝒟.metric t).frame a) x) (fun t a x => linearizedEquationZerothOrder P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x)
    (fun a => contDiffOn_linearizedEquationSymbol (e := fun t => (𝒟.metric t).frame a) (he a) P)
    (fun a => contDiffOn_linearizedEquationPotentialTerm (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a) P)
    (fun t u a x hx => by
      rw [hG.linearTerm_apply t u a x hx]; exact toLp_deformationOperator_eq_firstOrderOp P (𝒟.coupling t) _ _ _ x (differentiableAt_smoothSections u a x hx))
  obtain ⟨hDp, hDd⟩ := path_and_isFirstOrder_of_contDiffOn_coeff hvX hvAd hG.configScale_isEquivalentToCoordinateNorm hG.infinitesimalScale_isEquivalent 𝒮.sliceBaseOperator
    (fun t a x => gaugeCodiffSymbol ((𝒟.metric t).frame a) x) (fun t a x => gaugeCodiffZerothOrder ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x)
    (fun a => contDiffOn_gaugeCodiffSymbol (e := fun t => (𝒟.metric t).frame a) (he a))
    (fun a => contDiffOn_gaugeCodiffPotentialTerm (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a))
    (fun t u a x hx => by
      rw [hG.sliceBaseOperator_apply t u a x hx]; exact deformationOperator_fst_fst_eq_firstOrderOp P (𝒟.coupling t) _ _ _ x (differentiableAt_smoothSections u a x hx))
  have hf : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (𝒮.constantTerm z.1).1 a z.2) (univ ×ˢ 𝒜.chartTarget a) := by
    intro a
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => selfDualFieldStrength ((𝒟.metric z.1).frame a) (𝒟.referencePotential z.1 a) z.2 - 𝒟.perturbation z.1 a z.2)
        (univ ×ˢ 𝒜.chartTarget a) :=
      (contDiffOn_selfDualFieldStrength (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a) (hinv a) (hA a)).sub
        (𝒟.contDiffOn_perturbation a)
    have h2 := (contDiffOn_const (c := (orthogonalSumProd (ContinuousLinearMap.id ℝ (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
      (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V)))).clm_apply h1
    refine h2.congr fun z hz => ?_
    rw [hG.constantTerm_apply z.1 a z.2 hz.2]; rfl
  refine ⟨hnab, hPp, hDp, ((Fact.out : ContDiffFamilyBilinearAndSection) X 𝒜 _ B.equationCocycle hvY _ B.equationCocycle hvY _ B.equationCocycle hvY 𝒮.equationScale 𝒮.equationScale 𝒮.equationScale
    hG.equationScale_isEquivalentToCoordinateNorm hG.equationScale_isEquivalentToCoordinateNorm hG.equationScale_isEquivalentToCoordinateNorm).2 𝒮.constantTerm hf, fun t => ⟨?_, hPd t, hDd t⟩⟩
  refine ⟨cotangentTensorSingle, fun a x => connectionCommutator Lm Lmk P ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x,
    fun a => contDiffOn_slice (contDiffOn_connectionCommutator (e := fun t => (𝒟.metric t).frame a) (Ap := fun t => 𝒟.referencePotential t a) (hU a) (he a)
      (hinv a) (hA a) Lm Lmk P) t, inner_cotangentTensorSingle_add_swap, fun u a x hx => ?_⟩
  rw [hG.covDeriv_apply t u a x hx]
  exact fibreAlgebraCovariantDeriv_eq_sum_add Lm hLm Lmk hLmk P _ _ _ x

instance instFactOperatorsSmoothAlongPath
    [Fact ContDiffFamilyDifferentialOperator] [Fact ContDiffFamilyBilinearAndSection] [Fact CoordinateScaleDifferentialBounds] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] : Fact OperatorsSmoothAlongPath :=
  ⟨operatorsSmoothAlongPath_holds⟩

end MonopoleEquations
