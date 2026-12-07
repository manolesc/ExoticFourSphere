import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace GoodStandardScale
theorem good_of_isStandardScale [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {σ : W →L[ℝ] W} {s : InnerProductScale (rapidEquivariantSubmodule σ)}
    (h : IsStandardScale s) : s.IsAdmissible := by
  have h1 := (Fact.out : StandardScaleCompactInjective) W σ s h
  have h2 := (Fact.out : StandardScaleComplete) W σ s h
  exact ⟨h1.1, h1.2, h2⟩
end GoodStandardScale

open GoodStandardScale in
theorem realizationScalesGood_holds [Fact AlgebraOperationsBounded] [Fact ActionOperationsBounded] [Fact OperatorsSmoothInParameter] [Fact RealizationAlgebraicIdentities] [Fact PlanarGaugeEquivariance] [Fact CovariantDerivEllipticRegularity]
    [Fact GaugeNormBound] [Fact GaugeGroupExponentialChart] [Fact IsEllipticEverywhere] [Fact IsOrientedEverywhere] [Fact SecondOrderGaugeIndexZero] [Fact InfinitesimalActionIrreducible] [Fact StandardScaleCompactInjective]
    [Fact StandardScaleComplete] : BaseRegularity := by
  intro D hD 𝒮 hM
  obtain ⟨gA, gL, bmul, bρL, bstar, bj, bjl⟩ := (Fact.out : AlgebraOperationsBounded) D hD 𝒮 hM
  obtain ⟨bρX, bρY, bρM, bb, br, bl⟩ := (Fact.out : ActionOperationsBounded) D hD 𝒮 hM
  obtain ⟨hQ, hE, pnab, pP, pD, pf⟩ := (Fact.out : OperatorsSmoothInParameter) D hD 𝒮 hM
  obtain ⟨-, -, jl_j, assoc, one_mul, ρ_one, ρ_mul, ρM_one, ρM_mul, nab_one, one_mem, mul_mem, star_mem, -⟩ :=
    (Fact.out : RealizationAlgebraicIdentities) D hD 𝒮 hM
  obtain ⟨act_mul, eqF, eqδ, eqd, nab_eq⟩ := (Fact.out : PlanarGaugeEquivariance) D hD 𝒮 hM
  obtain ⟨nab_est, nab_reg⟩ := (Fact.out : CovariantDerivEllipticRegularity) D hD 𝒮 hM
  have hexp := (Fact.out : GaugeGroupExponentialChart) D hD 𝒮 hM
  obtain ⟨lapk, irr⟩ := (Fact.out : InfinitesimalActionIrreducible) D hD 𝒮 hM
  exact
    { valid :=
        { configScale_isAdmissible := good_of_isStandardScale hM.configScale_isStandard
          equationScale_isAdmissible := good_of_isStandardScale hM.equationScale_isStandard
          infinitesimalScale_isAdmissible := gL
          sliceScale_isAdmissible := good_of_isStandardScale hM.sliceScale_isStandard
          algebraScale_isAdmissible := gA
          formScale_isAdmissible := good_of_isStandardScale hM.formScale_isStandard
          mul_isTameBilinear := bmul
          configAction_isTameBilinear := bρX
          equationAction_isTameBilinear := bρY
          infinitesimalGaugeAction_isTameBilinear := bρL
          gaugeFixingAction_isTameBilinear := bρM
          inhomogeneousTerm_isTameBilinear := bb
          configRightMul_isTameBilinear := br
          configLeftMul_isTameBilinear := bl
          equationQuadratic_isTameBilinear := hQ.1
          contDiff_bilinearExtension_equationQuadratic := hQ.2
          gaugeFixingQuadratic_isTameBilinear := hE.1
          contDiff_gaugeFixingQuadratic := hE.2
          isBoundedLinear_star := bstar
          isBoundedLinear_ofInfinitesimalGauge := bj
          isBoundedLinear_toInfinitesimalGauge := bjl
          isSmoothFirstOrderPath_covariantDeriv := pnab
          isSmoothFirstOrderPath_equationLinear := pP
          isSmoothFirstOrderPath_gaugeFixingLinear := pD
          contDiff_equationConst := pf
          toInfinitesimalGauge_ofInfinitesimalGauge := jl_j
          mul_assoc := assoc
          one_mul_and_mul_one := one_mul
          action_one := ρ_one
          action_mul := ρ_mul
          gaugeFixingAction_one := ρM_one
          gaugeFixingAction_mul := ρM_mul
          covariantDeriv_one := nab_one
          one_mem_gaugeGroup := one_mem
          mul_mem_gaugeGroup := mul_mem
          star_mem_gaugeGroup_and_mul_star := star_mem
          gaugeAct_mul := act_mul
          equation_gaugeAct := eqF
          gaugeFixing_gaugeAct := eqδ
          infinitesimalAction_gaugeAct := eqd
          covariantDeriv_eq_sub := nab_eq
          levelNorm_succ_le_covariantDeriv := nab_est
          covariantDeriv_elliptic_regularity := nab_reg
          exists_bound_gaugeAct := (Fact.out : GaugeNormBound) D hD 𝒮 hM
          mem_gaugeGroup_of_mem_closure := fun m hm => (hexp m hm).1
          expCompletedLevel_mem := fun m hm => (hexp m hm).2.1
          mem_range_of_expCompletedLevel_mem := fun m hm => (hexp m hm).2.2 }
      isEllipticAt := (Fact.out : IsEllipticEverywhere) D hD 𝒮 hM
      isComplexOrientableAt := (Fact.out : IsOrientedEverywhere) D hD 𝒮 hM
      gaugeFixing_comp_infinitesimalAction_zero_index_zero := (Fact.out : SecondOrderGaugeIndexZero) D hD 𝒮 hM
      infinitesimalAction_eq_zero_of_gaugeFixing_eq_zero := lapk
      isIrreducible := irr }

instance instFactLinearizedModelProperties
    [Fact AlgebraOperationsBounded] [Fact ActionOperationsBounded] [Fact OperatorsSmoothInParameter] [Fact RealizationAlgebraicIdentities] [Fact PlanarGaugeEquivariance] [Fact CovariantDerivEllipticRegularity]
    [Fact GaugeNormBound] [Fact GaugeGroupExponentialChart] [Fact IsEllipticEverywhere] [Fact IsOrientedEverywhere] [Fact SecondOrderGaugeIndexZero] [Fact InfinitesimalActionIrreducible] [Fact StandardScaleCompactInjective]
    [Fact StandardScaleComplete] : Fact BaseRegularity := ⟨realizationScalesGood_holds⟩
end MonopoleEquations
