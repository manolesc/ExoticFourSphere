import MonopoleEquations.WeightedAnalysis.LinearizedOperatorComponents
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations.LinearizedOperatorSplitting
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem exists_flip_continuousLinearMap : ∃ L : (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) →L[ℝ] (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace), ∀ A x v, L A x v = A v x :=
  ⟨(ContinuousLinearMap.flipₗᵢ ℝ FieldSpace FieldSpace EquationSpace).toContinuousLinearEquiv.toContinuousLinearMap, fun A x v => by
    simp⟩

theorem exists_continuousLinearMap_deformationEquationIncl : ∃ L : (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) →L[ℝ] FieldSpace →L[ℝ] FieldSpace →L[ℝ] DeformationTarget,
    ∀ A x v, L A x v = deformationEquationIncl (A x v) :=
  ⟨ContinuousLinearMap.compL ℝ FieldSpace (FieldSpace →L[ℝ] EquationSpace) (FieldSpace →L[ℝ] DeformationTarget)
      (ContinuousLinearMap.compL ℝ FieldSpace EquationSpace DeformationTarget deformationEquationIncl), fun _ _ _ => rfl⟩

theorem exists_continuousLinearMap_deformationGaugeIncl : ∃ L : (FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra) →L[ℝ] FieldSpace →L[ℝ] FieldSpace →L[ℝ] DeformationTarget,
    ∀ A x v, L A x v = deformationGaugeIncl (A x v) :=
  ⟨ContinuousLinearMap.compL ℝ FieldSpace (FieldSpace →L[ℝ] GaugeAlgebra) (FieldSpace →L[ℝ] DeformationTarget)
      (ContinuousLinearMap.compL ℝ FieldSpace GaugeAlgebra DeformationTarget deformationGaugeIncl), fun _ _ _ => rfl⟩

theorem differentiableAt_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ (m s) z := by
  have h1 : ContDiffOn ℝ ∞ (m s) originComplement := h.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (s := originComplement)
    (fun z hz => Set.mk_mem_prod (Set.mem_univ s) hz)
  exact (h1.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_variation [Fact WeightProperties] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) {v : ℂ → FieldSpace} {z : ℂ} (hz : z ∈ originComplement)
    (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (D.variation s v) z := by
  obtain ⟨-, -, -, -, -, -, hMW⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -⟩ := hMW D hD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨L3, hL3⟩, -⟩ := (Fact.out : FieldComponentProperties)
  have e : D.variation s v = fun x => L3 (D.baseConnectionWeight s x, D.fiberConnectionWeight s x, D.spinorWeight s x) (fieldCouplingScale D.sqrtTwiceCoupling (v x)) := by
    funext x; simp only [CouplingPath.variation, CouplingPath.fieldNormalization, ContinuousLinearMap.comp_apply, hL3]
  rw [e]
  have hw : DifferentiableAt ℝ (fun x => L3 (D.baseConnectionWeight s x, D.fiberConnectionWeight s x, D.spinorWeight s x)) z :=
    L3.differentiableAt.comp z ((differentiableAt_of_isWeightFamily hwa s hz).prodMk ((differentiableAt_of_isWeightFamily hwh s hz).prodMk (differentiableAt_of_isWeightFamily hwf s hz)))
  exact hw.clm_apply ((fieldCouplingScale D.sqrtTwiceCoupling).differentiableAt.comp z hv)

theorem exists_split_of_representsMultiplication [Fact FieldComponentProperties] [Fact StandardScaleOperatorBounds] [Fact ScaledDerivBoundedCalculus] (sY : InnerProductScale (rapidEquivariantSubmodule equationNegationSymmetry)) (sM : InnerProductScale (rapidEquivariantSubmodule gaugeNegationSymmetry))
    (sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)) (hY : IsStandardScale sY) (hM : IsStandardScale sM) (hW : IsStandardScale sW) :
    ∃ (qY : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (qM : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry)
      (jY : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (jM : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry), WeightedPuncturedPlane.RepresentsMultiplication qY (fun _ => deformationEquationProj) ∧ WeightedPuncturedPlane.RepresentsMultiplication qM (fun _ => deformationGaugeProj) ∧
      WeightedPuncturedPlane.RepresentsMultiplication jY (fun _ => deformationEquationIncl) ∧ WeightedPuncturedPlane.RepresentsMultiplication jM (fun _ => deformationGaugeIncl) ∧ sW.OrthogonalSplitting sY sM qY qM jY jM := by
  obtain ⟨-, -, -, -, -, hAM, hAY, hsum, hYY, hMM, hYM, hMY, hpM, hpY, hiM, hiY, -⟩ := (Fact.out : FieldComponentProperties)
  have hTC := (Fact.out : ScaledDerivBoundedCalculus)
  have cY : WeightedPuncturedPlane.IsScaledDerivBounded 0 (fun _ : ℂ => deformationEquationProj) := (hTC (DeformationTarget →L[ℝ] EquationSpace) ℝ ℝ).1 deformationEquationProj
  have cM : WeightedPuncturedPlane.IsScaledDerivBounded 0 (fun _ : ℂ => deformationGaugeProj) := (hTC (DeformationTarget →L[ℝ] GaugeAlgebra) ℝ ℝ).1 deformationGaugeProj
  have ciY : WeightedPuncturedPlane.IsScaledDerivBounded 0 (fun _ : ℂ => deformationEquationIncl) := (hTC (EquationSpace →L[ℝ] DeformationTarget) ℝ ℝ).1 deformationEquationIncl
  have ciM : WeightedPuncturedPlane.IsScaledDerivBounded 0 (fun _ : ℂ => deformationGaugeIncl) := (hTC (GaugeAlgebra →L[ℝ] DeformationTarget) ℝ ℝ).1 deformationGaugeIncl
  obtain ⟨extW, -, rWY, -, -, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hW EquationSpace equationNegationSymmetry sY hY
  obtain ⟨-, -, rWM, -, -, -, -, -⟩ := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hW GaugeAlgebra gaugeNegationSymmetry sM hM
  obtain ⟨extY, -, rYW, -, -, -, oYW, -⟩ := (Fact.out : StandardScaleOperatorBounds) EquationSpace equationNegationSymmetry sY hY DeformationTarget deformationNegationSymmetry sW hW
  obtain ⟨extM, -, rMW, -, -, -, oMW, -⟩ := (Fact.out : StandardScaleOperatorBounds) GaugeAlgebra gaugeNegationSymmetry sM hM DeformationTarget deformationNegationSymmetry sW hW
  obtain ⟨qY, hqY⟩ := rWY 0 (fun _ => deformationEquationProj) cY (fun _ _ => hpY)
  obtain ⟨qM, hqM⟩ := rWM 0 (fun _ => deformationGaugeProj) cM (fun _ _ => hpM)
  obtain ⟨jY, hjY⟩ := rYW 0 (fun _ => deformationEquationIncl) ciY (fun _ _ => hiY.symm)
  obtain ⟨jM, hjM⟩ := rMW 0 (fun _ => deformationGaugeIncl) ciM (fun _ _ => hiM.symm)
  refine ⟨qY, qM, jY, jM, hqY, hqM, hjY, hjM, ⟨oYW jY qY _ _ hjY hqY ciY cY (fun _ _ => hAY),
    oMW jM qM _ _ hjM hqM ciM cM (fun _ _ => hAM), fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩⟩
  · apply extW; intro z hz
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [hjY _ z hz, hjM _ z hz, hqY _ z hz, hqM _ z hz]
    simpa using congrArg (fun L : DeformationTarget →L[ℝ] DeformationTarget => L (u.1 z)) hsum
  · apply extY; intro z hz
    rw [hqY _ z hz, hjY _ z hz]
    simpa using congrArg (fun L : EquationSpace →L[ℝ] EquationSpace => L (u.1 z)) hYY
  · apply extM; intro z hz
    rw [hqM _ z hz, hjM _ z hz]
    simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] GaugeAlgebra => L (u.1 z)) hMM
  · apply extY; intro z hz
    rw [hqY _ z hz, hjM _ z hz]
    simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] EquationSpace => L (u.1 z)) hYM
  · apply extM; intro z hz
    rw [hqM _ z hz, hjY _ z hz]
    simpa using congrArg (fun L : EquationSpace →L[ℝ] GaugeAlgebra => L (u.1 z)) hMY

set_option maxHeartbeats 1600000 in
theorem isRapidlyDecaying_slowWeight_inv_smul (hTC : ScaledDerivBoundedCalculus) (βQ : ℝ → ℂ → FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) (βE : ℝ → ℂ → FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra)
    (tQ : IsScaledDerivBoundedFamily 0 βQ) (tE : IsScaledDerivBoundedFamily 0 βE) (s : ℝ) (u : ℂ → FieldSpace) (hu : IsRapidlyDecaying u)
    (LF : (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) →L[ℝ] (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace))
    (LY : (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) →L[ℝ] FieldSpace →L[ℝ] FieldSpace →L[ℝ] DeformationTarget)
    (LE : (FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra) →L[ℝ] FieldSpace →L[ℝ] FieldSpace →L[ℝ] DeformationTarget) :
    IsRapidlyDecaying (fun z => (slowWeight z)⁻¹ • (LY (βQ s z) (u z) + LY (LF (βQ s z)) (u z) + LE (βE s z) (u z))) := by
  intro p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hQF, -⟩ := hTC (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) ℝ ℝ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := hTC (FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra) ℝ ℝ
  obtain ⟨-, -, -, -, hlin, -⟩ := hTC (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) ℝ
  obtain ⟨-, -, -, -, -, hbQ, -⟩ := hTC (FieldSpace →L[ℝ] FieldSpace →L[ℝ] EquationSpace) FieldSpace (FieldSpace →L[ℝ] DeformationTarget)
  obtain ⟨-, -, -, -, -, hbE, -⟩ := hTC (FieldSpace →L[ℝ] FieldSpace →L[ℝ] GaugeAlgebra) FieldSpace (FieldSpace →L[ℝ] DeformationTarget)
  obtain ⟨-, -, heqon, hfun, -⟩ := hTC (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ
  have tQs : WeightedPuncturedPlane.IsScaledDerivBounded 0 (βQ s) := (hQF 0 βQ tQ).1 s
  have tEs : WeightedPuncturedPlane.IsScaledDerivBounded 0 (βE s) := (hEF 0 βE tE).1 s
  have tFs : WeightedPuncturedPlane.IsScaledDerivBounded 0 (fun z => LF (βQ s z)) := hlin LF 0 (βQ s) tQs
  have hu1 : WeightedPuncturedPlane.IsScaledDerivBounded (p + 1) u := hu (p + 1)
  have a1 := hbQ LY 0 (p + 1) (βQ s) u tQs hu1
  have a2 := hbQ LY 0 (p + 1) (fun z => LF (βQ s z)) u tFs hu1
  have a3 := hbE LE 0 (p + 1) (βE s) u tEs hu1
  have hF : WeightedPuncturedPlane.IsScaledDerivBounded (0 + (p + 1)) (fun z => LY (βQ s z) (u z) + LY (LF (βQ s z)) (u z) + LE (βE s z) (u z)) :=
    (a1.add a2).add a3
  have h4 := (hfun _ _ hF).2.2.2.1 (-1)
  have h5 := heqon _ _ (fun z => (slowWeight z)⁻¹ • (LY (βQ s z) (u z) + LY (LF (βQ s z)) (u z) + LE (βE s z) (u z)))
    h4 (fun z _ => by simp only [Real.rpow_neg_one])
  have e : (-1 : ℝ) + (0 + (p + 1)) = p := by ring
  rwa [e] at h5

set_option maxHeartbeats 1600000 in
theorem exists_rapidlyDecaying_coefficient_correction [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact NormalisedOperatorAtReference] [Fact QuadraticTermForm] [Fact RealizationFieldEquationFormulas] [Fact FieldComponentProperties]
    [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮)
    (jY : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (jM : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hjY : WeightedPuncturedPlane.RepresentsMultiplication jY (fun _ => deformationEquationIncl))
    (hjM : WeightedPuncturedPlane.RepresentsMultiplication jM (fun _ => deformationGaugeIncl)) (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) :
    ∃ K : ℂ → FieldSpace →L[ℝ] DeformationTarget, IsRapidlyDecaying K ∧ (∀ z ∈ originComplement, K z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L K (-z)) ∧
    WeightedPuncturedPlane.RepresentsFirstOrderOperator (jY ∘ₗ 𝒮.equationDeriv s u + jM ∘ₗ 𝒮.gaugeFixing s u) symbol (fun z => D.modelCoefficient s z + K z) ∧ (u = 0 → K = 0) ∧
    ∀ v : ℂ → FieldSpace, ∀ z ∈ originComplement, DifferentiableAt ℝ v z →
      D.normalizedDeformationOperator s (D.configuration s u.1) v z = slowWeight z • firstOrderOperator symbol (fun z => D.modelCoefficient s z + K z) v z := by
  have hTC := (Fact.out : ScaledDerivBoundedCalculus)
  obtain ⟨-, -, hG3, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hiM, hiY, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨βQ, βE, tQ, tE, -, hQ⟩ := (Fact.out : QuadraticTermForm) D hD
  obtain ⟨LF, hLF⟩ := exists_flip_continuousLinearMap
  obtain ⟨LY, hLY⟩ := exists_continuousLinearMap_deformationEquationIncl
  obtain ⟨LE, hLE⟩ := exists_continuousLinearMap_deformationGaugeIncl
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → FieldSpace →L[ℝ] DeformationTarget,
      F = fun z => LY (βQ s z) (u.1 z) + LY (LF (βQ s z)) (u.1 z) + LE (βE s z) (u.1 z) := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℂ → FieldSpace →L[ℝ] DeformationTarget, K = fun z => (slowWeight z)⁻¹ • F z := ⟨_, rfl⟩
  have hK : ∀ z v, K z v = (slowWeight z)⁻¹ • (deformationEquationIncl (βQ s z (u.1 z) v) + deformationEquationIncl (βQ s z v (u.1 z)) + deformationGaugeIncl (βE s z (u.1 z) v)) := by
    intro z v
    simp only [hKdef, hFdef, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, hLY, hLF, hLE]
  have hρ : ∀ z, slowWeight z ≠ 0 := fun z => (lt_of_lt_of_le one_pos (hG3 z).2.2.1).ne'
  have hlast : ∀ v : ℂ → FieldSpace, ∀ z ∈ originComplement, DifferentiableAt ℝ v z →
      D.normalizedDeformationOperator s (D.configuration s u.1) v z = slowWeight z • firstOrderOperator symbol (fun z => D.modelCoefficient s z + K z) v z := by
    intro v z hz hv
    obtain ⟨-, -, -, -, -, hmz, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
    obtain ⟨-, -, -, -, -, -, hMW⟩ := (Fact.out : WeightProperties)
    obtain ⟨-, -, -, hτ, -⟩ := hMW D hD
    have hm : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := (hmz (D.path.tauAt s) (hτ s).1).1
    have hLFt := (Fact.out : LinearizationCoordFormulas)
    obtain ⟨hc0, -⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s 0
    obtain ⟨-, hvu, -⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
    have ec : D.configuration s (0 : rapidEquivariantSubmodule fieldNegationSymmetry).1 = D.referenceConfigurationAt s := by
      funext x; simp [CouplingPath.configuration, CouplingPath.variation]
    rw [ec] at hc0
    have hcd : DifferentiableAt ℝ (D.referenceConfigurationAt s) z :=
      (hc0.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
    have hud : DifferentiableAt ℝ (D.variation s u.1) z :=
      (hvu.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
    have hvd : DifferentiableAt ℝ (D.variation s v) z := differentiableAt_variation D hD s hz hv
    have eT := (Fact.out : NormalisedOperatorAtReference) D hD s v z hz hv
    have eL : firstOrderOperator symbol (fun z => D.modelCoefficient s z + K z) v z = firstOrderOperator symbol (D.modelCoefficient s) v z + K z (v z) := by
      simp only [firstOrderOperator, ContinuousLinearMap.add_apply]; abel
    rw [eL, smul_add, ← eT, hK, smul_smul, mul_inv_cancel₀ (hρ z), one_smul]
    obtain ⟨hQz, -⟩ := hQ s z hz
    obtain ⟨e1, e2, -, -⟩ := hQz (u.1 z) (v z)
    obtain ⟨e3, -, -, -⟩ := hQz (v z) (u.1 z)
    rw [e1, e2, e3]
    simp only [CouplingPath.normalizedDeformationOperator, CouplingPath.configuration]
    rw [gaugeFixingCondition_add_base hLFt hm D.couplings (D.referenceConfigurationAt s) (D.variation s u.1) (D.variation s v) hz hcd hud hvd,
      linearizedEquations_add_base hLFt hm D.couplings (D.referenceConfigurationAt s) (D.variation s u.1) (D.variation s v) hz hcd hud hvd]
    simp only [CouplingPath.variation, CouplingPath.gaugeFixingQuadratic, map_add, map_sub, map_neg]
    abel
  refine ⟨K, ?_, ?_, ?_, ?_, hlast⟩
  · rw [hKdef, hFdef]
    exact isRapidlyDecaying_slowWeight_inv_smul hTC βQ βE tQ tE s u.1 u.2.1 LF LY LE
  · intro z hz
    ext v
    simp only [ContinuousLinearMap.comp_apply, hK]
    have hu : u.1 z = fieldNegationSymmetry (u.1 (-z)) := u.2.2.2 z
    obtain ⟨hQz, -⟩ := hQ s z hz
    obtain ⟨-, -, q1, q2⟩ := hQz (u.1 (-z)) v
    obtain ⟨-, -, q3, -⟩ := hQz v (u.1 (-z))
    have hiY' : ∀ y, deformationNegationSymmetry (deformationEquationIncl y) = deformationEquationIncl (equationNegationSymmetry y) := fun y => by
      simpa using congrArg (fun L : EquationSpace →L[ℝ] DeformationTarget => L y) hiY
    have hiM' : ∀ y, deformationNegationSymmetry (deformationGaugeIncl y) = deformationGaugeIncl (gaugeNegationSymmetry y) := fun y => by
      simpa using congrArg (fun L : GaugeAlgebra →L[ℝ] DeformationTarget => L y) hiM
    rw [hu, q1, q2, q3, (hG3 z).2.2.2.2.2.1]
    simp only [map_smul, map_add, hiY', hiM']
  · intro v z hz
    obtain ⟨-, -, -, hz'⟩ := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
    obtain ⟨-, -, -, -, -, hDF, -⟩ := hz' z hz
    have hvd : DifferentiableAt ℝ v.1 z :=
      ((v.2.1 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
    rw [← hlast v.1 z hz hvd]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add, Pi.add_apply]
    rw [hjY _ z hz, hjM _ z hz, (hDF v).1, (hDF v).2, CouplingPath.normalizedDeformationOperator]
    exact add_comm _ _
  · intro h
    subst h
    funext z
    ext v
    rw [hK]
    simp

end MonopoleEquations.LinearizedOperatorSplitting

namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem deformationTargetSplitting_holds [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact NormalisedOperatorAtReference] [Fact QuadraticTermForm] [Fact RealizationFieldEquationFormulas]
    [Fact FieldComponentProperties] [Fact StandardScaleOperatorBounds] [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] : DeformationTargetSplitting := by
  intro D hD 𝒮 hM sW hW
  obtain ⟨qY, qM, jY, jM, h1, h2, h3, h4, hsp⟩ :=
    LinearizedOperatorSplitting.exists_split_of_representsMultiplication 𝒮.equationScale 𝒮.sliceScale sW hM.equationScale_isStandard hM.sliceScale_isStandard hW
  have hR := (Fact.out : StandardScaleCompactInjective) DeformationTarget deformationNegationSymmetry sW hW
  have hC := (Fact.out : StandardScaleComplete) DeformationTarget deformationNegationSymmetry sW hW
  exact ⟨qY, qM, jY, jM, h1, h2, h3, h4, ⟨hR.1, hR.2, hC⟩, hsp,
    fun s u => LinearizedOperatorSplitting.exists_rapidlyDecaying_coefficient_correction D hD 𝒮 hM jY jM h3 h4 s u⟩

instance instFactDeformationTargetSplitting
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact NormalisedOperatorAtReference] [Fact QuadraticTermForm] [Fact RealizationFieldEquationFormulas]
    [Fact FieldComponentProperties] [Fact StandardScaleOperatorBounds] [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] : Fact DeformationTargetSplitting :=
  ⟨deformationTargetSplitting_holds⟩

end MonopoleEquations
