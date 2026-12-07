import MonopoleEquations.WeightedAnalysis.WeightedPairingScales
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPairingAdjoint
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable [Fact ScaledDerivBoundedCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
theorem isScaledDerivBounded_of_eqOn {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g hf h
theorem isScaledDerivBounded_mono {p q : ℝ} {f : ℂ → A} (h : p ≤ q) (hf : IsScaledDerivBounded p f) : IsScaledDerivBounded q f :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.1 p q f h hf
theorem isScaledDerivBounded_bilin (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) :
    IsScaledDerivBounded (p + q) (fun z => L (f z) (g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
end

theorem isScaledDerivBounded_mul [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {f g : ℂ → ℝ} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) :
    IsScaledDerivBounded (p + q) (fun z => f z * g z) :=
  isScaledDerivBounded_of_eqOn (isScaledDerivBounded_bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg) fun z _ => by simp

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)

theorem aestronglyMeasurable_of_continuousOn_puncturedPlane {E : Type} [NormedAddCommGroup E] {g : ℂ → E} (hg : ContinuousOn g originComplement) :
    AEStronglyMeasurable g volume := by
  have := hg.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_puncturedPlane] at this

theorem weightedNormIntegrand_zero_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (h : ℂ → A) (z : ℂ) :
    weightedNormIntegrand 0 0 h z = ‖h z‖ ^ 2 / lengthScale z ^ 2 := by
  simp [weightedNormIntegrand, scaledJetNormSq]

theorem configuration_zero (D : CouplingPath) (s : ℝ) : D.configuration s (0 : rapidEquivariantSubmodule fieldNegationSymmetry).1 = D.referenceConfigurationAt s := by
  funext z; simp [CouplingPath.configuration, CouplingPath.variation]

theorem integrable_inner_div_lengthScale_sq [Fact ScaledDerivBoundedCalculus] [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {f g : ℂ → A} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) : Integrable (fun z => ⟪f z, g z⟫ / lengthScale z ^ 2) := by
  have hG := (Fact.out : ScaleFunctionsProperties)
  have hlw : IsWeight lengthScale := hG.2.2.2.2.2.1
  have hif : Integrable (weightedNormIntegrand 0 0 f) :=
    (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 (-2) f (hf (-2))).2.2.2.2 0 0 (by norm_num)
  have hig : Integrable (weightedNormIntegrand 0 0 g) :=
    (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 (-2) g (hg (-2))).2.2.2.2 0 0 (by norm_num)
  have hc : ContinuousOn (fun z => ⟪f z, g z⟫ / lengthScale z ^ 2) originComplement :=
    ((hf 0).contDiffOn.continuousOn.inner (hg 0).contDiffOn.continuousOn).div (hlw.contDiffOn.continuousOn.pow 2)
      fun z _ => (pow_pos (hG.2.2.1 z).1 2).ne'
  refine (hif.add hig).mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane hc) (ae_of_all _ fun z => ?_)
  have hl := (hG.2.2.1 z).1
  simp only [Pi.add_apply, weightedNormIntegrand_zero_zero, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hl 2)]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hl 2).le
  have h1 := abs_real_inner_le_norm (f z) (g z)
  nlinarith [sq_nonneg (‖f z‖ - ‖g z‖), norm_nonneg (f z), norm_nonneg (g z)]

theorem isScaledDerivBounded_boundaryWeight [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) :
    IsScaledDerivBounded 0 (fun z => (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z * (slowWeight z)⁻¹ * doubledLengthScale z ^ (1 / 5 : ℝ)) := by
  obtain ⟨-, wmul, wrpow, winv, wtame, -, -, -, -, -, -, -, -, wF, -, -⟩ := (Fact.out : WeightClassProperties)
  obtain ⟨hl1w, hW1w, -, -, -, hzz, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hWF, -, -⟩ := hMD D hD
  have hG := (Fact.out : ScaleFunctionsProperties)
  have hρw : IsWeight slowWeight := hG.2.2.2.2.2.2.1
  have hWw : IsWeight ((D.warpedMetricAt s).fiberWarpProduct) := wF _ hWF s
  have h1 : IsWeight (fun z => (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z * (slowWeight z)⁻¹ * doubledLengthScale z ^ (1 / 5 : ℝ)) := by
    have := wmul _ _ (wmul _ _ (wmul _ _ hWw (winv _ hW1w)) (winv _ hρw)) (wrpow _ (1 / 5) hl1w)
    simpa only [div_eq_mul_inv] using this
  refine wtame _ 0 1 h1 fun z hz => ?_
  rw [Real.rpow_zero, mul_one]
  have hmz := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (hτ s).1).2.2.2.2 z
  have hWle : (D.warpedMetricAt s).fiberWarpProduct z ≤ coshWeight z := hmz.2.2.2.2.2.2.1
  have hP : 1 ≤ (D.warpedMetricAt s).firstFiberWarp z := hmz.2.2.2.2.1
  have hQ : 1 ≤ (D.warpedMetricAt s).secondFiberWarp z := hmz.2.2.2.2.2.1
  have hW0 : 0 ≤ (D.warpedMetricAt s).fiberWarpProduct z := by
    simp only [WarpedMetric.fiberWarpProduct]; exact mul_nonneg (by linarith) (by linarith)
  have hW1 : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hρ : 1 ≤ slowWeight z := (hG.2.2.1 z).2.2.1
  have hl := hzz z
  have a1 : (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z ≤ 1 := (div_le_one hW1).2 hWle
  have a2 : (slowWeight z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  have a3 : doubledLengthScale z ^ (1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hl.2.2.2.1.le hl.2.2.2.2.1 (by norm_num)
  have b1 : 0 ≤ (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z := div_nonneg hW0 hW1.le
  have b2 : 0 ≤ (slowWeight z)⁻¹ := inv_nonneg.2 (by linarith)
  have b3 : 0 ≤ doubledLengthScale z ^ (1 / 5 : ℝ) := Real.rpow_nonneg hl.2.2.2.1.le _
  calc (D.warpedMetricAt s).fiberWarpProduct z / coshWeight z * (slowWeight z)⁻¹ * doubledLengthScale z ^ (1 / 5 : ℝ) ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

theorem isRapidlyDecaying_boundaryTerm [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible)
    (s : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) (γ γS : rapidEquivariantSubmodule gaugeNegationSymmetry) (hS : ∀ z ∈ originComplement, γS.1 z = InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z)) (i : Fin 4)
    (hi : ∀ z, (![D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.baseConnectionWeight s z, D.fiberConnectionWeight s z] i) = D.baseConnectionWeight s z) :
    IsRapidlyDecaying (fun z => lengthScale z * ((D.warpedMetricAt s).fiberWarpProduct z *
      couplingWeightedInner D.couplings (Real.exp ((D.warpedMetricAt s).logConformalFactor z) • (D.variation s u.1 z).fst i) (connectionWeight z • γS.1 z))) := by
  have hG := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, -, -, -, hzz, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, hSt, hE, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hMD D hD
  have hS2 : ∀ f, D.sqrtTwiceCoupling f * D.sqrtTwiceCoupling f = 2 * D.couplings f := fun f => (hSt f).2.2
  have ht : ∀ f, 0 < D.couplings f := fun f => (hSt f).1
  let L : FieldSpace →L[ℝ] GaugeAlgebra →L[ℝ] ℝ := (innerSL ℝ).comp (connectionComponent i)
  have hw := isScaledDerivBounded_boundaryWeight D hD s
  have hw2 : IsScaledDerivBounded 0 (fun z => 2 * ((D.warpedMetricAt s).fiberWarpProduct z / coshWeight z * (slowWeight z)⁻¹ * doubledLengthScale z ^ (1 / 5 : ℝ))) :=
    isScaledDerivBounded_of_eqOn (hw.smul 2) fun z _ => by simp [smul_eq_mul]
  intro p
  have h1 : IsScaledDerivBounded p (fun z => L (u.1 z) (γ.1 z)) := by
    have := isScaledDerivBounded_bilin L (u.2.1 p) (γ.2.1 0)
    simpa using this
  refine isScaledDerivBounded_of_eqOn (isScaledDerivBounded_mono (by simp) (isScaledDerivBounded_mul hw2 h1)) fun z hz => ?_
  have e1 : L (u.1 z) (γ.1 z) = ⟪(u.1 z).fst i, γ.1 z⟫ := rfl
  have e2 : (D.variation s u.1 z).fst i = D.baseConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u.1 z).fst i) := by
    show (D.fieldNormalization s z (u.1 z)).fst i = _
    rw [fieldNormalization_fst, hi]
  have hl : 0 < lengthScale z := (hG.2.2.1 z).1
  have hl1 : 0 < doubledLengthScale z := (hzz z).2.2.2.1
  have hρ : 0 < slowWeight z := by linarith [(hG.2.2.1 z).2.2.1]
  have hW1 : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have h4 := lengthScale_mul_fiberWarpProduct_mul_exp_eq D s z (hE s z) hl hl1 hρ hW1
  simp only
  rw [e1, hS z hz, e2, smul_smul, couplingWeightedInner_smul_smul, couplingWeightedInner_couplingScale_couplingScale hS2 ht, ← h4]
  ring
end WeightedPairingAdjoint
end MonopoleEquations
