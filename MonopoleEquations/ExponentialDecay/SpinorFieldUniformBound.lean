import MonopoleEquations.ExponentialDecay.WeightedIntegralEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldUniformBound

theorem contDiffOn_of_weightedConfiguration (hSd : SeedReferenceProperties) {τ : ℝ} {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hc : WeightedConfiguration τ y c) : ContDiffOn ℝ ∞ c puncturedPlane := by
  obtain ⟨-, -, -, -, -, hcref, -⟩ := hSd
  have h1 : ContDiffOn ℝ ∞ (referenceConfiguration τ y) puncturedPlane := (hcref τ hτ y).1
  have h2 := hc.contDiffOn.add h1
  refine h2.congr fun z _ => ?_
  simp

theorem contDiffOn_spinorField {c : ℂ → FieldSpace} {U : Set ℂ} (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorField c) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

theorem zero_eval (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by simp [BoundedPolynomialMap.eval]

theorem fderiv_fiberWarpProduct_apply (m : WarpedMetric) (z v : ℂ) (dP : DifferentiableAt ℝ m.firstFiberWarp z) (dQ : DifferentiableAt ℝ m.secondFiberWarp z)
    (hP : 0 < m.firstFiberWarp z) (hQ : 0 < m.secondFiberWarp z) :
    fderiv ℝ m.fiberWarpProduct z v = m.fiberWarpProduct z * (fderiv ℝ (logFirstFiberWarp m) z v + fderiv ℝ (logSecondFiberWarp m) z v) := by
  have h1 : HasFDerivAt m.fiberWarpProduct (m.firstFiberWarp z • fderiv ℝ m.secondFiberWarp z + m.secondFiberWarp z • fderiv ℝ m.firstFiberWarp z) z :=
    dP.hasFDerivAt.mul dQ.hasFDerivAt
  have h2 : HasFDerivAt (logFirstFiberWarp m) ((m.firstFiberWarp z)⁻¹ • fderiv ℝ m.firstFiberWarp z) z := dP.hasFDerivAt.log hP.ne'
  have h3 : HasFDerivAt (logSecondFiberWarp m) ((m.secondFiberWarp z)⁻¹ • fderiv ℝ m.secondFiberWarp z) z := dQ.hasFDerivAt.log hQ.ne'
  rw [h1.fderiv, h2.fderiv, h3.fderiv, WarpedMetric.fiberWarpProduct]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

theorem exists_bound_fiberWarpProduct_deriv (hM : InterpolatedMetricFamilyProperties) (R : ℝ) : ∃ Λ : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ < R + 1 →
    1 ≤ Λ * (warpedMetric τ).fiberWarpProduct z ∧ |derivAlongReal (warpedMetric τ).fiberWarpProduct z| + |derivAlongImag (warpedMetric τ).fiberWarpProduct z| ≤ Λ * ‖z‖ := by
  obtain ⟨-, -, -, -, -, hτ, -, hD, -⟩ := hM
  obtain ⟨C, hC⟩ := hD 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩ 0).1
  set H : ℝ := Real.cosh (R + 1) ^ 2 with hH
  have hH1 : 1 ≤ H := by
    have := Real.one_le_cosh (R + 1)
    rw [hH]; nlinarith
  refine ⟨H * (1 + 4 * C), fun τ hτm z hz => ?_⟩
  obtain ⟨-, cP, cQ, -, hz'⟩ := hτ τ hτm
  obtain ⟨-, -, -, -, P1, Q1, WW, -⟩ := hz' z
  have hWpos : 1 ≤ (warpedMetric τ).fiberWarpProduct z := by rw [WarpedMetric.fiberWarpProduct]; nlinarith
  have hWH : (warpedMetric τ).fiberWarpProduct z ≤ H := WW.trans (coshWeight_le_cosh_sq_of_norm_le z (R + 1) hz.le)
  constructor
  · have hA : 1 ≤ H * (1 + 4 * C) := by nlinarith
    exact one_le_mul_of_one_le_of_one_le hA hWpos
  have dP : DifferentiableAt ℝ (warpedMetric τ).firstFiberWarp z := (cP.differentiable (by simp)).differentiableAt
  have dQ : DifferentiableAt ℝ (warpedMetric τ).secondFiberWarp z := (cQ.differentiable (by simp)).differentiableAt
  have e1 : derivAlongReal (warpedMetric τ).fiberWarpProduct z = (warpedMetric τ).fiberWarpProduct z * (derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z + derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z) :=
    fderiv_fiberWarpProduct_apply _ z 1 dP dQ (by linarith) (by linarith)
  have e2 : derivAlongImag (warpedMetric τ).fiberWarpProduct z = (warpedMetric τ).fiberWarpProduct z * (derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z + derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z) :=
    fderiv_fiberWarpProduct_apply _ z Complex.I dP dQ (by linarith) (by linarith)
  set T : ℝ := |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| with hT
  have hT0 : 0 ≤ T := by positivity
  have hTb : T ≤ (1 + 4 * C) * ‖z‖ := by
    obtain ⟨b1, b2, b3, b4, -, b6⟩ := hC τ hτm z
    have n0 := norm_nonneg z
    rcases le_total ‖z‖ 1 with h | h
    · have := b6 h
      nlinarith
    · simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at b1 b2 b3 b4
      nlinarith
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (warpedMetric τ).fiberWarpProduct z)]
  have a1 := abs_add_le (derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z) (derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z)
  have a2 := abs_add_le (derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z) (derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z)
  have a3 : |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z + derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z + derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| ≤ T := by
    rw [hT]; linarith
  calc _ = (warpedMetric τ).fiberWarpProduct z * (|derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z + derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z + derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z|) := by ring
    _ ≤ H * T := mul_le_mul hWH a3 (by positivity) (by linarith)
    _ ≤ H * ((1 + 4 * C) * ‖z‖) := mul_le_mul_of_nonneg_left hTb (by linarith)
    _ = _ := by ring

theorem norm_spinorField_le_of_maximumPrinciple (hP : PuncturedDiscMaximumPrinciple) (hB : SpinorNormSqWeightedDivGradFormula) (hT : GaugeInvariantBoundsNearPuncture) (hM : InterpolatedMetricFamilyProperties) (hSd : SeedReferenceProperties) (t₀ t' : ℝ)
    (h1 : 1 ≤ t₀) (h2 : 2 < t') {S : ℝ} (hS : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ puncturedPlane, |(warpedMetric τ).scalarCurvature z| ≤ S ∧ coshWeight z ≤ S * (warpedMetric τ).fiberWarpProduct z)
    {τ : ℝ} {y : Fin 4 → ℝ} {R₁ : ℝ} {e : ℂ → BoundedPolynomialMap} {c : ℂ → FieldSpace} (hg : AdmissibleExponentsAt τ y) (hR : 2 ≤ R₁)
    (he : ∀ z : ℂ, ‖z‖ ≤ R₁ → e z = 0) (hc : BoundedWeightedSolution t₀ t' τ y R₁ e c) {z : ℂ} (hz : z ∈ puncturedPlane) :
    ‖spinorField c z‖ ≤ 1 + max (3 * S / 4) 4 := by
  set M : ℝ := max (3 * S / 4) 4 with hMdef
  have hfour_le : 4 ≤ M := le_max_right _ _
  rcases le_total R₁ ‖z‖ with hzR | hzR
  · have := hc.2 z hzR
    show ‖(c z).snd‖ ≤ _
    linarith
  have hτ := hg.mem_unitInterval
  obtain ⟨Λ, hΛ⟩ := exists_bound_fiberWarpProduct_deriv hM R₁
  obtain ⟨Cp, -, hCp⟩ := hP Λ R₁ (by linarith)
  have hcs : ContDiffOn ℝ ∞ c puncturedPlane := contDiffOn_of_weightedConfiguration hSd hτ hc.1.weightedConfiguration
  have hmz := hM
  obtain ⟨-, -, -, -, -, hτM, -, -, -⟩ := hmz
  obtain ⟨hsmO, cP, cQ, -, hz'⟩ := hτM τ hτ
  have heq : ∀ x ∈ puncturedPlane, ‖x‖ ≤ R₁ → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c x = 0 := by
    intro x hx hxR
    have := hc.1.perturbedEquations_eq_zero x hx
    rw [perturbedEquations, he x hxR, zero_eval, sub_zero] at this
    exact this
  set f : ℂ → ℝ := fun x => ‖spinorField c x‖ ^ 2 with hf
  have hfs : ContDiffOn ℝ ∞ f puncturedPlane := (contDiffOn_spinorField hcs).norm_sq ℝ
  obtain ⟨C, hC⟩ := hT t₀ t' h1 h2 τ y c hg hc.1.weightedConfiguration
    (fun x hx hx2 => heq x hx (by linarith))
  have hcomp : IsCompact (closedBall (0 : ℂ) R₁ \ ball 0 1) := (isCompact_closedBall _ _).diff isOpen_ball
  have hsubA : closedBall (0 : ℂ) R₁ \ ball 0 1 ⊆ puncturedPlane := by
    intro x hx h0
    rw [Set.mem_singleton_iff.1 h0] at hx
    exact hx.2 (by simp)
  obtain ⟨S', hS'⟩ := hcomp.exists_bound_of_continuousOn (hfs.continuousOn.mono hsubA)
  have hbd : ∃ S₂, ∀ x ∈ puncturedPlane, ‖x‖ ≤ R₁ → f x ≤ S₂ := by
    refine ⟨max (C ^ 2) S', fun x hx hxR => ?_⟩
    rcases le_total ‖x‖ 1 with h | h
    · have a := (hC x hx h).1
      exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) a 2)
    · refine le_max_of_le_right ((le_abs_self _).trans ?_)
      refine hS' x ⟨by simpa using hxR, by simpa using h⟩
  have hUopen : IsOpen (puncturedPlane ∩ ball (0 : ℂ) R₁) := SpinorFieldUniformBound.isOpen_puncturedPlane.inter isOpen_ball
  have hsmU : (warpedMetric τ).IsSmoothPositiveOn (puncturedPlane ∩ ball (0 : ℂ) R₁) :=
    ⟨hUopen, hsmO.contDiffOn_logConformalFactor.mono Set.inter_subset_left, hsmO.contDiffOn_firstFiberWarp.mono Set.inter_subset_left,
      hsmO.contDiffOn_secondFiberWarp.mono Set.inter_subset_left, fun x hx => hsmO.fiberWarps_pos x hx.1⟩
  have hsub : ∀ x ∈ puncturedPlane, ‖x‖ < R₁ → 3 * S / 4 < f x → -(0 : ℝ) ≤ divWeightedGrad (warpedMetric τ).fiberWarpProduct f x := by
    intro x hx hxR hfx
    have hxU : x ∈ puncturedPlane ∩ ball (0 : ℂ) R₁ := ⟨hx, by simpa using hxR⟩
    have hbo := (hB (warpedMetric τ) _ hsmU t₀ t' c (hcs.mono Set.inter_subset_left)
      (fun w hw => heq w hw.1 (by simpa using (mem_ball_zero_iff.1 hw.2).le)) x hxU).1
    have hq : 0 ≤ doubletFirstDefect t₀ t' (spinorField c x) := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (spinorField c x)).2 h1 h2.le
    have hsc := (abs_le.1 (hS τ hτ x hx).1).1
    obtain ⟨-, -, -, -, P1, Q1, -⟩ := hz' x
    have hvol : 0 < (warpedMetric τ).volumeDensity x := by
      rw [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct]; have := Real.exp_pos (2 * (warpedMetric τ).logConformalFactor x); positivity
    have hfx0 : 0 ≤ f x := by positivity
    have h4 : ‖spinorField c x‖ ^ 4 = f x ^ 2 := by simp only [hf]; ring
    have h5 : (warpedMetric τ).scalarCurvature x / 4 * ‖spinorField c x‖ ^ 2 + ‖spinorField c x‖ ^ 4 / 3 ≥ 0 := by
      rw [h4]
      show (warpedMetric τ).scalarCurvature x / 4 * f x + f x ^ 2 / 3 ≥ 0
      nlinarith
    have h6 : divWeightedGrad (warpedMetric τ).fiberWarpProduct f x = _ := hbo
    rw [h6, neg_zero]
    have h7 : 0 ≤ ‖spinorCovariantDeriv (warpedMetric τ) c (spinorField c) x‖ ^ 2 := sq_nonneg _
    have : 0 ≤ ‖spinorCovariantDeriv (warpedMetric τ) c (spinorField c) x‖ ^ 2 + (warpedMetric τ).scalarCurvature x / 4 * ‖spinorField c x‖ ^ 2 + ‖spinorField c x‖ ^ 4 / 3 +
      doubletFirstDefect t₀ t' (spinorField c x) := by linarith
    positivity
  have hN : ContDiffOn ℝ 1 (warpedMetric τ).fiberWarpProduct (puncturedPlane ∩ ball 0 (R₁ + 1)) :=
    ((cP.mul cQ).of_le (by simp)).contDiffOn
  have hf2 : ContDiffOn ℝ 2 f (puncturedPlane ∩ ball 0 (R₁ + 1)) :=
    (hfs.of_le (WithTop.coe_le_coe.2 le_top)).mono Set.inter_subset_left
  have hbnd : ∀ x : ℂ, ‖x‖ = R₁ → f x ≤ 4 := by
    intro x hx
    have a : ‖spinorField c x‖ ≤ 2 := hc.2 x hx.ge
    have := pow_le_pow_left₀ (norm_nonneg _) a 2
    simp only [hf]; linarith
  have hfin := hCp (warpedMetric τ).fiberWarpProduct f (3 * S / 4) 4 0 le_rfl hN hf2
    (fun x hx => hΛ τ hτ x (by simpa using hx.2)) hbd hbnd hsub z hz hzR
  have hfz : ‖spinorField c z‖ ^ 2 ≤ M := by simpa [hf, hMdef] using hfin
  nlinarith [norm_nonneg (spinorField c z), sq_nonneg (‖spinorField c z‖ - 1)]

theorem exists_boundedWeightedSolution (hD : DiscSupInterpolationBounds) (hSd : SeedReferenceProperties) {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}
    (hg : AdmissibleExponentsAt τ y) (hc : WeightedSolution t₀ t' τ y 0 c) (R : ℝ) : ∃ R₁ ≥ R, BoundedWeightedSolution t₀ t' τ y R₁ 0 c := by
  obtain ⟨R0, hR0, hsm⟩ := exists_radius_norm_le_of_weightedVariation hD (hc.weightedConfiguration : WeightedVariation τ (c - referenceConfiguration τ y))
  obtain ⟨-, -, hΦ, -, -, hcref, -⟩ := hSd
  refine ⟨max R R0, le_max_left _ _, hc, fun z hz => ?_⟩
  have hz0 : R0 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hz1 : 1 ≤ ‖z‖ := le_trans hR0 hz0
  have a := hsm z hz0
  have hs : (referenceConfiguration τ y z).snd = basePointSpinor := by
    rw [(hcref τ hg.mem_unitInterval y).2.1 z hz1]; rfl
  have e : (c z).snd = ((c - referenceConfiguration τ y) z).snd + (referenceConfiguration τ y z).snd := by
    have : orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (c z) = orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace ((c - referenceConfiguration τ y) z) + orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (referenceConfiguration τ y z) := by
      rw [← map_add]; simp
    exact this
  have b : ‖((c - referenceConfiguration τ y) z).snd‖ ≤ 1 / 10 := (WithLp.norm_snd_le _ _).trans a
  have d : ‖basePointSpinor‖ ≤ 9 / 5 := by nlinarith [norm_nonneg basePointSpinor]
  rw [e, hs]
  exact (norm_add_le _ _).trans (by linarith)

end SpinorFieldUniformBound
open SpinorFieldUniformBound

theorem weightedSolutionUniformBound_holds [Fact PuncturedDiscMaximumPrinciple] [Fact SpinorNormSqWeightedDivGradFormula] [Fact GaugeInvariantBoundsNearPuncture] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact DiscSupInterpolationBounds] : WeightedSolutionUniformBound := by
  intro t₀ t' h1 h2
  obtain ⟨-, -, -, -, -, -, ⟨S, hS⟩, -⟩ := (Fact.out : InterpolatedMetricFamilyProperties)
  exact ⟨⟨1 + max (3 * S / 4) 4, fun τ y R₁ e c hg hR he hc z hz =>
    norm_spinorField_le_of_maximumPrinciple Fact.out Fact.out Fact.out Fact.out Fact.out t₀ t' h1 h2 (fun τ hτ z hz => hS τ hτ z hz) hg hR he hc hz⟩,
    fun τ y c hg hc R => exists_boundedWeightedSolution Fact.out Fact.out hg hc R⟩

instance instFactWeightedSolutionUniformBound
    [Fact PuncturedDiscMaximumPrinciple] [Fact SpinorNormSqWeightedDivGradFormula] [Fact GaugeInvariantBoundsNearPuncture] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact DiscSupInterpolationBounds] : Fact WeightedSolutionUniformBound :=
  ⟨weightedSolutionUniformBound_holds⟩
end MonopoleEquations
