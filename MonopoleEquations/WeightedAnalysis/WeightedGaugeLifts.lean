import MonopoleEquations.WeightedAnalysis.CutoffScaledCovariantDerivDecay
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeVariationDecay

theorem imaginaryUnitGauge_mul_star : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [imaginaryUnitGauge, imaginaryUnits] <;> ext <;> simp

theorem gaugePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g : ModelFibreAlgebra).gaugePart = g := by
  simp [QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebra.gaugePart, FibreAlgebra.mk, FibreAlgebra.toFibreAlgebraSum, FibreAlgebra.ofOrthogonalSum]

theorem coshWeight_le_of_norm_le_one (z : ℂ) (h : ‖z‖ ≤ 1) : coshWeight z ≤ Real.cosh 1 * Real.cosh 1 := by
  unfold coshWeight
  have h1 : Real.cosh z.re ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.2 (by rw [abs_one]; exact (Complex.abs_re_le_norm z).trans h)
  have h2 : Real.cosh z.im ≤ Real.cosh 1 :=
    Real.cosh_le_cosh.2 (by rw [abs_one]; exact (Complex.abs_im_le_norm z).trans h)
  have := Real.cosh_pos z.re
  have := Real.cosh_pos z.im
  exact mul_le_mul h1 h2 (by positivity) (Real.cosh_pos 1).le

end PlanarGaugeVariationDecay
open PlanarGaugeVariationDecay

theorem weightedGaugeLifts [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ExistsGaugeLimitAtOrigin]
    [Fact GaugeDecayAtInfinity] [Fact ExistsSectionOfRapidRemainder] [Fact TipParallelSectionProperties] [Fact RealizationFieldEquationFormulas] [Fact FieldComponentProperties] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact ScaledJetPointwiseBound] : WeightedGaugeLifts := by
  intro D hD 𝒮 hM s g u u' hW hgu
  have hWG := (Fact.out : ScaleFunctionsProperties)
  have hMD := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s u
  have hc := hMD.1
  have hu : IsRapidlyDecaying u.1 := u.2.1
  have hu' : IsRapidlyDecaying u'.1 := u'.2.1
  have hg : IsSmoothUnitaryGauge originComplement g := ⟨hW.1.contDiffOn, hW.2⟩
  have heqv : ∀ z ∈ originComplement, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z) := hW.1.mul_eq_mul_apply_neg
  obtain ⟨g₀, -, hg₀Z, hR1⟩ := (Fact.out : ExistsGaugeLimitAtOrigin) D hD s g hg heqv (isRapidlyDecaying_cutoff_smul_scaledCovariantDeriv D hD s g hW u.1 u'.1 hu hu' hc hgu)
  have hR2 := (Fact.out : GaugeDecayAtInfinity) g hg heqv hW.1.exists_bound_away_from_origin (isRapidlyDecaying_sqrt_coshWeight_smul_fderiv D hD s g hW u.1 u'.1 hu hu' hc hgu)
  have hPar := (Fact.out : TipParallelSectionProperties) D hD
  set w : ModelFibreAlgebra := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ - fibreOne with hw
  have hwZ : w ∈ D.fibreAlgebraLimitSubspace := D.fibreAlgebraLimitSubspace.sub_mem hg₀Z hPar.1
  have hGeq : ∀ z ∈ originComplement, bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) = fibreNegationSymmetry (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g (-z))) := by
    intro z hz
    rw [(Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← heqv z hz, mul_assoc, imaginaryUnitGauge_mul_star, mul_one]
  have hl1 : IsWeight fun z => doubledLengthScale z ^ (1 / 10 : ℝ) := (Fact.out : WeightClassProperties).2.2.1 doubledLengthScale _ (Fact.out : WeightProperties).1
  have hl1i : IsWeight fun z => (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := (Fact.out : WeightClassProperties).2.2.2.1 _ hl1
  have r1 := isRapidlyDecaying_weight_smul_of_eq_zero_on_open _ (fun z => √(coshWeight z)) {z : ℂ | 1 < ‖z‖} hR1 isWeight_sqrt_coshWeight isOpen_one_lt_norm
    (fun z hz => by
      have hchi : diskCutoff z = 0 := (hWG.2.1 z).2.2.2 (le_of_lt hz)
      simp [hchi]) (Real.cosh 1 * Real.cosh 1) (fun z _ hz => by
      have hz' : ‖z‖ ≤ 1 := not_lt.1 hz
      rw [Real.sq_sqrt (by linarith [one_le_coshWeight z])]
      exact coshWeight_le_of_norm_le_one z hz')
  have r2 := isRapidlyDecaying_weight_smul_of_eq_zero_on_open _ (fun z => (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) {z : ℂ | ‖z‖ < 1 / 2} hR2 hl1i
    (isOpen_lt continuous_norm continuous_const)
    (fun z hz => by
      have hchi : diskCutoff z = 1 := (hWG.2.1 z).2.2.1 (le_of_lt hz)
      simp [hchi]) 1 (fun z _ hz => by
      have hz' : 1 / 2 ≤ ‖z‖ := not_lt.1 hz
      have : doubledLengthScale z = 1 := ((Fact.out : WeightProperties).2.2.2.2.2.1 z).2.2.2.2.2.1 hz'
      simp [this])
  have hpar1 : ∀ z, D.fibreAlgebraAngularTransport fibreOne z = fibreOne := fun z => (hPar.2.2.2.1 fibreOne fibreOne 0 z).2.2.1
  have key : (fun z => (connectionWeight z)⁻¹ • (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - (1 : ℝ) • fibreOne - diskCutoff z • D.fibreAlgebraAngularTransport w z)) =
      fun z => √(coshWeight z) • ((diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀) z)) +
        (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ • ((√(coshWeight z) * (1 - diskCutoff z)) • (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - fibreOne)) := by
    funext z
    have h1 : (connectionWeight z)⁻¹ = √(coshWeight z) * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := by simp only [connectionWeight, mul_inv, inv_inv]
    have h2 : D.fibreAlgebraAngularTransport w z = D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀) z - fibreOne := by
      rw [← hpar1 z]; simp only [hw, CouplingPath.fibreAlgebraAngularTransport, map_sub]
    rw [h1, h2]
    module
  have hR : IsRapidlyDecaying fun z => (connectionWeight z)⁻¹ • (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - (1 : ℝ) • fibreOne - diskCutoff z • D.fibreAlgebraAngularTransport w z) := by
    rw [key]; exact fun p => (r1 p).add (r2 p)
  obtain ⟨g', hc1, -, hfn⟩ := ((Fact.out : ExistsSectionOfRapidRemainder) D hD).1 (fun z => bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z)) 1 w hwZ hGeq hR
  have hfnG : ∀ z ∈ originComplement, gaugeTransformation g' z = g z := by
    intro z hz; simp only [gaugeTransformation]; rw [hfn z hz, gaugePart_gaugeToFibreAlgebra]
  have hGs : g' ∈ 𝒮.gaugeGroup := (hM.mem_gaugeGroup_iff g').2 ⟨hc1, fun z hz => ⟨by rw [hfnG z hz]; exact hW.2 z hz,
    by rw [hfn z hz, hfnG z hz]⟩⟩
  have hg' : IsSmoothUnitaryGauge originComplement (gaugeTransformation g') := ⟨hg.contDiffOn.congr fun z hz => hfnG z hz, fun z hz => by rw [hfnG z hz]; exact hW.2 z hz⟩
  refine ⟨g', hGs, ?_⟩
  have hMD' := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 hM s (𝒮.gaugeAct s g' u)
  refine hMD'.2.2.1 u' fun z hz => ?_
  rw [((hMD.2.2.2 z hz).2.2.2.1 g' hGs).1, hgu z hz]
  exact gaugeAction_congr D hD s _ _ hg' hg hfnG _ hc z hz

instance instFactWeightedGaugeLifts
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact ExistsGaugeLimitAtOrigin]
    [Fact GaugeDecayAtInfinity] [Fact ExistsSectionOfRapidRemainder] [Fact TipParallelSectionProperties] [Fact RealizationFieldEquationFormulas] [Fact FieldComponentProperties] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact ScaledJetPointwiseBound] : Fact WeightedGaugeLifts := ⟨weightedGaugeLifts⟩
end MonopoleEquations
