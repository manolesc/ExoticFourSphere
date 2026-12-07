import MonopoleEquations.ExponentialDecay.ExteriorGaugeDerivativeBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExteriorGaugeRegularity
open PlanarFieldEquations

theorem one_le_top : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem iteratedFDerivNorm_succ_sub_one (g : ℂ → GaugeAmbientAlgebra 2 2) {z : ℂ} (hg : ContDiffAt ℝ ∞ g z) (n : ℕ) :
    iteratedFDerivNorm (n + 1) (fun y => g y - 1) z = iteratedFDerivNorm (n + 1) g z := by
  show ‖iteratedFDeriv ℝ (n + 1) (g - fun _ => (1 : GaugeAmbientAlgebra 2 2)) z‖ = _
  rw [iteratedFDeriv_sub_apply (hg.of_le (natCast_le_top _)) contDiffAt_const]
  simp [iteratedFDeriv_succ_const]

theorem integrableOn_coshWeight_iteratedFDerivNorm_succ_sub_one [Fact DiscSupInterpolationBounds] [Fact TransitionFunctionBounds] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact GaugeActionCoordFormulas]
    {R R' : ℝ} {c : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2} (hRR : R < R') (hc : ContDiffOn ℝ ∞ c (openExterior R))
    (hg : IsSmoothUnitaryGauge (openExterior R) g) (hF : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (c - hyperbolicProductSeed))
    (hF' : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed)) (n : ℕ) :
    IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm (n + 1) (fun y => g y - 1) z ^ 2)
      (closedExterior (R' + 1)) := by
  obtain ⟨M, hM⟩ := exists_iteratedFDerivNorm_succ_gauge_le_sum hRR hc hg hF hF' n
  have hsub : closedExterior (R' + 1) ⊆ closedExterior R' := closedExterior_subset_closedExterior (by linarith)
  have hsubU : closedExterior (R' + 1) ⊆ openExterior R := hsub.trans (closedExterior_subset_openExterior hRR)
  have hI : IntegrableOn (fun z => M ^ 2 * (2 * (n + 1)) * ∑ k ∈ Finset.range (n + 1),
      (coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k (c - hyperbolicProductSeed) z ^ 2 +
        coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ^ 2)) (closedExterior (R' + 1)) := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun k _ => ?_
    obtain ⟨C, hC⟩ := hF k
    obtain ⟨C', hC'⟩ := hF' k
    exact (hC.1.mono_set hsub).add (hC'.1.mono_set hsub)
  have hcont : ContinuousOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm (n + 1) (fun y => g y - 1) z ^ 2)
      (closedExterior (R' + 1)) :=
    ((continuous_coshWeight.continuousOn.mul (by fun_prop : Continuous fun z : ℂ => Real.exp (0 * ‖z‖)).continuousOn).mul
      ((continuousOn_iteratedFDerivNorm (isOpen_openExterior R) (hg.contDiffOn.sub contDiffOn_const) (n + 1)).pow 2)).mono hsubU
  refine Integrable.mono' hI (hcont.aestronglyMeasurable (measurableSet_closedExterior _)) ?_
  refine (ae_restrict_iff' (measurableSet_closedExterior _)).2 (Eventually.of_forall fun z hz => ?_)
  have hz1 : R' + 1 ≤ ‖z‖ := hz
  have hz' : R' + 1 / 4 ≤ ‖z‖ := by linarith
  have hzU : z ∈ openExterior R := hsubU hz
  rw [iteratedFDerivNorm_succ_sub_one g (hg.contDiffOn.contDiffAt ((isOpen_openExterior R).mem_nhds hzU)) n]
  have hb := hM z hz'
  set S := ∑ k ∈ Finset.range (n + 1), (iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z) with hSdef
  set T := ∑ k ∈ Finset.range (n + 1), (iteratedFDerivNorm k (c - hyperbolicProductSeed) z ^ 2 + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ^ 2)
    with hTdef
  have hW : 0 ≤ coshWeight z * Real.exp (0 * ‖z‖) :=
    mul_nonneg (by linarith [one_le_coshWeight z]) (Real.exp_pos _).le
  have hS2 : S ^ 2 ≤ (n + 1) *
      ∑ k ∈ Finset.range (n + 1), (iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1))
      (f := fun k => iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z)
    simpa using this
  have hS3 : ∑ k ∈ Finset.range (n + 1), (iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), 2 * (iteratedFDerivNorm k (c - hyperbolicProductSeed) z ^ 2 + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ^ 2) :=
    Finset.sum_le_sum fun k _ => by
      nlinarith [sq_nonneg (iteratedFDerivNorm k (c - hyperbolicProductSeed) z - iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z)]
  have h0 : 0 ≤ iteratedFDerivNorm (n + 1) g z := norm_nonneg _
  have hsq : iteratedFDerivNorm (n + 1) g z ^ 2 ≤ M ^ 2 * S ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 hb 2
  have hMsq : 0 ≤ M ^ 2 := sq_nonneg _
  have hD : iteratedFDerivNorm (n + 1) g z ^ 2 ≤ M ^ 2 * (2 * (n + 1)) * T := by
    calc iteratedFDerivNorm (n + 1) g z ^ 2 ≤ M ^ 2 * S ^ 2 := hsq
      _ ≤ M ^ 2 * ((n + 1) * ∑ k ∈ Finset.range (n + 1),
          (iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z) ^ 2) := mul_le_mul_of_nonneg_left hS2 hMsq
      _ ≤ M ^ 2 * ((n + 1) * ∑ k ∈ Finset.range (n + 1),
          2 * (iteratedFDerivNorm k (c - hyperbolicProductSeed) z ^ 2 + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS3 (by positivity)) hMsq
      _ = M ^ 2 * (2 * (n + 1)) * T := by rw [← Finset.mul_sum]; ring
  have hsum : ∑ k ∈ Finset.range (n + 1), (coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k (c - hyperbolicProductSeed) z ^ 2 +
      coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ^ 2) = coshWeight z * Real.exp (0 * ‖z‖) * T := by
    rw [hTdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW (sq_nonneg _))]
  calc coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm (n + 1) g z ^ 2 ≤
      coshWeight z * Real.exp (0 * ‖z‖) * (M ^ 2 * (2 * (n + 1)) * T) := mul_le_mul_of_nonneg_left hD hW
    _ = M ^ 2 * (2 * (n + 1)) * (coshWeight z * Real.exp (0 * ‖z‖) * T) := by ring

theorem integrableOn_coshWeight_iteratedFDerivNorm_zero_sub_one [Fact DiscSupInterpolationBounds] [Fact TransitionFunctionBounds] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact GaugeActionCoordFormulas] [Fact CoshWeightedL2LeGradientOnExterior]
    {R R' : ℝ} {c : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2} (hR : 0 ≤ R) (hRR : R < R') (hc : ContDiffOn ℝ ∞ c (openExterior R))
    (hg : IsSmoothUnitaryGauge (openExterior R) g) (hlim : Tendsto g (cocompact ℂ) (𝓝 1)) (hF : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (c - hyperbolicProductSeed))
    (hF' : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed)) :
    IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm 0 (fun y => g y - 1) z ^ 2) (closedExterior (R' + 1)) := by
  let L : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebraL2 2 2 := (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2).symm.toContinuousLinearMap
  let E : GaugeAmbientAlgebraL2 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2).toContinuousLinearMap
  let f : ℂ → GaugeAmbientAlgebraL2 2 2 := L ∘ (fun y => g y - 1)
  have hsub : closedExterior (R' + 1) ⊆ closedExterior R' := closedExterior_subset_closedExterior (by linarith)
  have hsubU : closedExterior (R' + 1) ⊆ openExterior R := hsub.trans (closedExterior_subset_openExterior hRR)
  have hgU : ContDiffOn ℝ ∞ (fun y => g y - 1) (openExterior R) := hg.contDiffOn.sub contDiffOn_const
  have hsubRR : openExterior R' ⊆ openExterior R := fun z hz => by
    have : R' < ‖z‖ := hz
    show R < ‖z‖
    linarith
  have hf : ContDiffOn ℝ ∞ f (openExterior R) := L.contDiff.comp_contDiffOn hgU
  have hlimf : Tendsto f (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun y => g y - 1) (cocompact ℂ) (𝓝 0) := by simpa using hlim.sub_const 1
    simpa using (L.continuous.tendsto 0).comp h1
  have i1 := integrableOn_coshWeight_iteratedFDerivNorm_succ_sub_one hRR hc hg hF hF' 0
  have hd : ∀ z ∈ openExterior R, ‖derivAlongReal f z‖ ≤ ‖L‖ * iteratedFDerivNorm 1 (fun y => g y - 1) z ∧
      ‖derivAlongImag f z‖ ≤ ‖L‖ * iteratedFDerivNorm 1 (fun y => g y - 1) z := by
    intro z hz
    have hc1 := iteratedFDerivNorm_comp_continuousLinearMap_le L (isOpen_openExterior R) hgU hz 1
    have k : ‖fderiv ℝ f z‖ = iteratedFDerivNorm 1 f z := (norm_iteratedFDeriv_one f).symm
    constructor
    · calc ‖derivAlongReal f z‖ ≤ ‖fderiv ℝ f z‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = iteratedFDerivNorm 1 f z := by rw [norm_one, mul_one, k]
        _ ≤ _ := hc1
    · calc ‖derivAlongImag f z‖ ≤ ‖fderiv ℝ f z‖ * ‖Complex.I‖ := ContinuousLinearMap.le_opNorm _ _
        _ = iteratedFDerivNorm 1 f z := by rw [Complex.norm_I, mul_one, k]
        _ ≤ _ := hc1
  have hfd := ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_openExterior R)).1 hf).2.continuousOn
  have hdtc : ContinuousOn (derivAlongReal f) (openExterior R) := hfd.clm_apply continuousOn_const
  have hdhc : ContinuousOn (derivAlongImag f) (openExterior R) := hfd.clm_apply continuousOn_const
  have hint : IntegrableOn (fun z => (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) (closedExterior (R' + 1)) := by
    refine Integrable.mono' (i1.const_mul (2 * ‖L‖ ^ 2)) ?_ ?_
    · exact ((((hdtc.norm.pow 2).add (hdhc.norm.pow 2)).mono hsubU).mul
        continuous_coshWeight.continuousOn).aestronglyMeasurable (measurableSet_closedExterior _)
    · refine (ae_restrict_iff' (measurableSet_closedExterior _)).2 (Eventually.of_forall fun z hz => ?_)
      have hzU : z ∈ openExterior R := hsubU hz
      obtain ⟨a1, a2⟩ := hd z hzU
      have hW : 0 ≤ coshWeight z := by linarith [one_le_coshWeight z]
      have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hW), zero_mul, Real.exp_zero, mul_one]
      calc (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z ≤
          (2 * (‖L‖ * iteratedFDerivNorm 1 (fun y => g y - 1) z) ^ 2) * coshWeight z :=
            mul_le_mul_of_nonneg_right (by linarith) hW
        _ = 2 * ‖L‖ ^ 2 * (coshWeight z * iteratedFDerivNorm 1 (fun y => g y - 1) z ^ 2) := by ring
  obtain ⟨hI, -⟩ := (Fact.out : CoshWeightedL2LeGradientOnExterior) (GaugeAmbientAlgebraL2 2 2) f R' (R' + 1) (by linarith) (by linarith)
    ((hf.mono hsubRR).of_le one_le_top) hlimf hint
  refine Integrable.mono' (hI.const_mul (‖E‖ ^ 2)) ?_ ?_
  · exact ((continuous_coshWeight.continuousOn.mul
      (by fun_prop : Continuous fun z : ℂ => Real.exp (0 * ‖z‖)).continuousOn).mul
      ((continuousOn_iteratedFDerivNorm (isOpen_openExterior R) hgU 0).pow 2)).mono hsubU |>.aestronglyMeasurable (measurableSet_closedExterior _)
  · refine (ae_restrict_iff' (measurableSet_closedExterior _)).2 (Eventually.of_forall fun z hz => ?_)
    have hW : 0 ≤ coshWeight z := by linarith [one_le_coshWeight z]
    have he : g z - 1 = E (f z) := by simp [E, f, L]
    have b : ‖g z - 1‖ ≤ ‖E‖ * ‖f z‖ := by rw [he]; exact ContinuousLinearMap.le_opNorm _ _
    have b2 := pow_le_pow_left₀ (norm_nonneg _) b 2
    have e0 : iteratedFDerivNorm 0 (fun y => g y - 1) z = ‖g z - 1‖ := norm_iteratedFDeriv_zero
    rw [e0, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), zero_mul,
      Real.exp_zero, mul_one]
    calc coshWeight z * ‖g z - 1‖ ^ 2 ≤ coshWeight z * (‖E‖ * ‖f z‖) ^ 2 := mul_le_mul_of_nonneg_left b2 hW
      _ = ‖E‖ ^ 2 * (‖f z‖ ^ 2 * coshWeight z) := by ring

end ExteriorGaugeRegularity

open PlanarFieldEquations ExteriorGaugeRegularity in
theorem gaugeDecayOfTransformedFieldDecay_holds [Fact CoshWeightedL2LeGradientOnExterior] [Fact GaugeActionCoordFormulas] [Fact DiscSupInterpolationBounds] [Fact TransitionFunctionBounds] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] : GaugeDecayOfTransformedFieldDecay := by
  intro R R' c g hR hRR hc hg hlim hF hF' j
  cases j with
  | zero => exact ⟨_, integrableOn_coshWeight_iteratedFDerivNorm_zero_sub_one hR hRR hc hg hlim hF hF', le_rfl⟩
  | succ n => exact ⟨_, integrableOn_coshWeight_iteratedFDerivNorm_succ_sub_one hRR hc hg hF hF' n, le_rfl⟩

instance instFactGaugeDecayOfTransformedFieldDecay
    [Fact CoshWeightedL2LeGradientOnExterior] [Fact GaugeActionCoordFormulas] [Fact DiscSupInterpolationBounds] [Fact TransitionFunctionBounds] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] :
    Fact GaugeDecayOfTransformedFieldDecay := ⟨gaugeDecayOfTransformedFieldDecay_holds⟩

end MonopoleEquations
