import MonopoleEquations.ExponentialDecay.LogStripGaugedBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma logIteratedFDerivBound_pow_nonneg (j : ℕ) : 0 ≤ logIteratedFDerivBound j ^ j := by
  unfold logIteratedFDerivBound; exact pow_nonneg (by linarith [one_le_powBoundConst (fun i => ‖iteratedFDeriv ℝ i Complex.log 1‖) j]) j

lemma factorial_mul_sum_mul_logIteratedFDerivBound_pow_nonneg (Cs : ℕ → ℝ) (hC : ∀ j, 0 ≤ Cs j) (j : ℕ) :
    0 ≤ j ! * (∑ i ∈ Finset.range (j + 1), Cs i) * logIteratedFDerivBound j ^ j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_range_nonneg Cs hC j)) (logIteratedFDerivBound_pow_nonneg j)

lemma scaledDerivBoundNearOrigin_of_expWeightedDerivBounds (f : ℂ → A) (R ρ₀ : ℝ) (hR : 1 < R) (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1 / 2)
    (hf : ContDiffOn ℝ ∞ f (puncturedPlane ∩ ball 0 R)) (Ft Fs : ℂ → A) (at' a : ℝ) (Ct Cs : ℕ → ℝ)
    (hFt : ExpWeightedDerivBounds (leftHalfPlane (Real.log ρ₀)) at' Ct Ft) (hFs : ExpWeightedDerivBounds (logStrip ρ₀ R) 0 Cs Fs)
    (het : ∀ w ∈ leftHalfPlane (Real.log ρ₀), f (Complex.exp w) = Ft w) (hes : ∀ w ∈ logStrip ρ₀ R, f (Complex.exp w) = Fs w)
    (ha : a ≤ at') (ha0 : a ≤ 0) (j : ℕ) (C : ℝ)
    (hC1 : j ! * (∑ i ∈ Finset.range (j + 1), Ct i) * logIteratedFDerivBound j ^ j ≤ C)
    (hC2 : j ! * (∑ i ∈ Finset.range (j + 1), Cs i) * logIteratedFDerivBound j ^ j ≤ C) : ScaledDerivBoundNearOrigin a j C f := by
  intro z hz0 hz1
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzU : z ∈ puncturedPlane ∩ ball 0 R := ⟨hz0, mem_ball_zero_iff.2 (by linarith)⟩
  have hU := isOpen_puncturedPlane_inter_ball R
  have hlr : (Complex.log z).re = Real.log ‖z‖ := Complex.log_re z
  by_cases h : ‖z‖ < ρ₀
  · have hT : Complex.log z ∈ leftHalfPlane (Real.log ρ₀) := by
      show (Complex.log z).re < Real.log ρ₀
      rw [hlr]; exact Real.log_lt_log hzp h
    have key := pow_mul_iteratedFDerivNorm_le_of_exp_pullback f _ hU hf Ft _ (isOpen_leftHalfPlane _) at' Ct hFt het z hz0 hzU hT j
    have h1 : ‖z‖ ^ at' ≤ ‖z‖ ^ a := Real.rpow_le_rpow_of_exponent_ge hzp hz1 ha
    have hK := factorial_mul_sum_mul_logIteratedFDerivBound_pow_nonneg Ct hFt.const_nonneg j
    calc ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ _ := key
      _ ≤ (j ! * (∑ i ∈ Finset.range (j + 1), Ct i) * logIteratedFDerivBound j ^ j) * ‖z‖ ^ a := mul_le_mul_of_nonneg_left h1 hK
      _ ≤ C * ‖z‖ ^ a := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hzp.le a)
  · have hS : Complex.log z ∈ logStrip ρ₀ R := by
      refine ⟨?_, ?_⟩ <;> rw [hlr]
      · have := Real.log_le_log hρ₀ (not_lt.1 h); linarith
      · exact Real.log_lt_log hzp (by linarith)
    have key := pow_mul_iteratedFDerivNorm_le_of_exp_pullback f _ hU hf Fs _ (isOpen_logStrip ρ₀ R) 0 Cs hFs hes z hz0 hzU hS j
    rw [Real.rpow_zero, mul_one] at key
    have h1 : 1 ≤ ‖z‖ ^ a := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hzp hz1 ha0
    have hK := factorial_mul_sum_mul_logIteratedFDerivBound_pow_nonneg Cs hFs.const_nonneg j
    have hC0 : 0 ≤ C := hK.trans hC2
    calc ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ C := key.trans hC2
      _ ≤ C * ‖z‖ ^ a := le_mul_of_one_le_right hC0 h1

lemma iteratedFDerivBoundedOn_of_logStrip_bounds (f : ℂ → A) (R ρ₀ : ℝ) (hR : 1 < R) (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1 / 2)
    (hf : ContDiffOn ℝ ∞ f (puncturedPlane ∩ ball 0 R)) (Fs : ℂ → A) (Cs : ℕ → ℝ) (hFs : ExpWeightedDerivBounds (logStrip ρ₀ R) 0 Cs Fs)
    (hes : ∀ w ∈ logStrip ρ₀ R, f (Complex.exp w) = Fs w) (j : ℕ) (C : ℝ)
    (hC : ∀ i ≤ j, 2 ^ i * (i ! * (∑ l ∈ Finset.range (i + 1), Cs l) * logIteratedFDerivBound i ^ i) ≤ C) :
    IteratedFDerivBoundedOn j C f (closedExterior (1 / 2) ∩ ball 0 R) := by
  intro i hi z ⟨hz1, hz2⟩
  have hz1' : (1 / 2 : ℝ) ≤ ‖z‖ := hz1
  have hzp : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzp
  have hzU : z ∈ puncturedPlane ∩ ball 0 R := ⟨hz0, hz2⟩
  have hlr : (Complex.log z).re = Real.log ‖z‖ := Complex.log_re z
  have hS : Complex.log z ∈ logStrip ρ₀ R := by
    refine ⟨?_, ?_⟩ <;> rw [hlr]
    · have := Real.log_le_log hρ₀ (show ρ₀ ≤ ‖z‖ by linarith); linarith
    · exact Real.log_lt_log hzp (mem_ball_zero_iff.1 hz2)
  have key := pow_mul_iteratedFDerivNorm_le_of_exp_pullback f _ (isOpen_puncturedPlane_inter_ball R) hf Fs _ (isOpen_logStrip ρ₀ R) 0 Cs hFs hes z hz0 hzU hS i
  rw [Real.rpow_zero, mul_one] at key
  have hp : (1 / 2 : ℝ) ^ i ≤ ‖z‖ ^ i := pow_le_pow_left₀ (by norm_num) hz1' i
  have hD : 0 ≤ iteratedFDerivNorm i f z := norm_nonneg _
  have h2 : (1 / 2 : ℝ) ^ i * iteratedFDerivNorm i f z ≤ i ! * (∑ l ∈ Finset.range (i + 1), Cs l) * logIteratedFDerivBound i ^ i :=
    (mul_le_mul_of_nonneg_right hp hD).trans key
  have h3 : iteratedFDerivNorm i f z = 2 ^ i * ((1 / 2 : ℝ) ^ i * iteratedFDerivNorm i f z) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  show iteratedFDerivNorm i f z ≤ C
  rw [h3]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (hC i hi)

end LogStripDerivativeBounds
end MonopoleEquations

namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

def iteratedDerivBoundConstant (Cs : ℕ → ℝ) (j : ℕ) : ℝ := j ! * (∑ i ∈ Finset.range (j + 1), Cs i) * logIteratedFDerivBound j ^ j
def geometricSumDerivBoundConstant (Cs : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), 2 ^ i * iteratedDerivBoundConstant Cs i

lemma iteratedDerivBoundConstant_nonneg {Cs : ℕ → ℝ} (hC : ∀ j, 0 ≤ Cs j) (j : ℕ) : 0 ≤ iteratedDerivBoundConstant Cs j := factorial_mul_sum_mul_logIteratedFDerivBound_pow_nonneg Cs hC j

lemma geometricSumDerivBoundConstant_nonneg {Cs : ℕ → ℝ} (hC : ∀ j, 0 ≤ Cs j) (j : ℕ) : 0 ≤ geometricSumDerivBoundConstant Cs j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (iteratedDerivBoundConstant_nonneg hC i)

lemma pow_mul_iteratedDerivBoundConstant_le {Cs : ℕ → ℝ} (hC : ∀ j, 0 ≤ Cs j) {i j : ℕ} (h : i ≤ j) : 2 ^ i * iteratedDerivBoundConstant Cs i ≤ geometricSumDerivBoundConstant Cs j :=
  Finset.single_le_sum (f := fun i => 2 ^ i * iteratedDerivBoundConstant Cs i) (fun l _ => mul_nonneg (by positivity) (iteratedDerivBoundConstant_nonneg hC l))
    (Finset.mem_range.2 (by omega))

end LogStripDerivativeBounds

open PlanarFieldEquations LogStripDerivativeBounds

theorem puncturedDiscBounds_of_cylinderBounds [Fact CylinderFrameFormulas] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : PuncturedDiscBoundsOfCylinderBounds := by
  have hCF : CylinderFrameFormulas := Fact.out
  have hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  have hGF : GaugeActionCoordFormulas := Fact.out
  have hSA : SeedReferenceProperties := Fact.out
  have hMZ : InterpolatedMetricFamilyProperties := Fact.out
  intro Y s₁ ρ C' hρ hs₁
  have hρ₀ : 0 < min ρ (1 / 2) := lt_min hρ (by norm_num)
  have hρ₀1 : min ρ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  obtain ⟨D0, D2, D1, D3, Dσ, Dm, hO⟩ := expWeightedDerivBounds_gaugedComponents_logStrip hCF hMZ hSA hV Y s₁ (min ρ (1 / 2)) hs₁ hρ₀ C'
  set Cf : ℕ → ℝ := fun j => iteratedDerivBoundConstant (pairTipBoundConstant C') j + iteratedDerivBoundConstant (prodComponentConstant C') j + iteratedDerivBoundConstant (quaternionMulBoundConstant C') j +
    iteratedDerivBoundConstant (fun j => ‖ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra‖ * D0 j + ‖ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra‖ * D2 j) j +
    iteratedDerivBoundConstant (fun j => ‖ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra‖ * D1 j + ‖ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra‖ * D3 j) j +
    iteratedDerivBoundConstant Dσ j +
    geometricSumDerivBoundConstant (fun j => ‖connectionComponentInclusion 0‖ * D0 j + ‖connectionComponentInclusion 1‖ * D1 j + ‖connectionComponentInclusion 2‖ * D2 j + ‖connectionComponentInclusion 3‖ * D3 j + ‖spinorInclusion‖ * Dσ j) j +
    geometricSumDerivBoundConstant Dm j with hCf
  refine ⟨Cf, ?_⟩
  intro τ hτ y c k R hy hR hRs hc hk hk1 hkC hAt hAp hbb hph v j
  obtain ⟨t02, t13, ts⟩ := expWeightedDerivBounds_components_near_origin hCF hMZ Y s₁ (min ρ (1 / 2)) hs₁ C' hρ₀1 hρ₀ τ hτ y c R hy hR hRs hc hAp hbb hph
  obtain ⟨s0, s2, s1, s3, ss, sm⟩ := hO τ hτ y c k R hy hR hRs hc hk hkC hAp hbb hph
  have hS := isOpen_logStrip (min ρ (1 / 2)) R
  have sp02 := (s0.continuousLinearMap_comp hS (ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra)).add hS (s2.continuousLinearMap_comp hS (ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra))
  have sp13 := (s1.continuousLinearMap_comp hS (ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra)).add hS (s3.continuousLinearMap_comp hS (ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra))
  have spv := ((((s0.continuousLinearMap_comp hS (connectionComponentInclusion 0)).add hS (s1.continuousLinearMap_comp hS (connectionComponentInclusion 1))).add hS (s2.continuousLinearMap_comp hS (connectionComponentInclusion 2))).add hS
    (s3.continuousLinearMap_comp hS (connectionComponentInclusion 3))).add hS (ss.continuousLinearMap_comp hS spinorInclusion)
  have nK1 := iteratedDerivBoundConstant_nonneg t02.const_nonneg j
  have nK2 := iteratedDerivBoundConstant_nonneg t13.const_nonneg j
  have nK3 := iteratedDerivBoundConstant_nonneg ts.const_nonneg j
  have nK4 := iteratedDerivBoundConstant_nonneg sp02.const_nonneg j
  have nK5 := iteratedDerivBoundConstant_nonneg sp13.const_nonneg j
  have nK6 := iteratedDerivBoundConstant_nonneg ss.const_nonneg j
  have nG1 := geometricSumDerivBoundConstant_nonneg spv.const_nonneg j
  have nG2 := geometricSumDerivBoundConstant_nonneg sm.const_nonneg j
  have hU := isOpen_puncturedPlane_inter_ball R
  have hvs : ContDiffOn ℝ ∞ v (puncturedPlane ∩ ball 0 R) :=
    ((hGF (warpedMetric τ) _ (warpedMetric_isSmoothPositiveOn hMZ τ hτ R) k (isSmoothUnitaryGauge_puncturedPlane_inter_ball hk) c hc).1).sub
      ((hSA.2.2.2.2.2.1 τ hτ y).1.mono inter_subset_left)
  obtain ⟨cAt, cAh, ca1, ca3, cph, -⟩ := contDiffOn_warpedMetric_components hMZ τ hτ c _ inter_subset_left hc
  have eT : ∀ w ∈ leftHalfPlane (Real.log (min ρ (1 / 2))), _ := fun w hw =>
    gaugeAction_sub_referenceConfiguration_exp_eq_of_re_lt hCF hV hGF hSA hMZ τ hτ y c k R ρ hR hρ hc hk hk1 hAt w hw
  have eS : ∀ w ∈ logStrip (min ρ (1 / 2)) R, _ := fun w hw =>
    gaugeAction_sub_referenceConfiguration_exp_eq_gauged hCF hV hGF hSA hMZ τ hτ y c k R hR hc hk hAt w hw.2
  obtain ⟨k0, k1⟩ := coneExponent_mem_Icc hτ
  have e : Cf j = iteratedDerivBoundConstant (pairTipBoundConstant C') j + iteratedDerivBoundConstant (prodComponentConstant C') j + iteratedDerivBoundConstant (quaternionMulBoundConstant C') j +
    iteratedDerivBoundConstant (fun j => ‖ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra‖ * D0 j + ‖ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra‖ * D2 j) j +
    iteratedDerivBoundConstant (fun j => ‖ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra‖ * D1 j + ‖ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra‖ * D3 j) j +
    iteratedDerivBoundConstant Dσ j +
    geometricSumDerivBoundConstant (fun j => ‖connectionComponentInclusion 0‖ * D0 j + ‖connectionComponentInclusion 1‖ * D1 j + ‖connectionComponentInclusion 2‖ * D2 j + ‖connectionComponentInclusion 3‖ * D3 j + ‖spinorInclusion‖ * Dσ j) j +
    geometricSumDerivBoundConstant Dm j := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine scaledDerivBoundNearOrigin_of_expWeightedDerivBounds _ R _ hR hρ₀ hρ₀1 (((connectionComponent 0).contDiff.comp_contDiffOn hvs).prodMk
      ((connectionComponent 2).contDiff.comp_contDiffOn hvs)) _ _ (coneExponent τ) _ _ _ t02 sp02 (fun w hw => ?_) (fun w hw => ?_)
      (by linarith) (by linarith) j _ (by rw [e]; unfold iteratedDerivBoundConstant at *; linarith) (by rw [e]; unfold iteratedDerivBoundConstant at *; linarith)
    · exact Prod.ext (eT w hw).1 (eT w hw).2.1
    · refine Prod.ext ?_ ?_
      · simp only [connectionComponent_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add,
          Prod.snd_add, add_zero, zero_add]
        exact (eS w hw).1
      · simp only [connectionComponent_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add,
          Prod.snd_add, add_zero, zero_add]
        exact (eS w hw).2.1
  · refine scaledDerivBoundNearOrigin_of_expWeightedDerivBounds _ R _ hR hρ₀ hρ₀1 (((connectionComponent 1).contDiff.comp_contDiffOn hvs).prodMk
      ((connectionComponent 3).contDiff.comp_contDiffOn hvs)) _ _ 0 _ _ _ t13 sp13 (fun w hw => ?_) (fun w hw => ?_)
      le_rfl le_rfl j _ (by rw [e]; unfold iteratedDerivBoundConstant at *; linarith) (by rw [e]; unfold iteratedDerivBoundConstant at *; linarith)
    · exact Prod.ext (eT w hw).2.2.1 (eT w hw).2.2.2.1
    · refine Prod.ext ?_ ?_
      · simp only [connectionComponent_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add,
          Prod.snd_add, add_zero, zero_add]
        exact (eS w hw).2.2.1
      · simp only [connectionComponent_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.fst_add,
          Prod.snd_add, add_zero, zero_add]
        exact (eS w hw).2.2.2.1
  · exact scaledDerivBoundNearOrigin_of_expWeightedDerivBounds _ R _ hR hρ₀ hρ₀1 (matterComponent.contDiff.comp_contDiffOn hvs) _ _ 0 _ _ _ ts ss
      (fun w hw => (eT w hw).2.2.2.2) (fun w hw => (eS w hw).2.2.2.2.1) le_rfl le_rfl j _
      (by rw [e]; unfold iteratedDerivBoundConstant at *; linarith) (by rw [e]; unfold iteratedDerivBoundConstant at *; linarith)
  · refine iteratedFDerivBoundedOn_of_logStrip_bounds v R _ hR hρ₀ hρ₀1 hvs _ _ spv (fun w hw => ?_) j _ fun i hi => ?_
    · rw [eq_sum_componentInclusion_add_spinorInclusion (v (Complex.exp w))]
      obtain ⟨e0, e2, e1, e3, es, -⟩ := eS w hw
      rw [e0, e1, e2, e3, es]
    · have := pow_mul_iteratedDerivBoundConstant_le spv.const_nonneg hi
      have : geometricSumDerivBoundConstant (fun j => ‖connectionComponentInclusion 0‖ * D0 j + ‖connectionComponentInclusion 1‖ * D1 j + ‖connectionComponentInclusion 2‖ * D2 j + ‖connectionComponentInclusion 3‖ * D3 j + ‖spinorInclusion‖ * Dσ j) j ≤ Cf j := by
        rw [e]; linarith
      unfold iteratedDerivBoundConstant at *; linarith
  · refine iteratedFDerivBoundedOn_of_logStrip_bounds (coordComponents (warpedMetric τ) c) R _ hR hρ₀ hρ₀1 (cAt.prodMk (cAh.prodMk (ca1.prodMk (ca3.prodMk cph))))
      _ _ sm (fun w hw => (eS w hw).2.2.2.2.2) j _ fun i hi => ?_
    have := pow_mul_iteratedDerivBoundConstant_le sm.const_nonneg hi
    have : geometricSumDerivBoundConstant Dm j ≤ Cf j := by rw [e]; linarith
    unfold iteratedDerivBoundConstant at *; linarith

instance instFactPuncturedDiscBoundsOfCylinderBounds
    [Fact CylinderFrameFormulas] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact GaugeActionCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : Fact PuncturedDiscBoundsOfCylinderBounds :=
  ⟨puncturedDiscBounds_of_cylinderBounds⟩

end MonopoleEquations
