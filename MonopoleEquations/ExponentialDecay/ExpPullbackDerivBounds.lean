import MonopoleEquations.ExponentialDecay.LeftHalfPlaneExpBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma pow_mul_iteratedFDerivNorm_le_of_exp_pullback (f : ℂ → A) (U : Set ℂ) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (F : ℂ → A) (T : Set ℂ)
    (hT : IsOpen T) (a : ℝ) (Cf : ℕ → ℝ) (hF : ExpWeightedDerivBounds T a Cf F) (heq : ∀ w ∈ T, f (Complex.exp w) = F w)
    (z : ℂ) (hz : z ≠ 0) (hzU : z ∈ U) (hzT : Complex.log z ∈ T) (j : ℕ) :
    ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ (j ! * (∑ i ∈ Finset.range (j + 1), Cf i) * logIteratedFDerivBound j ^ j) * ‖z‖ ^ a := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw : Real.exp (a * (Complex.log z).re) = ‖z‖ ^ a := by
    rw [Complex.log_re, Real.rpow_def_of_pos hz0, mul_comm]
  have key := norm_pow_mul_norm_iteratedFDeriv_le_of_comp_exp f U hU hf j ((∑ i ∈ Finset.range (j + 1), Cf i) * ‖z‖ ^ a) z hz hzU (fun i hi => by
    have e1 : iteratedFDerivNorm i (fun x => f (Complex.exp x)) (Complex.log z) = iteratedFDerivNorm i F (Complex.log z) :=
      iteratedFDerivNorm_congr_of_eqOn hT (fun w hw => heq w hw) hzT i
    have h2 := hF.iteratedFDerivNorm_le i _ hzT
    rw [hw] at h2
    show iteratedFDerivNorm i (fun x => f (Complex.exp x)) (Complex.log z) ≤ _
    rw [e1]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_sum_range Cf hF.const_nonneg hi) (Real.rpow_nonneg hz0.le a)))
  exact key.trans (le_of_eq (by ring))

end LogStripDerivativeBounds
end MonopoleEquations

namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

lemma gaugeAction_sub_referenceConfiguration_exp_eq_of_re_lt (hCF : CylinderFrameFormulas) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hGF : GaugeActionCoordFormulas) (hSA : SeedReferenceProperties) (hMZ : InterpolatedMetricFamilyProperties)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (R ρ : ℝ)
    (hR : 1 < R) (hρ : 0 < ρ) (hc : ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R)) (hk : IsSmoothUnitaryGauge (ball 0 R) k)
    (hk1 : ∀ z : ℂ, ‖z‖ ≤ ρ → k z = 1) (hAt : ∀ w ∈ leftHalfPlane (Real.log R), potentialRe (cylinderMetric τ) (toCylinderFrame c) w = 0)
    (w : ℂ) (hw : w.re < Real.log (min ρ (1 / 2))) :
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 0 =
      -(Real.exp (-(coneExponent τ) * w.re) * Real.sin w.im) • shiftedPotentialIm τ y (toCylinderFrame c) w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 2 =
      (Real.exp (-(coneExponent τ) * w.re) * Real.cos w.im) • shiftedPotentialIm τ y (toCylinderFrame c) w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 1 = firstFiberPotential (toCylinderFrame c) w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 3 = secondFiberPotential (toCylinderFrame c) w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).snd = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (spinorField (toCylinderFrame c) w) := by
  set z := Complex.exp w with hzdef
  have hm0 : 0 < min ρ (1 / 2) := lt_min hρ (by norm_num)
  have hzn : ‖z‖ = Real.exp w.re := Complex.norm_exp w
  have hzlt : ‖z‖ < min ρ (1 / 2) := by
    rw [hzn]; calc Real.exp w.re < Real.exp (Real.log (min ρ (1 / 2))) := Real.exp_lt_exp.2 hw
      _ = _ := Real.exp_log hm0
  have hzρ : ‖z‖ < ρ := lt_of_lt_of_le hzlt (min_le_left _ _)
  have hz12 : ‖z‖ ≤ 1 / 2 := (lt_of_lt_of_le hzlt (min_le_right _ _)).le
  have hR0 : (0 : ℝ) < R := by linarith
  have hwR : w ∈ leftHalfPlane (Real.log R) := by
    show w.re < Real.log R
    have : Real.log (min ρ (1 / 2)) ≤ Real.log R :=
      Real.log_le_log hm0 ((min_le_right _ _).trans (by linarith))
    linarith
  have hzU : z ∈ puncturedPlane ∩ ball 0 R := exp_mem_puncturedPlane_inter_ball hR0 hwR
  have hz0 : z ≠ 0 := Complex.exp_ne_zero w
  have hk_ev : k =ᶠ[𝓝 z] fun _ => 1 := Filter.eventuallyEq_of_mem
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hzρ) fun x hx => hk1 x (le_of_lt hx)
  have hkz : k z = 1 := hk1 z hzρ.le
  have hdt : derivAlongReal k z = 0 := by simp [derivAlongReal, hk_ev.fderiv_eq]
  have hdh : derivAlongImag k z = 0 := by simp [derivAlongImag, hk_ev.fderiv_eq]
  have hchi : radialCutoff z = 1 := (hMZ.2.1 z).2.2.1 hz12
  have hσ : Real.exp (-(warpedMetric τ).logConformalFactor z) = Real.exp (-(coneExponent τ - 1) * w.re) := by
    obtain ⟨-, -, h3, -⟩ := (hMZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z
    have h := h3 hz0 hz12
    rw [hzn, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h
    rw [Real.exp_neg, h, ← Real.exp_neg]; ring_nf
  have him : z.im / ‖z‖ ^ 2 = Real.exp (-w.re) * Real.sin w.im := by
    rw [hzn, hzdef, complex_exp_im, Real.exp_neg]; field_simp
  have hre : z.re / ‖z‖ ^ 2 = Real.exp (-w.re) * Real.cos w.im := by
    rw [hzn, hzdef, complex_exp_re, Real.exp_neg]; field_simp
  have hκ : Real.exp (-(coneExponent τ) * w.re) = Real.exp (-(coneExponent τ - 1) * w.re) * Real.exp (-w.re) := by
    rw [← Real.exp_add]; ring_nf
  obtain ⟨hcomp₀, hcomp₂, hcomp₁, vSnd, vs⟩ := gaugeAction_sub_referenceConfiguration_components hGF hSA hMZ τ hτ y c k R hc hk z hzU
  obtain ⟨cAt, cAh, ca1, ca3, cph⟩ := components_exp_eq_toCylinderFrame hCF hV τ hτ y c R hAt w hwR
  rw [hkz, hdt, hchi, hσ, one_mul, him, InfinitesimalGaugeAlgebra.adjointAction_one] at hcomp₀
  rw [hkz, hdh, hchi, hσ, one_mul, hre, InfinitesimalGaugeAlgebra.adjointAction_one] at hcomp₂
  rw [hkz, hchi, InfinitesimalGaugeAlgebra.adjointAction_one] at hcomp₁ vSnd
  rw [hkz, hchi] at vs
  simp only [ContinuousLinearMap.one_apply, zero_mul, map_zero, sub_zero, one_mul, sub_self,
    zero_smul, zero_div] at hcomp₀ hcomp₂ hcomp₁ vSnd vs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp₀, cAt, hκ]; module
  · rw [hcomp₂, cAh, hκ]; module
  · rw [hcomp₁, ca1]
  · rw [vSnd, ca3]
  · rw [vs, hV.groupAction_one, cph]; rfl

end LogStripDerivativeBounds
end MonopoleEquations
