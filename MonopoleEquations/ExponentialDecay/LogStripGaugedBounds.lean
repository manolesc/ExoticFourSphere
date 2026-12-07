import MonopoleEquations.ExponentialDecay.GaugedComponentDecay
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

def cutoffExpWeight (τ : ℝ) (w : ℂ) : ℝ := Real.exp ((1 - coneExponent τ) * radialCutoff (Complex.exp w) * w.re)

def logStrip (ρ₀ R : ℝ) : Set ℂ := {w | Real.log ρ₀ - 1 < w.re ∧ w.re < Real.log R}

lemma isOpen_logStrip (ρ₀ R : ℝ) : IsOpen (logStrip ρ₀ R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

lemma logStrip_subset_leftHalfPlane (ρ₀ R : ℝ) : logStrip ρ₀ R ⊆ leftHalfPlane (Real.log R) := fun _ hw => hw.2

lemma expWeightedDerivBounds_gaugedComponents_logStrip (hCF : CylinderFrameFormulas) (hMZ : InterpolatedMetricFamilyProperties) (hSA : SeedReferenceProperties) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (Y s₁ ρ₀ : ℝ) (hs₁ : 0 < s₁)
    (hρ₀ : 0 < ρ₀) (C' : ℕ → ℝ) : ∃ D0 D2 D1 D3 Dψ Dm : ℕ → ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (y : Fin 4 → ℝ)
    (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (R : ℝ), ‖y‖ ≤ Y → 1 < R → R ≤ Real.exp s₁ →
    ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R) → IsSmoothUnitaryGauge (ball 0 R) k → (∀ j, IteratedFDerivBoundedOn j (C' j) k (ball 0 R)) →
    ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) s₁ C' (shiftedPotentialIm τ y (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (fiberPotentials (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (spinorField (toCylinderFrame c)) →
    ExpWeightedDerivBounds (logStrip ρ₀ R) 0 D0 (fun w => cutoffExpWeight τ w • gaugedReComponent τ y c k w) ∧ ExpWeightedDerivBounds (logStrip ρ₀ R) 0 D2 (fun w => cutoffExpWeight τ w • gaugedImComponent τ y c k w) ∧
    ExpWeightedDerivBounds (logStrip ρ₀ R) 0 D1 (gaugedFirstFiberPotential c k) ∧ ExpWeightedDerivBounds (logStrip ρ₀ R) 0 D3 (gaugedSecondFiberPotential c k) ∧
    ExpWeightedDerivBounds (logStrip ρ₀ R) 0 Dψ (gaugedSpinor c k) ∧ ExpWeightedDerivBounds (logStrip ρ₀ R) 0 Dm (cylinderComponents τ y c) := by
  obtain ⟨C0, C2, C1, C3, Cs, Cm, hN⟩ := expWeightedDerivBounds_gaugedComponents_decay hCF hMZ hSA hV Y s₁ hs₁ C'
  obtain ⟨M, -, -, -, rχ⟩ := exists_referenceConfiguration_terms hMZ hSA
  set H₀ : ℝ := |Real.log ρ₀ - 1| + s₁ + 1 with hH₀
  obtain ⟨CE, hE⟩ := exists_expWeightedDerivBounds_comp Real.exp Real.contDiff_exp H₀
    (bilinearDerivConstant ‖ContinuousLinearMap.mul ℝ ℝ‖ (expPullbackConstant s₁ M) (fun _ => H₀))
  exact ⟨_, _, _, _, _, _, fun τ hτ y c k R hy hR hRs hc hk hkC hAp hbb hph => by
    have hR0 : (0 : ℝ) < R := by linarith
    have hS := isOpen_logStrip ρ₀ R
    have hSH := logStrip_subset_leftHalfPlane ρ₀ R
    obtain ⟨w0, w2, w1, w3, ws, wm⟩ := hN τ hτ y c k R hy hR hRs hc hk hkC hAp hbb hph
    have hrw : ∀ w ∈ logStrip ρ₀ R, Real.exp (-1 * w.re) ≤ Real.exp (1 - Real.log ρ₀) * Real.exp (0 * w.re) :=
      fun w hw => by rw [zero_mul, Real.exp_zero, mul_one]; exact Real.exp_le_exp.2 (by linarith [hw.1])
    have hK0 := (Real.exp_pos (1 - Real.log ρ₀)).le
    have hreS : ∀ w ∈ logStrip ρ₀ R, |w.re| ≤ H₀ := fun w hw => by
      have h1 := hw.1
      have h2 : w.re ≤ s₁ := re_le_of_mem_leftHalfPlane_log hR0 hRs w hw.2
      rw [abs_le]; constructor
      · have := neg_abs_le (Real.log ρ₀ - 1); linarith
      · linarith [abs_nonneg (Real.log ρ₀ - 1)]
    obtain ⟨k0, k1⟩ := coneExponent_mem_Icc hτ
    have wχ := (rχ.comp_exp_leftHalfPlane s₁ R hR0 hRs).mono_set hSH
    have wre := expWeightedDerivBounds_re (S := logStrip ρ₀ R) H₀ (by linarith [abs_nonneg (Real.log ρ₀ - 1)]) hreS
    have wcr := wχ.bilinear_comp hS wre (ContinuousLinearMap.mul ℝ ℝ)
    have hL : ‖(1 - coneExponent τ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ)
      nlinarith
    have wh0 := (wcr.of_exponent_eq (b := 0) (by ring)).continuousLinearMap_comp hS ((1 - coneExponent τ) • ContinuousLinearMap.id ℝ ℝ)
    have wh : ExpWeightedDerivBounds (logStrip ρ₀ R) 0 (bilinearDerivConstant ‖ContinuousLinearMap.mul ℝ ℝ‖ (expPullbackConstant s₁ M) (fun _ => H₀))
        (fun w => (1 - coneExponent τ) * radialCutoff (Complex.exp w) * w.re) :=
      (wh0.mono_bound fun j => mul_le_of_le_one_left (wcr.const_nonneg j) hL).of_eqOn hS fun w _ => by simp; ring
    have hhb : ∀ w ∈ logStrip ρ₀ R, ‖(1 - coneExponent τ) * radialCutoff (Complex.exp w) * w.re‖ ≤ H₀ := fun w hw => by
      have hc0 := (hMZ.2.1 (Complex.exp w)).1
      have hc1 := (hMZ.2.1 (Complex.exp w)).2.1
      have := hreS w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - coneExponent τ),
        abs_of_nonneg hc0]
      have h3 : (1 - coneExponent τ) * radialCutoff (Complex.exp w) ≤ 1 := by nlinarith
      have h4 : 0 ≤ (1 - coneExponent τ) * radialCutoff (Complex.exp w) := by nlinarith
      calc (1 - coneExponent τ) * radialCutoff (Complex.exp w) * |w.re| ≤ 1 * |w.re| :=
            mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ ≤ H₀ := by linarith
    have wE : ExpWeightedDerivBounds (logStrip ρ₀ R) 0 CE (cutoffExpWeight τ) := (hE _ _ hS wh hhb).of_eqOn hS fun w _ => rfl
    have r0 := ((w0.mono_set hSH).mono_weight hK0 hrw)
    have r2 := ((w2.mono_set hSH).mono_weight hK0 hrw)
    exact ⟨((wE.bilinear_comp hS r0 (ContinuousLinearMap.lsmul ℝ ℝ)).of_exponent_eq (b := 0) (by ring)).of_eqOn hS fun w _ => rfl,
      ((wE.bilinear_comp hS r2 (ContinuousLinearMap.lsmul ℝ ℝ)).of_exponent_eq (b := 0) (by ring)).of_eqOn hS fun w _ => rfl,
      (w1.mono_set hSH).mono_weight hK0 hrw, (w3.mono_set hSH).mono_weight hK0 hrw, (ws.mono_set hSH).mono_weight hK0 hrw,
      (wm.mono_set hSH).mono_weight hK0 hrw⟩⟩

lemma gaugeAction_sub_referenceConfiguration_exp_eq_gauged (hCF : CylinderFrameFormulas) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hGF : GaugeActionCoordFormulas) (hSA : SeedReferenceProperties) (hMZ : InterpolatedMetricFamilyProperties)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (R : ℝ)
    (hR : 1 < R) (hc : ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R)) (hk : IsSmoothUnitaryGauge (ball 0 R) k)
    (hAt : ∀ w ∈ leftHalfPlane (Real.log R), potentialRe (cylinderMetric τ) (toCylinderFrame c) w = 0) (w : ℂ) (hw : w ∈ leftHalfPlane (Real.log R)) :
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 0 = cutoffExpWeight τ w • gaugedReComponent τ y c k w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 2 = cutoffExpWeight τ w • gaugedImComponent τ y c k w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 1 = gaugedFirstFiberPotential c k w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).fst 3 = gaugedSecondFiberPotential c k w ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) (Complex.exp w)).snd = gaugedSpinor c k w ∧
    coordComponents (warpedMetric τ) c (Complex.exp w) = cylinderComponents τ y c w := by
  set z := Complex.exp w with hzdef
  have hR0 : (0 : ℝ) < R := by linarith
  have hzU : z ∈ puncturedPlane ∩ ball 0 R := exp_mem_puncturedPlane_inter_ball hR0 hw
  have hzn : ‖z‖ = Real.exp w.re := Complex.norm_exp w
  have hσ : Real.exp (-(warpedMetric τ).logConformalFactor z) = cutoffExpWeight τ w := by
    have e1 : (warpedMetric τ).logConformalFactor z = (coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖ := rfl
    rw [e1, hzn, Real.log_exp, cutoffExpWeight]; congr 1; ring
  have him : radialCutoff z * z.im / ‖z‖ ^ 2 = radialCutoff z * (Real.exp (-w.re) * Real.sin w.im) := by
    rw [hzn, hzdef, complex_exp_im, Real.exp_neg]; field_simp
  have hre : radialCutoff z * z.re / ‖z‖ ^ 2 = radialCutoff z * (Real.exp (-w.re) * Real.cos w.im) := by
    rw [hzn, hzdef, complex_exp_re, Real.exp_neg]; field_simp
  obtain ⟨hcomp₀, hcomp₂, hcomp₁, vSnd, vs⟩ := gaugeAction_sub_referenceConfiguration_components hGF hSA hMZ τ hτ y c k R hc hk z hzU
  obtain ⟨cAt, cAh, ca1, ca3, cph⟩ := components_exp_eq_toCylinderFrame hCF hV τ hτ y c R hAt w hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp₀, hσ, him, cAt]; rfl
  · rw [hcomp₂, hσ, hre, cAh]; rfl
  · rw [hcomp₁, ca1]; rfl
  · rw [vSnd, ca3]; rfl
  · rw [vs, cph]; rfl
  · show (potentialRe (warpedMetric τ) c z, potentialIm (warpedMetric τ) c z, firstFiberPotential c z, secondFiberPotential c z, spinorField c z) = cylinderComponents τ y c w
    rw [cAt, cAh, ca1, ca3, cph]; rfl

end LogStripDerivativeBounds
end MonopoleEquations
