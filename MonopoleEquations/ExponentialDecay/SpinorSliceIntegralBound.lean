import MonopoleEquations.ExponentialDecay.SpinorPotentialDerivBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

lemma hasDerivAt_ofReal_add_mul_I (s θ : ℝ) : HasDerivAt (fun θ : ℝ => (s : ℂ) + θ * Complex.I) Complex.I θ := by
  have h := ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).const_add (s : ℂ)
  simpa using h
lemma contDiff_verticalLine (s : ℝ) : ContDiff ℝ ∞ fun θ : ℝ => (s : ℂ) + θ * Complex.I := by
  have := (contDiff_const (c := (s : ℂ)) (𝕜 := ℝ) (n := ∞)).add
    (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I)))
  simpa using this
lemma continuous_verticalLine (s : ℝ) : Continuous fun θ : ℝ => (s : ℂ) + θ * Complex.I := by fun_prop
lemma verticalLine_mem_leftHalfPlane {s a : ℝ} (θ : ℝ) (hs : s < a) : (s : ℂ) + θ * Complex.I ∈ leftHalfPlane a := by
  simp [leftHalfPlane, hs]

section
variable {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}

lemma exists_logConformalWarpProduct_bounds (hC : CylinderChartProperties) (hZ : InterpolatedMetricFamilyProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ B, ∀ w : ℂ, w.re ≤ -1 → coneExponent τ * w.re ≤ logConformalWarpProduct (cylinderMetric τ) w ∧ logConformalWarpProduct (cylinderMetric τ) w ≤ coneExponent τ * w.re + B := by
  obtain ⟨-, hPc, hQc, -, hz⟩ := hZ.2.2.2.2.2.1 τ hτ
  obtain ⟨Bp, hBp⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hPc.continuous.continuousOn
  obtain ⟨Bq, hBq⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hQc.continuous.continuousOn
  refine ⟨Real.log (Bp * Bq), fun w hw => ?_⟩
  have hσ := (hC.1 τ hτ).2 w hw
  have hmem : Complex.exp w ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_exp, Real.exp_le_one_iff]; linarith
  have hP1 : 1 ≤ (warpedMetric τ).firstFiberWarp (Complex.exp w) := (hz (Complex.exp w)).2.2.2.2.1
  have hQ1 : 1 ≤ (warpedMetric τ).secondFiberWarp (Complex.exp w) := (hz (Complex.exp w)).2.2.2.2.2.1
  have hwarp : (warpedMetric τ).firstFiberWarp (Complex.exp w) ≤ Bp := (le_abs_self _).trans (by simpa using hBp _ hmem)
  have hQ2 : (warpedMetric τ).secondFiberWarp (Complex.exp w) ≤ Bq := (le_abs_self _).trans (by simpa using hBq _ hmem)
  have hW : logConformalWarpProduct (cylinderMetric τ) w = coneExponent τ * w.re + Real.log ((warpedMetric τ).firstFiberWarp (Complex.exp w) * (warpedMetric τ).secondFiberWarp (Complex.exp w)) := by
    simp only [logConformalWarpProduct, WarpedMetric.fiberWarpProduct]; rw [hσ]; rfl
  rw [hW]
  have h1 : 0 ≤ Real.log ((warpedMetric τ).firstFiberWarp (Complex.exp w) * (warpedMetric τ).secondFiberWarp (Complex.exp w)) :=
    Real.log_nonneg (by nlinarith)
  have h2 : Real.log ((warpedMetric τ).firstFiberWarp (Complex.exp w) * (warpedMetric τ).secondFiberWarp (Complex.exp w)) ≤ Real.log (Bp * Bq) :=
    Real.log_le_log (by nlinarith) (mul_le_mul hwarp hQ2 (by linarith) (by linarith))
  constructor <;> linarith

lemma sliceSqNormIntegral_le_twistedDerivAlongImag (hGA : SpinorSpectralGap) (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hCF : CylinderFrameFormulas)
    (hu : IsHalfCylinderSolution t₀ t' τ y u) (hG : AdmissibleExponentsAt τ y) (s : ℝ) (hs : s < 0) :
    (coneExponent τ / 2) ^ 2 * sliceSqNormIntegral (rescaledSpinor τ u) s ≤ sliceSqNormIntegral (twistedDerivAlongImag (infinitesimalRepresentation (torusVector y)) (rescaledSpinor τ u)) s := by
  set φ : ℝ → MatterSpace := fun θ => rescaledSpinor τ u ((s : ℂ) + θ * Complex.I) with hφ
  have hsm : ContDiffOn ℝ ∞ (rescaledSpinor τ u) (leftHalfPlane 0) := (contDiffOn_rescaledSpinor hC hτ hu).mono (leftHalfPlane_mono (by norm_num))
  have hc : ContDiff ℝ 1 φ :=
    ((hsm.comp_contDiff (f := fun θ : ℝ => (s : ℂ) + θ * Complex.I) (contDiff_verticalLine s)
      (fun θ => verticalLine_mem_leftHalfPlane θ hs))).of_le (by exact_mod_cast natCast_le_infty 1)
  have hper : ∀ θ, φ θ = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (φ (θ + Real.pi)) := by
    intro θ
    have := isTwistPeriodic_rescaledSpinor hCF hτ hu ((s : ℂ) + θ * Complex.I) (verticalLine_mem_leftHalfPlane θ hs)
    simp only [hφ, twistOperator, ContinuousLinearMap.neg_apply] at this ⊢
    rw [this]; congr 3; push_cast; ring
  have hder : ∀ θ, deriv φ θ = derivAlongImag (rescaledSpinor τ u) ((s : ℂ) + θ * Complex.I) := by
    intro θ
    have hd : DifferentiableAt ℝ (rescaledSpinor τ u) ((s : ℂ) + θ * Complex.I) :=
      (hsm.contDiffAt ((isOpen_leftHalfPlane _).mem_nhds (verticalLine_mem_leftHalfPlane θ hs))).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_ofReal_add_mul_I s θ)).deriv
  have h := hGA τ y hG φ hc hper
  simp only [sliceSqNormIntegral, twistedDerivAlongImag]
  refine h.trans (le_of_eq ?_)
  congr 1; funext θ; rw [hder θ]
end

end SpinorFieldDecay
end MonopoleEquations

namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay
section
variable {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}

lemma norm_rescaledSpinor (w : ℂ) : ‖rescaledSpinor τ u w‖ = Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) * ‖spinorField u w‖ := by
  simp [rescaledSpinor, norm_smul, abs_of_pos (Real.exp_pos _)]

lemma exists_sliceSqNormIntegral_spinorField_le (hE : FieldEquationsCoordFormulas) (hC : CylinderChartProperties) (hCF : CylinderFrameFormulas) (hGA : SpinorSpectralGap) (hCD : SharpDecayOnHalfCylinder) (hZ : InterpolatedMetricFamilyProperties)
    (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (hL : RepresentationBracketIdentities) (hAA : FrameChangeActionProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hu : IsHalfCylinderSolution t₀ t' τ y u) (hG : AdmissibleExponentsAt τ y) {CA : ℕ → ℝ} (hA : ExpBoundedOnLeftHalfPlane (coneExponent τ) 0 CA (shiftedPotentialIm τ y u)) :
    ∃ Cd, ∀ s ≤ -2, sliceSqNormIntegral (spinorField u) s ≤ Cd := by
  obtain ⟨C0, -, -, hph⟩ := hu.exists_expBoundedOnLeftHalfPlane
  obtain ⟨hκ1, hκ2⟩ := two_div_three_le_coneExponent_and_le_one hτ
  obtain ⟨B, hB⟩ := exists_logConformalWarpProduct_bounds hC hZ hτ
  obtain ⟨K0, hK0, hZ0⟩ := iteratedFDerivNorm_rescaledSpinorPotential_le hC hτ hu hA 0
  obtain ⟨K1, hK1, hZ1⟩ := iteratedFDerivNorm_rescaledSpinorPotential_le hC hτ hu hA 1
  set Kf := |C0 0| * Real.exp (B / 2) with hKfdef
  have hKf : 0 ≤ Kf := by positivity
  obtain ⟨hTw, hnJ⟩ := isCompatibleTwist_and_twistOperator_comm_imaginaryUnitAction hV hL hAA y
  have hs0 : leftHalfPlane 0 ⊆ leftHalfPlane (1 / 2) := leftHalfPlane_mono (by norm_num)
  have hbd : ∀ w ∈ leftHalfPlane (-1), ‖rescaledSpinorPotential τ y u w‖ ≤ (K0 + K1 + Kf) * Real.exp (w.re / 2) ∧
      ‖derivAlongReal (rescaledSpinorPotential τ y u) w‖ ≤ (K0 + K1 + Kf) * Real.exp (w.re / 2) ∧ ‖rescaledSpinor τ u w‖ ≤ K0 + K1 + Kf := by
    intro w hw
    have hw' : w.re < -1 := hw
    have ep := Real.exp_pos (w.re / 2)
    refine ⟨?_, ?_, ?_⟩
    · have := hZ0 w hw'; rw [iteratedFDerivNorm, norm_iteratedFDeriv_zero] at this; nlinarith
    · have h1 := hZ1 w hw'
      rw [iteratedFDerivNorm, norm_iteratedFDeriv_one] at h1
      have h2 : ‖derivAlongReal (rescaledSpinorPotential τ y u) w‖ ≤ ‖fderiv ℝ (rescaledSpinorPotential τ y u) w‖ := by
        simp only [derivAlongReal]
        calc _ ≤ ‖fderiv ℝ (rescaledSpinorPotential τ y u) w‖ * ‖(1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = _ := by simp
      nlinarith
    · have hΦ : ‖spinorField u w‖ ≤ |C0 0| * Real.exp (-(coneExponent τ / 2) * w.re) := by
        have := hph 0 w (by linarith); rw [iteratedFDerivNorm, norm_iteratedFDeriv_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
      have hEx : Real.exp (logConformalWarpProduct (cylinderMetric τ) w / 2) ≤ Real.exp ((coneExponent τ * w.re + B) / 2) :=
        Real.exp_le_exp.2 (by linarith [(hB w hw'.le).2])
      rw [norm_rescaledSpinor]
      calc _ ≤ Real.exp ((coneExponent τ * w.re + B) / 2) * (|C0 0| * Real.exp (-(coneExponent τ / 2) * w.re)) :=
            mul_le_mul hEx hΦ (norm_nonneg _) (Real.exp_pos _).le
        _ = |C0 0| * (Real.exp ((coneExponent τ * w.re + B) / 2) * Real.exp (-(coneExponent τ / 2) * w.re)) := by ring
        _ = Kf := by rw [← Real.exp_add, hKfdef]; congr 2; ring
        _ ≤ _ := by linarith
  obtain ⟨Cd, hCd⟩ := hCD MatterSpace (imaginaryUnitAction 1) (infinitesimalRepresentation (torusVector y)) twistOperator (coneExponent τ / 2) (K0 + K1 + Kf) (rescaledSpinor τ u) (rescaledSpinorPotential τ y u)
    hTw hnJ (by linarith) (by linarith) ((contDiffOn_rescaledSpinor hC hτ hu).mono hs0) ((contDiffOn_rescaledSpinorPotential hC hτ hu).mono hs0)
    (isTwistPeriodic_rescaledSpinor hCF hτ hu) (fun w hw => derivAlongReal_rescaledSpinor_eq hE hC hτ hu (hs0 hw)) hbd (sliceSqNormIntegral_le_twistedDerivAlongImag hGA hC hτ hCF hu hG)
  refine ⟨Cd, fun s hs => ?_⟩
  have hcd := hCd s hs
  have hpt : ∀ θ : ℝ, ‖spinorField u ((s : ℂ) + θ * Complex.I)‖ ^ 2 ≤
      Real.exp (-(coneExponent τ) * s) * ‖rescaledSpinor τ u ((s : ℂ) + θ * Complex.I)‖ ^ 2 := by
    intro θ
    have hre : ((s : ℂ) + θ * Complex.I).re = s := by simp
    have hl := (hB ((s : ℂ) + θ * Complex.I) (by rw [hre]; linarith)).1
    rw [hre] at hl
    have he2 : Real.exp (logConformalWarpProduct (cylinderMetric τ) ((s : ℂ) + θ * Complex.I) / 2) ^ 2 =
        Real.exp (logConformalWarpProduct (cylinderMetric τ) ((s : ℂ) + θ * Complex.I)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hge := Real.exp_le_exp.2 hl
    have hprod : Real.exp (-(coneExponent τ) * s) * Real.exp (coneExponent τ * s) = 1 := by
      rw [← Real.exp_add]; simp
    rw [norm_rescaledSpinor, mul_pow, he2]
    have e0 := Real.exp_pos (-(coneExponent τ) * s)
    have q0 := sq_nonneg ‖spinorField u ((s : ℂ) + θ * Complex.I)‖
    nlinarith [mul_le_mul_of_nonneg_left hge e0.le]
  have c1 : Continuous fun θ : ℝ => ‖spinorField u ((s : ℂ) + θ * Complex.I)‖ ^ 2 :=
    ((contDiffOn_spinorField hu).continuousOn.comp_continuous (continuous_verticalLine s)
      (fun θ => verticalLine_mem_leftHalfPlane θ (by linarith : s < 1 / 2))).norm.pow 2
  have c2 : Continuous fun θ : ℝ => Real.exp (-(coneExponent τ) * s) * ‖rescaledSpinor τ u ((s : ℂ) + θ * Complex.I)‖ ^ 2 :=
    continuous_const.mul (((contDiffOn_rescaledSpinor hC hτ hu).continuousOn.comp_continuous (continuous_verticalLine s)
      (fun θ => verticalLine_mem_leftHalfPlane θ (by linarith : s < 1 / 2))).norm.pow 2)
  calc sliceSqNormIntegral (spinorField u) s ≤ ∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (-(coneExponent τ) * s) * ‖rescaledSpinor τ u ((s : ℂ) + θ * Complex.I)‖ ^ 2 :=
        intervalIntegral.integral_mono_on Real.pi_pos.le (c1.intervalIntegrable _ _)
          (c2.intervalIntegrable _ _) (fun θ _ => hpt θ)
    _ = Real.exp (-(coneExponent τ) * s) * sliceSqNormIntegral (rescaledSpinor τ u) s := by
        rw [intervalIntegral.integral_const_mul]; rfl
    _ ≤ Real.exp (-(coneExponent τ) * s) * (Cd * Real.exp (2 * (coneExponent τ / 2) * s)) :=
        mul_le_mul_of_nonneg_left hcd (Real.exp_pos _).le
    _ = Cd * (Real.exp (-(coneExponent τ) * s) * Real.exp (2 * (coneExponent τ / 2) * s)) := by ring
    _ = Cd := by rw [← Real.exp_add]; ring_nf; simp
end
end SpinorFieldDecay
end MonopoleEquations
