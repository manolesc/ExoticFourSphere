import MonopoleEquations.RadialAndCylinderGauges.RescaledCutoffDerivBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations RescaledCutoffDerivBounds

theorem scaledDerivBigO_iff_expBound [Fact CylinderChartProperties] : ScaledDerivBigOIffExpBound := by
  intro A _ _ _ a ρ f hρ hf
  obtain ⟨K, hK⟩ := (Fact.out : CylinderChartProperties).2.2 a
  have hg := contDiffOn_rescaledCutoff ρ f hρ hf
  constructor
  · rintro ⟨-, hT⟩
    choose C hC using hT
    let D : ℕ → ℝ := fun j => C j * ρ ^ a
    have htip : ∀ j, ScaledDerivBoundNearOrigin a j (cumulativeAbsSum D j) (rescaledCutoff ρ f) := by
      intro j z hz0 hz1
      have hzlt : ‖z‖ < 5 / 4 := by linarith
      rw [iteratedFDerivNorm_rescaledCutoff_eq ρ f j z hzlt]
      have h1 := iteratedFDerivNorm_comp_smul_le f ρ hρ.ne' j z
      have hρz : ‖ρ • z‖ = ρ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
      have h2 := hC j (ρ • z) (smul_ne_zero hρ.ne' hz0) (by rw [hρz]; nlinarith [norm_nonneg z])
      rw [hρz] at h2
      have hza : 0 ≤ ‖z‖ ^ a := Real.rpow_nonneg (norm_nonneg _) _
      calc ‖z‖ ^ j * iteratedFDerivNorm j (fun x => f (ρ • x)) z ≤ ‖z‖ ^ j * (|ρ| ^ j * iteratedFDerivNorm j f (ρ • z)) := by gcongr
        _ = (ρ * ‖z‖) ^ j * iteratedFDerivNorm j f (ρ • z) := by rw [abs_of_pos hρ, mul_pow]; ring
        _ ≤ C j * (ρ * ‖z‖) ^ a := h2
        _ = D j * ‖z‖ ^ a := by simp only [D]; rw [Real.mul_rpow hρ.le (norm_nonneg _)]; ring
        _ ≤ cumulativeAbsSum D j * ‖z‖ ^ a := mul_le_mul_of_nonneg_right (le_cumulativeAbsSum D j) hza
    have hcyl := (hK A (rescaledCutoff ρ f) (cumulativeAbsSum D) hg (cumulativeAbsSum_monotone D)).1 htip
    refine ⟨fun j => K j * cumulativeAbsSum D j * Real.exp (-(a * Real.log ρ)), fun j w hw => ?_⟩
    rw [iteratedFDerivNorm_comp_exp_eq_rescaledCutoff ρ f hρ j w hw]
    have h3 := hcyl j (w - Real.log ρ) (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith)
    calc _ ≤ K j * cumulativeAbsSum D j * Real.exp (a * (w - Real.log ρ).re) := h3
      _ = _ := by
        rw [Complex.sub_re, Complex.ofReal_re, show a * (w.re - Real.log ρ) = -(a * Real.log ρ) + a * w.re by ring,
          Real.exp_add]; ring
  · rintro ⟨C, hC⟩
    refine ⟨hf, fun j => ?_⟩
    let D : ℕ → ℝ := fun j => C j * Real.exp (a * Real.log ρ)
    have hcyl : ExpBoundedOnLeftHalfPlane a 0 (cumulativeAbsSum D) (fun v => rescaledCutoff ρ f (Complex.exp v)) := by
      intro j w hw
      rw [iteratedFDerivNorm_rescaledCutoff_comp_exp_eq ρ f hρ j w hw]
      have h1 := hC j (w + Real.log ρ) (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
      calc _ ≤ C j * Real.exp (a * (w + Real.log ρ).re) := h1
        _ = D j * Real.exp (a * w.re) := by
            simp only [D, Complex.add_re, Complex.ofReal_re]
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ cumulativeAbsSum D j * Real.exp (a * w.re) :=
            mul_le_mul_of_nonneg_right (le_cumulativeAbsSum D j) (Real.exp_pos _).le
    have htip := (hK A (rescaledCutoff ρ f) (cumulativeAbsSum D) hg (cumulativeAbsSum_monotone D)).2 hcyl j
    refine ⟨K j * cumulativeAbsSum D j * ρ⁻¹ ^ a, fun z hz0 hzρ => ?_⟩
    have hnz' : ‖ρ⁻¹ • z‖ = ρ⁻¹ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    have hz'0 : ρ⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero hρ.ne') hz0
    have hz'1 : ‖ρ⁻¹ • z‖ ≤ 1 := by rw [hnz', inv_mul_le_iff₀ hρ]; linarith
    have h1 := htip (ρ⁻¹ • z) hz'0 hz'1
    rw [iteratedFDerivNorm_rescaledCutoff_eq ρ f j _ (by linarith)] at h1
    have h2 : iteratedFDerivNorm j f z ≤ |ρ⁻¹| ^ j * iteratedFDerivNorm j (fun y => f (ρ • y)) (ρ⁻¹ • z) := by
      have := iteratedFDerivNorm_comp_smul_le (fun y => f (ρ • y)) ρ⁻¹ (inv_ne_zero hρ.ne') j z
      simpa only [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul] using this
    calc ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ ‖z‖ ^ j * (|ρ⁻¹| ^ j * iteratedFDerivNorm j (fun y => f (ρ • y)) (ρ⁻¹ • z)) := by gcongr
      _ = ‖ρ⁻¹ • z‖ ^ j * iteratedFDerivNorm j (fun y => f (ρ • y)) (ρ⁻¹ • z) := by
          rw [hnz', abs_of_pos (inv_pos.2 hρ), mul_pow]; ring
      _ ≤ K j * cumulativeAbsSum D j * ‖ρ⁻¹ • z‖ ^ a := h1
      _ = K j * cumulativeAbsSum D j * ρ⁻¹ ^ a * ‖z‖ ^ a := by
          rw [hnz', Real.mul_rpow (inv_nonneg.2 hρ.le) (norm_nonneg _)]; ring

instance instFactScaledDerivBigOIffExpBound [Fact CylinderChartProperties] : Fact ScaledDerivBigOIffExpBound := ⟨scaledDerivBigO_iff_expBound⟩

end MonopoleEquations
