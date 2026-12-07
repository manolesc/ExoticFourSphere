import MonopoleEquations.RadialAndCylinderGauges.BranchedFramePolarForm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace BranchedFramePolynomialLift
open PlanarFieldEquations

theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun b => Real.cos b • (1 : ℍ) + Real.sin b • quaternionMk 0 0 1 0 := by
    funext b; ext <;> simp [quaternionExpJ]
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem contDiff_rotationLift : ContDiff ℝ ∞ (fun α : ℝ => rotationLift α 1) := by
  show ContDiff ℝ ∞ (fun α : ℝ => (quaternionExpJ (-α / 2), quaternionExpJ (α / 2), (1 : GaugeAmbientAlgebra 2 2)))
  exact (contDiff_quaternionExpJ.comp (contDiff_id.neg.div_const 2)).prodMk
    ((contDiff_quaternionExpJ.comp (contDiff_id.div_const 2)).prodMk contDiff_const)

section
variable [hA : Fact FrameChangeActionProperties] [hM : Fact BranchedCoverMetricProperties] {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap}

theorem norm_threeHalvesPow (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := (hM.out.2.1 u).1

theorem rpow_two_thirds_rpow_three_halves {R : ℝ} (hR : 0 ≤ R) : (R ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = R := by
  rw [← Real.rpow_mul hR]; norm_num

theorem polynomialToBranchedFrame_eq_zero_of_norm_le (hR : 0 ≤ R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) {u : ℂ} (hu : ‖u‖ ≤ R₁ ^ (2 / 3 : ℝ)) :
    polynomialToBranchedFrame e u = 0 := by
  have : ‖threeHalvesPow u‖ ≤ R₁ := by
    rw [norm_threeHalvesPow, ← rpow_two_thirds_rpow_three_halves hR]
    exact Real.rpow_le_rpow (norm_nonneg _) hu (by norm_num)
  simp only [polynomialToBranchedFrame]; rw [he.eq_zero_of_norm_le_or_ge _ (Or.inl this), conjugate_zero]

theorem polynomialToBranchedFrame_eq_zero_of_norm_le_or_le (hR : 0 ≤ R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (u : ℂ)
    (hu : ‖u‖ ≤ R₁ ^ (2 / 3 : ℝ) ∨ R₂ ^ (2 / 3 : ℝ) ≤ ‖u‖) : polynomialToBranchedFrame e u = 0 := by
  rcases hu with hu | hu
  · exact polynomialToBranchedFrame_eq_zero_of_norm_le hR he hu
  · have : R₂ ≤ ‖threeHalvesPow u‖ := by
      rcases le_or_gt R₂ 0 with h2 | h2
      · exact h2.trans (norm_nonneg _)
      rw [norm_threeHalvesPow, ← rpow_two_thirds_rpow_three_halves h2.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg h2.le _) hu (by norm_num)
    simp only [polynomialToBranchedFrame]; rw [he.eq_zero_of_norm_le_or_ge _ (Or.inr this), conjugate_zero]

theorem polynomialToBranchedFrame_eq_conjugate_rotate (hR : 0 ≤ R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (u : ℂ) :
    polynomialToBranchedFrame e u = (polynomialToBranchedFrame e (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * u)).conjugate
      (rotationLift (2 * Real.pi / 3) 1) := by
  have h0 : ‖(0 : ℂ)‖ ≤ R₁ ^ (2 / 3 : ℝ) := by simpa using Real.rpow_nonneg hR _
  rcases eq_or_ne u 0 with rfl | hu
  · rw [mul_zero, polynomialToBranchedFrame_eq_zero_of_norm_le hR he h0, conjugate_zero]
  set v := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) * u with hv
  have hv0 : v ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hu
  have hnorm : ‖v‖ = ‖u‖ := by rw [hv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hw : u = v * Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [hv, mul_comm, ← mul_assoc, ← Complex.exp_add]; ring_nf; simp
  obtain ⟨n, hn⟩ := exists_arg_eq_add_arg_add_int_mul_two_pi hv0 hw
  rw [polynomialToBranchedFrame_eq_polarRotatedField hv0, polynomialToBranchedFrame_eq_polarRotatedField hu, hn, polarRotatedField_add_int_mul_two_pi he, hnorm, conjugate_polarRotatedField_rotationLift]
  have : 2 * Real.pi / 3 + Complex.arg u + 4 * Real.pi / 3 = Complex.arg u + (1 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [this, polarRotatedField_add_int_mul_two_pi he]

theorem contDiff_polynomialToBranchedFrame (hR : 0 < R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) : ContDiff ℝ ∞ (polynomialToBranchedFrame e) := by
  rw [contDiff_iff_contDiffAt]; intro u₀
  by_cases h0 : ‖u₀‖ < R₁ ^ (2 / 3 : ℝ)
  · have ho : IsOpen {u : ℂ | ‖u‖ < R₁ ^ (2 / 3 : ℝ)} := isOpen_lt continuous_norm continuous_const
    refine (contDiffAt_const (c := (0 : BoundedPolynomialMap))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds h0] with u hu
    exact polynomialToBranchedFrame_eq_zero_of_norm_le hR.le he (le_of_lt hu)
  · have hu0 : u₀ ≠ 0 := by
      rintro rfl; exact h0 (by simpa using Real.rpow_pos_of_pos hR _)
    set β := Complex.arg u₀
    have hC := hM.out.2.2.2 β
    have hmem : u₀ * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane := by
      have h1 := Complex.norm_mul_exp_arg_mul_I u₀
      have : u₀ * Complex.exp (-β * Complex.I) = ((‖u₀‖ : ℝ) : ℂ) := by
        conv_lhs => rw [← h1]
        rw [mul_assoc, ← Complex.exp_add]; simp [β]
      rw [this, Complex.ofReal_mem_slitPlane]; exact norm_pos_iff.mpr hu0
    have hopen := hC.isSmoothPositiveOn_source.isOpen
    have hψ : ContDiffOn ℝ ∞ (fun u => Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I)))
        {u | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane} :=
      (hC.differentiableOn.contDiffOn hopen).restrict_scalars ℝ
    have hα : ContDiffOn ℝ ∞ (fun u => rotationLift ((β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2) 1)
        {u | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane} :=
      contDiff_rotationLift.comp_contDiffOn hC.contDiffOn_arg
    have hon := (contDiff_conjugate (hA := hA)).comp_contDiffOn (hα.prodMk (he.contDiff.comp_contDiffOn hψ))
    refine (hon.contDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact polynomialToBranchedFrame_eq_conjugate_of_mem_slitPlane he β hu

theorem admissiblePerturbation_polynomialToBranchedFrame (hR : 0 < R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) :
    AdmissiblePerturbation (R₁ ^ (2 / 3 : ℝ)) (R₂ ^ (2 / 3 : ℝ)) (2 * Real.pi / 3) (polynomialToBranchedFrame e) :=
  ⟨contDiff_polynomialToBranchedFrame hR he, polynomialToBranchedFrame_eq_zero_of_norm_le_or_le hR.le he, fun u => isEquivariant_conjugate (rotationLift_mem_unitary _) (he.isEquivariant _), polynomialToBranchedFrame_eq_conjugate_rotate hR.le he⟩
end
end BranchedFramePolynomialLift
end MonopoleEquations
