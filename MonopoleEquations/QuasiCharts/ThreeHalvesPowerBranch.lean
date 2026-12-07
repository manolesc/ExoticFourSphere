import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverChartLift
open TubeModelGeometry

theorem realFourSpace_ext_of_evenCoordsToComplex_eq {x y : RealFourSpace} (h : evenCoordsToComplex x = evenCoordsToComplex y) (h1 : x 1 = y 1) (h3 : x 3 = y 3) : x = y := by
  have h0 : x 0 = y 0 := congrArg Complex.re h
  have h2 : x 2 = y 2 := congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem evenCoordsToComplex_adaptedChartLift (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) : evenCoordsToComplex (adaptedChartLift k l ε β x) = modelCoordinateInv (threeHalvesPowBranch β x) := by
  apply Complex.ext <;> simp [evenCoordsToComplex, adaptedChartLift]

@[simp] theorem adaptedChartLift_apply_one (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) :
    adaptedChartLift k l ε β x 1 = x 1 / l + k * argBranch β x - 2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (threeHalvesPowBranch β x)) := by simp [adaptedChartLift]

@[simp] theorem adaptedChartLift_apply_three (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) : adaptedChartLift k l ε β x 3 = x 3 / ε := by simp [adaptedChartLift]

theorem branchedCoverMap_adaptedChartLift (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) : branchedCoverMap (adaptedChartLift k l ε β x) =
    ((Circle.exp (x 3 / ε), Circle.exp (x 1 / l + k * argBranch β x - 2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (threeHalvesPowBranch β x)))),
      (modelCoordinateInv (threeHalvesPowBranch β x) / invTubeRadius) ^ 2) := by
  simp only [branchedCoverMap, adaptedChartMap, evenCoordsToComplex_adaptedChartLift, adaptedChartLift_apply_one, adaptedChartLift_apply_three]

section
variable [Fact BranchedCoverMetricProperties]

theorem threeHalvesPow_sq (u : ℂ) : PlanarFieldEquations.threeHalvesPow u ^ 2 = u ^ 3 := ((Fact.out : BranchedCoverMetricProperties).2.1 u).2.1

theorem threeHalvesPowBranch_sq (β : ℝ) (x : RealFourSpace) : threeHalvesPowBranch β x ^ 2 = evenCoordsToComplex x ^ 3 := by
  have h := threeHalvesPow_sq (evenCoordsToComplex x * Complex.exp (-β * Complex.I))
  have he : Complex.exp (3 / 2 * β * Complex.I) ^ 2 * Complex.exp (-β * Complex.I) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2; push_cast; ring
  simp only [threeHalvesPowBranch, mul_pow, h]
  linear_combination (evenCoordsToComplex x ^ 3) * he

theorem threeHalvesPowBranch_ne_zero {β : ℝ} {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) : threeHalvesPowBranch β x ≠ 0 := by
  intro h; have := threeHalvesPowBranch_sq β x; rw [h] at this; exact hx (by simpa using this.symm)

theorem norm_threeHalvesPowBranch (β : ℝ) (x : RealFourSpace) : ‖threeHalvesPowBranch β x‖ = DeckPeriodicTubeSolutions.threeHalvesRadius x := by
  have h1 : ‖threeHalvesPowBranch β x‖ ^ 2 = ‖evenCoordsToComplex x‖ ^ 3 := by rw [← norm_pow, threeHalvesPowBranch_sq, norm_pow]
  have h2 : ‖PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x)‖ ^ 2 = ‖evenCoordsToComplex x‖ ^ 3 := by rw [← norm_pow, threeHalvesPow_sq, norm_pow]
  show ‖threeHalvesPowBranch β x‖ = ‖PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x)‖
  nlinarith [norm_nonneg (threeHalvesPowBranch β x), norm_nonneg (PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x))]

theorem complex_eq_or_eq_neg_of_sq_eq_sq {a b : ℂ} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.1 h

theorem threeHalvesPowBranch_eq_or_eq_neg (β β' : ℝ) (x : RealFourSpace) : threeHalvesPowBranch β x = threeHalvesPowBranch β' x ∨ threeHalvesPowBranch β x = -threeHalvesPowBranch β' x :=
  complex_eq_or_eq_neg_of_sq_eq_sq (by rw [threeHalvesPowBranch_sq, threeHalvesPowBranch_sq])

theorem threeHalvesPowBranch_zero (x : RealFourSpace) : threeHalvesPowBranch 0 x = PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x) := by simp [threeHalvesPowBranch]
end

theorem argBranch_zero (x : RealFourSpace) : argBranch 0 x = Complex.arg (evenCoordsToComplex x) := by simp [argBranch]

theorem coe_arg_exp_mul_I (θ : ℝ) : ((Complex.exp (θ * Complex.I)).arg : Real.Angle) = θ := by
  rw [Complex.arg_exp_mul_I]
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨-toIocDiv Real.two_pi_pos (-π) θ, ?_⟩
  rw [toIocMod_sub_self]; push_cast; ring

theorem exists_argBranch_eq_arg_add_two_pi_mul (β : ℝ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    ∃ m : ℤ, argBranch β x = Complex.arg (evenCoordsToComplex x) + 2 * π * m := by
  have hE : Complex.exp (-β * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h : (argBranch β x : Real.Angle) = (Complex.arg (evenCoordsToComplex x) : Real.Angle) := by
    have h2 := coe_arg_exp_mul_I (-β)
    push_cast at h2
    rw [argBranch, Real.Angle.coe_add, Complex.arg_mul_coe_angle hx hE, h2, Real.Angle.coe_neg]
    abel
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  exact ⟨m, by linarith⟩

theorem evenPlaneRotation_apply (α : ℝ) (v : RealFourSpace) : evenPlaneRotation α v = WithLp.toLp 2
    ![Real.cos α * v 0 - Real.sin α * v 2, v 1, Real.sin α * v 0 + Real.cos α * v 2, v 3] := by
  ext i; fin_cases i <;> simp [evenPlaneRotation]

theorem evenPlaneRotation_comp (a b : ℝ) : evenPlaneRotation a ∘L evenPlaneRotation b = evenPlaneRotation (a + b) := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [evenPlaneRotation_apply, Real.cos_add, Real.sin_add] <;> ring

theorem evenPlaneRotation_congr {a b : ℝ} (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) :
    evenPlaneRotation a = evenPlaneRotation b := by simp only [evenPlaneRotation, hc, hs]

theorem evenPlaneRotation_zero : evenPlaneRotation 0 = ContinuousLinearMap.id ℝ RealFourSpace := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext i; fin_cases i <;> simp [evenPlaneRotation_apply]

theorem normalizesComplexStructure_evenPlaneRotation_pi_mul_int [Fact ModelDataCompatibility] (m : ℤ) : NormalizesComplexStructure (evenPlaneRotation (π * m)) := by
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
  · have e : π * ((2 * n : ℤ) : ℝ) = 0 + n * (2 * π) := by push_cast; ring
    rw [e, evenPlaneRotation_congr (Real.cos_add_int_mul_two_pi 0 n) (Real.sin_add_int_mul_two_pi 0 n), evenPlaneRotation_zero]
    exact Or.inl fun v => rfl
  · have e : π * ((2 * n + 1 : ℤ) : ℝ) = π + n * (2 * π) := by push_cast; ring
    rw [e, evenPlaneRotation_congr (Real.cos_add_int_mul_two_pi π n) (Real.sin_add_int_mul_two_pi π n)]
    exact ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.2.2 0).2.2.1.2.2 trivial

theorem leftRightMulCLM_spinFrameChange [Fact ModelDataCompatibility] (u : ℂ) :
    leftRightMulCLM (DeckPeriodicTubeSolutions.spinFrameChange u).1 (DeckPeriodicTubeSolutions.spinFrameChange u).2.1 = evenPlaneRotation (-(Complex.arg u / 2)) :=
  ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.2.2 (Complex.arg u / 2)).2.2.2

theorem normalizesComplexStructure_rotation_comp_spinFrameChange [Fact ModelDataCompatibility] (β : ℝ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) :
    NormalizesComplexStructure (evenPlaneRotation (argBranch β x / 2) ∘L leftRightMulCLM (DeckPeriodicTubeSolutions.spinFrameChange (evenCoordsToComplex x)).1 (DeckPeriodicTubeSolutions.spinFrameChange (evenCoordsToComplex x)).2.1) := by
  obtain ⟨m, hm⟩ := exists_argBranch_eq_arg_add_two_pi_mul β hx
  rw [leftRightMulCLM_spinFrameChange, evenPlaneRotation_comp]
  have e : argBranch β x / 2 + -(Complex.arg (evenCoordsToComplex x) / 2) = π * m := by rw [hm]; ring
  rw [e]; exact normalizesComplexStructure_evenPlaneRotation_pi_mul_int m

end BranchedCoverChartLift
end MonopoleEquations
