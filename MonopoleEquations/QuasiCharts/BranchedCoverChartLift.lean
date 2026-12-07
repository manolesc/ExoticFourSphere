import MonopoleEquations.QuasiCharts.DeckTransformation
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverChartLift
open TubeModelGeometry

theorem evenCoordsToComplex_coverToFillingChart (l ε : ℝ) (x : RealFourSpace) : evenCoordsToComplex (coverToFillingChart l ε x) = evenCoordsToComplex x := rfl
@[simp] theorem coverToFillingChart_apply_one (l ε : ℝ) (x : RealFourSpace) : coverToFillingChart l ε x 1 = x 1 / l := rfl
@[simp] theorem coverToFillingChart_apply_three (l ε : ℝ) (x : RealFourSpace) : coverToFillingChart l ε x 3 = x 3 / ε := rfl

theorem coverToFillingChart_eq (l ε : ℝ) : coverToFillingChart l ε = fun y => (WithLp.toLp 2 ![y 0, l⁻¹ * y 1, y 2, ε⁻¹ * y 3] : RealFourSpace) := by
  funext y; ext i; fin_cases i <;> simp [coverToFillingChart, div_eq_inv_mul]

theorem contDiffAt_coverToFillingChart (l ε : ℝ) (x : RealFourSpace) : ContDiffAt ℝ ∞ (coverToFillingChart l ε) x := by
  rw [coverToFillingChart_eq]
  exact contDiffAt_toLp_four _ _ _ _ (contDiff_coord 0).contDiffAt (contDiffAt_const.mul (contDiff_coord 1).contDiffAt)
    (contDiff_coord 2).contDiffAt (contDiffAt_const.mul (contDiff_coord 3).contDiffAt)

theorem coe_phase {v : ℂ} (hv : v ≠ 0) : (FourManifoldQuotient.phase v : ℂ) = v / (‖v‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I v
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hv).ne'
  rw [FourManifoldQuotient.phase, Circle.coe_exp, eq_div_iff hn, mul_comm]; exact h

section
variable [Fact BranchedCoverMetricProperties] [Fact ModelDataCompatibility] [Fact IsRadialChange] [Fact ArgumentFormProperties]

theorem norm_threeHalvesPow_sq (u : ℂ) : ‖PlanarFieldEquations.threeHalvesPow u‖ ^ 2 = ‖u‖ ^ 3 := by rw [← norm_pow, threeHalvesPow_sq, norm_pow]

theorem norm_threeHalvesPow_lt_of_norm_lt {u : ℂ} (h : ‖u‖ < 1 / 16) : ‖PlanarFieldEquations.threeHalvesPow u‖ < 1 / 64 := by
  have h1 := norm_threeHalvesPow_sq u
  have h0 := norm_nonneg u
  have : ‖u‖ ^ 3 < (1 / 16) ^ 3 := pow_lt_pow_left₀ h h0 (by norm_num)
  nlinarith [norm_nonneg (PlanarFieldEquations.threeHalvesPow u)]

theorem modelCoordinate_one_eighth : modelCoordinate (1 / 8 : ℂ) = 1 / 64 := by
  have h := (Fact.out : IsRadialChange).radialFactor_eq_of_norm_le (1 / 8) (by norm_num) (by norm_num)
  have hn : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by simp
  show radialFactor (1 / 8) • (1 / 8 : ℂ) = 1 / 64
  rw [h, hn, Complex.real_smul]; push_cast; norm_num

theorem modelCoordinateInv_threeHalvesPow_norm_lt_and_sq {U : ℂ} (hU : U ≠ 0) (h : ‖U‖ < 1 / 16) :
    ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ < 1 / 8 ∧ modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U) ^ 2 = U ^ 3 / (4 * (‖U‖ : ℂ) ^ 2) := by
  have ht : PlanarFieldEquations.threeHalvesPow U ≠ 0 := by
    intro h0; have := threeHalvesPow_sq U; rw [h0] at this; exact hU (by simpa using this.symm)
  have hζ : modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U) ≠ 0 := modelCoordinateInv_ne_zero ht
  have hzt : modelCoordinate (modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)) = PlanarFieldEquations.threeHalvesPow U := modelCoordinate_modelCoordinateInv ht
  have h8 : ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ < 1 / 8 := by
    have hm := ((Fact.out : IsRadialChange).norm_lt_iff (modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)) (1 / 8) hζ (by norm_num)).1
    rw [hzt, modelCoordinate_one_eighth] at hm
    have h64 : ‖(1 / 64 : ℂ)‖ = 1 / 64 := by simp
    have h8' : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by simp
    rw [h64] at hm; rw [h8'] at hm
    exact hm (norm_threeHalvesPow_lt_of_norm_lt h)
  refine ⟨h8, ?_⟩
  have hrs : radialFactor (modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)) = 8 * ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ ^ 2 := (Fact.out : IsRadialChange).radialFactor_eq_of_norm_le _ hζ h8.le
  have e1 : ((8 * ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ ^ 2 : ℝ) : ℂ) * modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U) = PlanarFieldEquations.threeHalvesPow U := by
    rw [← hrs, ← Complex.real_smul]; exact hzt
  have e2 : 8 * ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ ^ 3 = ‖PlanarFieldEquations.threeHalvesPow U‖ := by
    have := congrArg norm e1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    rw [← this]; ring
  have e3 : (‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ ^ 2) ^ 3 = (‖U‖ / 4) ^ 3 := by
    have := norm_threeHalvesPow_sq U; rw [← e2] at this; linear_combination this / 64
  have e4 : ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ ^ 2 = ‖U‖ / 4 :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).1 e3
  have e5 : ((8 * ‖modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U)‖ ^ 2 : ℝ) : ℂ) ^ 2 * modelCoordinateInv (PlanarFieldEquations.threeHalvesPow U) ^ 2 = U ^ 3 := by
    rw [← mul_pow, e1, threeHalvesPow_sq]
  rw [e4] at e5
  have hUn : (‖U‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hU).ne'
  rw [eq_div_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hUn))]
  push_cast at e5
  linear_combination e5

theorem fillingGluingMap_fillingChartMap_eq_branchedCoverMap (k : ℤ) (hk : k = 1 ∨ k = -1) (l ε : ℝ) {x : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) (hs : ‖evenCoordsToComplex x‖ < 1 / 16) :
    FourManifoldQuotient.fillingGluingMap (gluingMatrix k) (fillingChartMap k (coverToFillingChart l ε x)) = branchedCoverMap (adaptedChartLift k l ε 0 x) := by
  obtain ⟨h8, hsq⟩ := modelCoordinateInv_threeHalvesPow_norm_lt_and_sq hx hs
  have hG : cutoffArgSubStep (modelCoordinateInv (PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x))) = 0 := (Fact.out : ArgumentFormProperties).correction_eq_zero_of_norm_le_two _ (by linarith)
  have hk2 : (k : ℝ) ^ 2 = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hr0 : 0 < invTubeRadius := by norm_num [invTubeRadius]
  rw [branchedCoverMap_adaptedChartLift, argBranch_zero, threeHalvesPowBranch_zero, hG, mul_zero, sub_zero]
  have A00 : gluingMatrix k 0 0 = 0 := rfl
  have A01 : gluingMatrix k 0 1 = k := rfl
  have A10 : gluingMatrix k 1 0 = -k := rfl
  have A11 : gluingMatrix k 1 1 = 3 := rfl
  simp only [FourManifoldQuotient.fillingGluingMap, fillingChartMap, coverToFillingChart_apply_one, coverToFillingChart_apply_three, evenCoordsToComplex_coverToFillingChart, A00, A01, A10, A11]
  generalize x 1 / l = y1
  have hcpos : 0 < 4 * invTubeRadius ^ 2 := by positivity
  generalize hcdef : 4 * invTubeRadius ^ 2 = c at hcpos
  have hE1 : ‖Complex.exp ((y1 : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hE0 : Complex.exp ((y1 : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  generalize hE : Complex.exp ((y1 : ℂ) * Complex.I) = E at hE1 hE0
  have hvE : evenCoordsToComplex x * Complex.exp (k * y1 * Complex.I) / (c : ℂ) = evenCoordsToComplex x * E ^ k / (c : ℂ) := by
    rw [← hE, ← Complex.exp_int_mul]; congr 3; ring
  have hv0 : evenCoordsToComplex x * E ^ k / (c : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero hx (zpow_ne_zero _ hE0)) (by exact_mod_cast hcpos.ne')
  have hvn : ‖evenCoordsToComplex x * E ^ k / (c : ℂ)‖ = ‖evenCoordsToComplex x‖ / c := by
    rw [norm_div, norm_mul, norm_zpow, hE1, one_zpow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hcpos.le]
  have harg : ∃ j : ℤ, Complex.arg (evenCoordsToComplex x * E ^ k / (c : ℂ)) = Complex.arg (evenCoordsToComplex x) + k * y1 + 2 * π * j := by
    have hv' : evenCoordsToComplex x * E ^ k / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) * (evenCoordsToComplex x * Complex.exp (((k : ℝ) * y1 : ℝ) * Complex.I)) := by
      rw [← hvE]; push_cast; ring
    have hA : (Complex.arg (evenCoordsToComplex x * E ^ k / (c : ℂ)) : Real.Angle) = (Complex.arg (evenCoordsToComplex x) + k * y1 : ℝ) := by
      rw [hv', Complex.arg_real_mul _ (inv_pos.2 hcpos),
        Complex.arg_mul_coe_angle hx (Complex.exp_ne_zero _), coe_arg_exp_mul_I, Real.Angle.coe_add]
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
    exact ⟨j, by linarith⟩
  rw [hvE]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · show Circle.exp (3 * y1) ^ (0 : ℤ) * FourManifoldQuotient.phase (evenCoordsToComplex x * E ^ k / (c : ℂ)) ^ k = Circle.exp (y1 + k * Complex.arg (evenCoordsToComplex x))
    rw [zpow_zero, one_mul, FourManifoldQuotient.phase, ← Circle.exp_zsmul]
    obtain ⟨j, hj⟩ := harg
    refine circle_exp_eq_of_eq_add_int_mul_two_pi (k * j) ?_
    rw [zsmul_eq_mul, hj]; push_cast; linear_combination y1 * hk2
  · show ((‖evenCoordsToComplex x * E ^ k / (c : ℂ)‖ : ℝ) : ℂ) * ((Circle.exp (3 * y1) ^ (-k) * FourManifoldQuotient.phase (evenCoordsToComplex x * E ^ k / (c : ℂ)) ^ (3 : ℤ) : Circle) : ℂ) =
      (modelCoordinateInv (PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x)) / (invTubeRadius : ℂ)) ^ 2
    have hC : (Circle.exp (3 * y1) : ℂ) = E ^ 3 := by
      rw [Circle.coe_exp, ← hE, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have hF : (E ^ 3) ^ (-k) = ((E ^ k) ^ 3)⁻¹ := by
      rw [zpow_neg, ← zpow_natCast, ← zpow_natCast (E ^ k), ← zpow_mul, ← zpow_mul, mul_comm]
    have hF0 : (E ^ k) ^ 3 ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ hE0)
    have hUn : (‖evenCoordsToComplex x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx).ne'
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have hr0' : (invTubeRadius : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    rw [Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow, coe_phase hv0, hC, hF, div_pow, hsq, hvn, zpow_ofNat]
    push_cast
    field_simp
    rw [← hcdef]; push_cast; ring

end

end BranchedCoverChartLift
end MonopoleEquations
