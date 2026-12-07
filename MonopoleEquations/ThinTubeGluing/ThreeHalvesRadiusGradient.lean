import MonopoleEquations.ThinTubeGluing.ScrewMotionFrameEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations.ScrewLatticeSymmetry
open PlanarFieldEquations DeckPeriodicTubeSolutions

def radialPowerThreeQuarters (y : RealFourSpace) : ℝ := (y 0 ^ 2 + y 2 ^ 2) ^ (3 / 4 : ℝ)

theorem norm_complexCoord (y : RealFourSpace) : ‖planeComplexCoord y‖ = Real.sqrt (y 0 ^ 2 + y 2 ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [planeComplexCoord, sq]

theorem threeHalvesRadius_eq_radialPowerThreeQuarters [Fact CoverCoordinateDeckProperties] : threeHalvesRadius = radialPowerThreeQuarters := by
  funext y
  obtain ⟨-, -, -, -, -, hsR, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  rw [(hsR y).1, norm_complexCoord, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num [radialPowerThreeQuarters]

theorem hasFDerivAt_radialPowerThreeQuarters (x : RealFourSpace) (hx : x 0 ^ 2 + x 2 ^ 2 ≠ 0) :
    HasFDerivAt radialPowerThreeQuarters (((3 / 4 : ℝ) * (x 0 ^ 2 + x 2 ^ 2) ^ ((3 / 4 : ℝ) - 1)) •
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) +
       (2 * x 2) • (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ))) x := by
  have h0 := ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have h2 := ((EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have h := (h0.add h2).rpow_const (p := 3 / 4) (Or.inl (by simpa using hx))
  have hf : radialPowerThreeQuarters = fun y => ((fun y => (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) y ^ 2) +
      fun y => (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ) y ^ 2) y ^ (3 / 4 : ℝ) := by
    funext y; rfl
  rw [hf]
  refine h.congr_fderiv ?_
  ext v
  simp

theorem covariantDeriv_threeHalvesRadius_apply (x : RealFourSpace) (i : Fin 4) :
    covariantDeriv branchedCoverMetric.orthonormalFrame (0 : Connection ℝ) threeHalvesRadius x i = branchedCoverMetric.frameScales (planeComplexCoord x) i * fderiv ℝ threeHalvesRadius x (EuclideanSpace.single i 1) := by
  have hv : branchedCoverMetric.orthonormalFrame.basisVector i x = branchedCoverMetric.frameScales (planeComplexCoord x) i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Frame.basisVector, WarpedMetric.orthonormalFrame]
    split_ifs <;> simp_all
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hv]

theorem norm_covariantDeriv_threeHalvesRadius_le_one [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) (hx : 1 < threeHalvesRadius x) : ‖covariantDeriv branchedCoverMetric.orthonormalFrame (0 : Connection ℝ) threeHalvesRadius x‖ ≤ 1 := by
  set q := x 0 ^ 2 + x 2 ^ 2 with hq
  have hsR : threeHalvesRadius x = q ^ (3 / 4 : ℝ) := by rw [threeHalvesRadius_eq_radialPowerThreeQuarters]; rfl
  have hq0 : 0 < q := by
    rcases (by positivity : 0 ≤ q).lt_or_eq with h | h
    · exact h
    · rw [hsR, ← h, Real.zero_rpow (by norm_num)] at hx; linarith
  have hn : ‖planeComplexCoord x‖ = Real.sqrt q := norm_complexCoord x
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hu : planeComplexCoord x ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
  have hchi : radialCutoff (threeHalvesPow (planeComplexCoord x)) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have hz : ‖threeHalvesPow (planeComplexCoord x)‖ = threeHalvesRadius x := rfl
    rw [hz]; linarith
  have hσ : branchedCoverMetric.logConformalFactor (planeComplexCoord x) = Real.log (3 / 2) + Real.log (Real.sqrt q) / 2 := by
    simp [branchedCoverMetric, hu, hchi, hn]
  set w := Real.sqrt (Real.sqrt q) with hwdef
  have hw : 0 < w := Real.sqrt_pos.2 hs0
  have hE : Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord x)) = 2 / 3 / w := by
    rw [hσ, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    have : Real.exp (Real.log (Real.sqrt q) / 2) = w := by
      rw [hwdef, Real.sqrt_eq_rpow (Real.sqrt q), Real.rpow_def_of_pos hs0]; ring_nf
    rw [this]; field_simp
  have hw4 : w = q ^ (1 / 4 : ℝ) := by
    rw [hwdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]; norm_num
  have hc : q ^ ((3 / 4 : ℝ) - 1) = w⁻¹ := by
    rw [hw4, ← Real.rpow_neg hq0.le]; norm_num
  have hww : w ^ 4 = q := by
    have h1 : w ^ 2 = Real.sqrt q := Real.sq_sqrt hs0.le
    have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, h1, h2]
  have hD := (hasFDerivAt_radialPowerThreeQuarters x hq0.ne').fderiv
  rw [← threeHalvesRadius_eq_radialPowerThreeQuarters] at hD
  have hsum : ‖covariantDeriv branchedCoverMetric.orthonormalFrame (0 : Connection ℝ) threeHalvesRadius x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, covariantDeriv_threeHalvesRadius_apply, hD]
    simp [WarpedMetric.frameScales, hE]
    rw [← hq, hc]
    have : (2 / 3 / w * (3 / 4 * w⁻¹ * (2 * x 0))) ^ 2 + (2 / 3 / w * (3 / 4 * w⁻¹ * (2 * x 2))) ^ 2 =
        q / w ^ 4 := by
      rw [hq]; field_simp; ring
    rw [this, hww, div_self hq0.ne']
  have := norm_nonneg (covariantDeriv branchedCoverMetric.orthonormalFrame (0 : Connection ℝ) threeHalvesRadius x)
  nlinarith

end MonopoleEquations.ScrewLatticeSymmetry
