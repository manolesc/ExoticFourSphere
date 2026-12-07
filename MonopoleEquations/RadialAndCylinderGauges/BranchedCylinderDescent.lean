import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric Complex
noncomputable section
namespace MonopoleEquations
namespace BranchedCylinderDescent
open PlanarFieldEquations

theorem expTwoThirds_ne_zero (w : ℂ) : expTwoThirds w ≠ 0 := Complex.exp_ne_zero _

theorem apply_eq_of_exp_eq_of_periodic {E : Type} {K : ℂ → E} (hK : Function.Periodic K (2 * Real.pi * I)) {a b : ℂ}
    (h : Complex.exp a = Complex.exp b) : K a = K b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  rw [hn]; exact hK.int_mul n b

theorem contDiffOn_comp_log_of_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℂ → E} (hK : ContDiff ℝ ∞ K)
    (hp : Function.Periodic K (2 * Real.pi * I)) : ContDiffOn ℝ ∞ (fun u => K (Complex.log u)) puncturedPlane := by
  have heq : ∀ x ∈ puncturedPlane, K (Complex.log x) = K (Complex.log (-x) + Real.pi * I) := by
    intro x hx
    have hx' : x ≠ 0 := hx
    apply apply_eq_of_exp_eq_of_periodic hp
    rw [Complex.exp_add, Complex.exp_log hx', Complex.exp_log (neg_ne_zero.2 hx'), Complex.exp_pi_mul_I]
    ring
  intro u hu
  have hu' : u ≠ 0 := hu
  apply ContDiffAt.contDiffWithinAt
  by_cases hs : u ∈ slitPlane
  · exact hK.contDiffAt.comp u ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
  · have hs' : -u ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      simp only [not_or, not_lt, not_not] at hs
      left
      have hre : u.re ≠ 0 := fun h => hu' (Complex.ext h hs.2)
      simp only [Complex.neg_re]
      exact neg_pos.2 (lt_of_le_of_ne hs.1 hre)
    have h1 : ContDiffAt ℝ ∞ (fun x => K (Complex.log (-x) + Real.pi * I)) u := by
      refine hK.contDiffAt.comp u ?_
      refine ContDiffAt.add ?_ contDiffAt_const
      exact ((Complex.contDiffAt_log hs').restrict_scalars ℝ).comp u contDiff_neg.contDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with x hx
    exact heq x hx

theorem exists_threeHalves_mul_log_expTwoThirds_eq (w : ℂ) : ∃ n : ℤ, 3 / 2 * Complex.log (expTwoThirds w) = w + n * (3 * (Real.pi * I)) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (expTwoThirds_ne_zero w))
  exact ⟨n, by show 3 / 2 * Complex.log (Complex.exp (2 / 3 * w)) = _; rw [hn]; ring⟩

theorem apply_threeHalves_mul_log_expTwoThirds_of_periodic {E : Type} {H : ℂ → E} (hH : Function.Periodic H (3 * (Real.pi * I))) (w : ℂ) :
    H (3 / 2 * Complex.log (expTwoThirds w)) = H w := by
  obtain ⟨n, hn⟩ := exists_threeHalves_mul_log_expTwoThirds_eq w
  rw [hn]; exact hH.int_mul n w

theorem apply_threeHalvesPow_expTwoThirds_of_even {X : Type} (F : ℂ → X) (hF : ∀ z, F (-z) = F z) (w : ℂ) :
    F (threeHalvesPow (expTwoThirds w)) = F (Complex.exp w) := by
  have hper : Function.Periodic (fun x => F (Complex.exp x)) (Real.pi * I) := by
    intro x
    simp only [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one, hF]
  obtain ⟨n, hn⟩ := exists_threeHalves_mul_log_expTwoThirds_eq w
  have : threeHalvesPow (expTwoThirds w) = Complex.exp (w + ((3 * n : ℤ) : ℂ) * (Real.pi * I)) := by
    rw [threeHalvesPow, Complex.cpow_def_of_ne_zero (expTwoThirds_ne_zero w)]
    congr 1
    push_cast
    linear_combination hn
  rw [this]; exact hper.int_mul (3 * n) w

theorem radialCutoff_neg (z : ℂ) : radialCutoff (-z) = radialCutoff z := by simp [radialCutoff, norm_neg]
theorem warpedMetric_firstFiberWarp_neg (z : ℂ) : (warpedMetric 0).firstFiberWarp (-z) = (warpedMetric 0).firstFiberWarp z := by simp [warpedMetric, radialCutoff, norm_neg, Real.cosh_neg]
theorem warpedMetric_secondFiberWarp_neg (z : ℂ) : (warpedMetric 0).secondFiberWarp (-z) = (warpedMetric 0).secondFiberWarp z := by simp [warpedMetric, radialCutoff, norm_neg, Real.cosh_neg]

theorem twoThirds_mul_re (w : ℂ) : (2 / 3 * w).re = 2 / 3 * w.re := by simp [Complex.mul_re]
theorem twoThirds_mul_im (w : ℂ) : (2 / 3 * w).im = 2 / 3 * w.im := by simp [Complex.mul_im]

theorem norm_expTwoThirds (w : ℂ) : ‖expTwoThirds w‖ = Real.exp (2 / 3 * w.re) := by
  rw [expTwoThirds, Complex.norm_exp, twoThirds_mul_re]

theorem cylinderMetric_logConformalFactor_eq (w : ℂ) : (cylinderMetric 0).logConformalFactor w = Real.log (2 / 3) + 2 / 3 * w.re + branchedCoverMetric.logConformalFactor (expTwoThirds w) := by
  have hchi : radialCutoff (threeHalvesPow (expTwoThirds w)) = radialCutoff (Complex.exp w) := apply_threeHalvesPow_expTwoThirds_of_even radialCutoff radialCutoff_neg w
  have hl : Real.log (2 / 3) = - Real.log (3 / 2) := by
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  simp only [branchedCoverMetric, cylinderMetric, warpedMetric, expTwoThirds_ne_zero, if_false, hchi, norm_expTwoThirds, Real.log_exp, Complex.norm_exp, coneExponent, hl]
  ring

theorem exp_cylinder_sub_branched_logConformalFactor (w : ℂ) : Real.exp ((cylinderMetric 0).logConformalFactor w - branchedCoverMetric.logConformalFactor (expTwoThirds w)) = 2 / 3 * Real.exp (2 / 3 * w.re) := by
  rw [cylinderMetric_logConformalFactor_eq, show Real.log (2 / 3) + 2 / 3 * w.re + branchedCoverMetric.logConformalFactor (expTwoThirds w) - branchedCoverMetric.logConformalFactor (expTwoThirds w) =
    Real.log (2 / 3) + 2 / 3 * w.re by ring, Real.exp_add, Real.exp_log (by norm_num)]

theorem expTwoThirds_eq_polar (w : ℂ) : expTwoThirds w = (Real.exp (2 / 3 * w.re) : ℂ) * Complex.exp ((2 / 3 * w.im : ℝ) * I) := by
  have : (2 / 3 : ℂ) * w = ((2 / 3 * w.re : ℝ) : ℂ) + ((2 / 3 * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [expTwoThirds, this, Complex.exp_add, Complex.ofReal_exp]

theorem deriv_expTwoThirds (w : ℂ) : deriv expTwoThirds w = 2 / 3 * expTwoThirds w := by
  have h := ((hasDerivAt_id w).const_mul (2 / 3 : ℂ)).cexp
  have h' : deriv (fun x => Complex.exp (2 / 3 * id x)) w = _ := h.deriv
  show deriv (fun x => Complex.exp (2 / 3 * x)) w = _
  simp only [id] at h'
  rw [h']; simp [expTwoThirds]; ring

theorem conformalCoordChange_expTwoThirds_of_mapsTo (hCyl : CylinderChartProperties) {U' : Set ℂ} (hU' : branchedCoverMetric.IsSmoothPositiveOn U') (hmap : ∀ w, expTwoThirds w ∈ U') :
    ConformalCoordChange Set.univ (cylinderMetric 0) U' branchedCoverMetric expTwoThirds (fun w => 2 / 3 * w.im) where
  isSmoothPositiveOn_source := (hCyl.1 0 ⟨le_refl _, zero_le_one⟩).1.isSmoothPositiveOn_source
  isSmoothPositiveOn_target := hU'
  differentiableOn := fun w _ => ((differentiableAt_id.const_mul (2 / 3 : ℂ)).cexp).differentiableWithinAt
  mapsTo := fun w _ => hmap w
  contDiffOn_arg := (contDiff_const.mul Complex.imCLM.contDiff).contDiffOn
  deriv_eq := by
    intro w _
    rw [deriv_expTwoThirds, exp_cylinder_sub_branched_logConformalFactor, expTwoThirds_eq_polar]
    push_cast; ring
  firstFiberWarp_eq := fun z _ => (apply_threeHalvesPow_expTwoThirds_of_even _ warpedMetric_firstFiberWarp_neg z).symm
  secondFiberWarp_eq := fun z _ => (apply_threeHalvesPow_expTwoThirds_of_even _ warpedMetric_secondFiberWarp_neg z).symm

theorem conformalCoordChange_expTwoThirds_univ (hCyl : CylinderChartProperties) (hM : BranchedCoverMetricProperties) : ConformalCoordChange Set.univ (cylinderMetric 0) Set.univ branchedCoverMetric expTwoThirds (fun w => 2 / 3 * w.im) :=
  conformalCoordChange_expTwoThirds_of_mapsTo hCyl hM.1 (fun _ => Set.mem_univ _)

theorem conformalCoordChange_expTwoThirds_puncturedPlane (hCyl : CylinderChartProperties) (hM : BranchedCoverMetricProperties) : ConformalCoordChange Set.univ (cylinderMetric 0) puncturedPlane branchedCoverMetric expTwoThirds (fun w => 2 / 3 * w.im) := by
  have h := hM.1
  exact conformalCoordChange_expTwoThirds_of_mapsTo hCyl ⟨isOpen_compl_singleton, h.contDiffOn_logConformalFactor.mono (Set.subset_univ _), h.contDiffOn_firstFiberWarp.mono (Set.subset_univ _),
    h.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun z _ => h.fiberWarps_pos z (Set.mem_univ _)⟩ expTwoThirds_ne_zero

end BranchedCylinderDescent
end MonopoleEquations
