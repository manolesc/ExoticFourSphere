import MonopoleEquations.RadialAndCylinderGauges.BranchedCoverMetricSmoothness
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations BranchedCoverSmoothness

theorem branchedCoverMetricProperties_of_fact [Fact InterpolatedMetricFamilyProperties] : BranchedCoverMetricProperties := by
  refine ⟨branchedCoverMetric_isSmoothPositiveOn isOpen_univ, fun u => ⟨norm_threeHalvesPow u, threeHalvesPow_sq u, branchedCoverMetric_eq_of_norm_threeHalvesPow_le⟩, ?_, fun β => ?_⟩
  · refine ⟨branchedCoverMetric_isSmoothPositiveOn isOpen_univ, branchedCoverMetric_isSmoothPositiveOn isOpen_univ, fun u _ => (differentiableAt_id.const_mul cubeRootOfUnity).differentiableWithinAt,
      fun _ _ => Set.mem_univ _, contDiffOn_const, fun u _ => ?_, fun u _ => ?_, fun u _ => ?_⟩
    · have h : branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u) = branchedCoverMetric.logConformalFactor u := logConformalFactor_branchedCoverMetric_eq_of_norm_eq (by rw [norm_mul, norm_cubeRootOfUnity, one_mul])
      rw [((hasDerivAt_id' u).const_mul cubeRootOfUnity).deriv, h, sub_self, Real.exp_zero, mul_one, cubeRootOfUnity]
      simp
    · show (warpedMetric 0).firstFiberWarp (threeHalvesPow u) = (warpedMetric 0).firstFiberWarp (threeHalvesPow (cubeRootOfUnity * u))
      exact firstFiberWarp_warpedMetric_zero_eq_of_sq_eq (by rw [threeHalvesPow_sq, threeHalvesPow_sq, mul_pow, cubeRootOfUnity_pow_three, one_mul])
    · show (warpedMetric 0).secondFiberWarp (threeHalvesPow u) = (warpedMetric 0).secondFiberWarp (threeHalvesPow (cubeRootOfUnity * u))
      exact secondFiberWarp_warpedMetric_zero_eq_of_sq_eq (by rw [threeHalvesPow_sq, threeHalvesPow_sq, mul_pow, cubeRootOfUnity_pow_three, one_mul])
  · refine ⟨branchedCoverMetric_isSmoothPositiveOn (isOpen_rotatedSlitPlane β), warpedMetric_zero_isSmoothPositiveOn_and_contDiff.1, fun u hu => (hasDerivAt_threeHalvesPowBranch β hu).differentiableAt.differentiableWithinAt,
      fun u hu => ?_, fun u hu => ?_, fun u hu => deriv_threeHalvesPowBranch β hu, fun u hu => ?_, fun u hu => ?_⟩
    · show threeHalvesPowBranch β u ∈ puncturedPlane
      have hu0 := ne_zero_of_mem_rotatedSlitPlane hu
      rw [puncturedPlane, Set.mem_compl_singleton_iff, ← norm_ne_zero_iff, norm_threeHalvesPowBranch, norm_threeHalvesPow]
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hu0) _).ne'
    · have h1 : ContDiffAt ℂ ∞ (fun u : ℂ => Complex.log (u * Complex.exp (-β * Complex.I))) u :=
        (Complex.contDiffAt_log (mem_rotatedSlitPlane_iff.1 hu)).comp u (contDiffAt_id.mul contDiffAt_const)
      have : ContDiffAt ℝ ∞ (fun u : ℂ => (β + (Complex.log (u * Complex.exp (-β * Complex.I))).im) / 2) u :=
        (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp u (h1.restrict_scalars ℝ))).div_const 2
      simpa only [Complex.log_im] using this.contDiffWithinAt
    · show (warpedMetric 0).firstFiberWarp (threeHalvesPow u) = (warpedMetric 0).firstFiberWarp (threeHalvesPowBranch β u)
      exact firstFiberWarp_warpedMetric_zero_eq_of_sq_eq (by rw [threeHalvesPow_sq, threeHalvesPowBranch_sq])
    · show (warpedMetric 0).secondFiberWarp (threeHalvesPow u) = (warpedMetric 0).secondFiberWarp (threeHalvesPowBranch β u)
      exact secondFiberWarp_warpedMetric_zero_eq_of_sq_eq (by rw [threeHalvesPow_sq, threeHalvesPowBranch_sq])

instance instFactBranchedCoverMetricProperties [Fact InterpolatedMetricFamilyProperties] : Fact BranchedCoverMetricProperties := ⟨branchedCoverMetricProperties_of_fact⟩

end MonopoleEquations
