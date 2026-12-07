import MonopoleEquations.ThinTubeGluing.QuaternionExponentialScrewMotion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations.ScrewLatticeSymmetry
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem logConformalFactor_cubeRootOfUnity_mul [Fact BranchedCoverMetricProperties] (u : ℂ) : branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u) = branchedCoverMetric.logConformalFactor u := by
  obtain ⟨-, -, hchg, -⟩ := (Fact.out : BranchedCoverMetricProperties)
  have hd := hchg.deriv_eq u trivial
  have hder : deriv (fun u => cubeRootOfUnity * u) u = cubeRootOfUnity := by
    simpa using ((hasDerivAt_id u).const_mul cubeRootOfUnity).deriv
  rw [hder] at hd
  have hω : cubeRootOfUnity ≠ 0 := Complex.exp_ne_zero _
  have h2 : ((Real.exp (branchedCoverMetric.logConformalFactor u - branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u)) : ℝ) : ℂ) * cubeRootOfUnity = 1 * cubeRootOfUnity := by
    rw [one_mul]; exact hd.symm
  have h3 := mul_right_cancel₀ hω h2
  rw [Complex.ofReal_eq_one, Real.exp_eq_one_iff, sub_eq_zero] at h3
  exact h3.symm

theorem frameScales_cubeRootOfUnity_mul [Fact BranchedCoverMetricProperties] (u : ℂ) : branchedCoverMetric.frameScales (cubeRootOfUnity * u) = branchedCoverMetric.frameScales u := by
  obtain ⟨-, -, hchg, -⟩ := (Fact.out : BranchedCoverMetricProperties)
  have hP : branchedCoverMetric.firstFiberWarp u = branchedCoverMetric.firstFiberWarp (cubeRootOfUnity * u) := hchg.firstFiberWarp_eq u trivial
  have hQ : branchedCoverMetric.secondFiberWarp u = branchedCoverMetric.secondFiberWarp (cubeRootOfUnity * u) := hchg.secondFiberWarp_eq u trivial
  simp only [WarpedMetric.frameScales, logConformalFactor_cubeRootOfUnity_mul, ← hP, ← hQ]

theorem complexCoord_screwMotion (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.screwMotion x) = cubeRootOfUnity * planeComplexCoord x := by
  simp [DeckLattice.screwMotion, DeckLattice.deckTransform, complexCoord_ofCoords]

theorem complexCoord_translation (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.translation x) = planeComplexCoord x := by
  simp [DeckLattice.translation, DeckLattice.deckTransform, complexCoord_ofCoords]

theorem orthonormalFrame_screwMotion [Fact BranchedCoverMetricProperties] (L : DeckLattice) (x : RealFourSpace) : branchedCoverMetric.orthonormalFrame (L.screwMotion x) = branchedCoverMetric.orthonormalFrame x := by
  simp only [WarpedMetric.orthonormalFrame, complexCoord_screwMotion, frameScales_cubeRootOfUnity_mul]

theorem orthonormalFrame_translation (L : DeckLattice) (x : RealFourSpace) : branchedCoverMetric.orthonormalFrame (L.translation x) = branchedCoverMetric.orthonormalFrame x := by
  simp only [WarpedMetric.orthonormalFrame, complexCoord_translation]

theorem hasFDerivAt_screwMotion (L : DeckLattice) (x : RealFourSpace) :
    HasFDerivAt L.screwMotion (leftRightMulCLM (star (quaternionExpJ (-thirdTurnAngle / 2))) (star (quaternionExpJ (thirdTurnAngle / 2)))) x := by
  have h : L.screwMotion = fun y => leftRightMulCLM (star (quaternionExpJ (-thirdTurnAngle / 2))) (star (quaternionExpJ (thirdTurnAngle / 2))) y +
      WithLp.toLp 2 ![0, L.screwShift, 0, 0] := funext (screwMotion_apply L)
  rw [h]; exact (ContinuousLinearMap.hasFDerivAt _).add_const _

theorem hasFDerivAt_translation (L : DeckLattice) (x : RealFourSpace) : HasFDerivAt L.translation (ContinuousLinearMap.id ℝ RealFourSpace) x := by
  have h : L.translation = fun y => y + WithLp.toLp 2 ![0, 0, 0, L.translationPeriod] := funext (translation_apply L)
  rw [h]; exact (hasFDerivAt_id x).add_const _

theorem fderiv_screwMotion_comp_orthonormalFrame [Fact BranchedCoverMetricProperties] (L : DeckLattice) (x : RealFourSpace) :
    fderiv ℝ L.screwMotion x ∘L branchedCoverMetric.orthonormalFrame x = branchedCoverMetric.orthonormalFrame (L.screwMotion x) ∘L SpinGaugeMonoid.frameChange (fun _ : RealFourSpace => (rotationLift thirdTurnAngle 1 : SpinGaugeMonoid 2 2)) x := by
  rw [(hasFDerivAt_screwMotion L x).fderiv, orthonormalFrame_screwMotion]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, SpinGaugeMonoid.frameChange, rotationLift, leftRightMulCLM_quaternionExpJ_half_apply]
  ext i
  fin_cases i <;> simp [WarpedMetric.orthonormalFrame, WarpedMetric.frameScales] <;> ring

theorem fderiv_translation_comp_orthonormalFrame (L : DeckLattice) (x : RealFourSpace) :
    fderiv ℝ L.translation x ∘L branchedCoverMetric.orthonormalFrame x = branchedCoverMetric.orthonormalFrame (L.translation x) ∘L SpinGaugeMonoid.frameChange (fun _ : RealFourSpace => (1 : SpinGaugeMonoid 2 2)) x := by
  rw [(hasFDerivAt_translation L x).fderiv, orthonormalFrame_translation]
  have h1 : SpinGaugeMonoid.frameChange (fun _ : RealFourSpace => (1 : SpinGaugeMonoid 2 2)) x = 1 := by
    simp only [SpinGaugeMonoid.frameChange, Prod.fst_one, Prod.snd_one, star_one]
    exact leftRightMulIsDoubleCover.2.1
  rw [h1]; rfl

end MonopoleEquations.ScrewLatticeSymmetry
