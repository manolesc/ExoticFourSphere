import MonopoleEquations.RadialAndCylinderGauges.GaugePeriodicity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TorusGaugeSymmetry
open PlanarFieldEquations

theorem torusVector_smul (a : ℝ) (y : Fin 4 → ℝ) : torusVector (a • y) = a • torusVector y := by
  simp only [torusVector, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hU, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hU α h hh

theorem rotationLift_add_mul [Fact FrameChangeActionProperties] (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' := by
  obtain ⟨-, -, -, -, -, hA, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hA α β h h'

theorem fieldSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : FieldSpace) : fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := by
  obtain ⟨hm, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact (hm k k' hk hk').1 v

theorem im_three_halves_mul_log (u : ℂ) : ((3 / 2 : ℂ) * Complex.log u).im = 3 / 2 * Complex.arg u := by
  rw [Complex.mul_im, Complex.log_im]
  norm_num

theorem exp_three_halves_mul_log {u : ℂ} (hu : u ≠ 0) : Complex.exp ((3 / 2 : ℂ) * Complex.log u) = threeHalvesPow u := by
  rw [threeHalvesPow, Complex.cpow_def_of_ne_zero hu, mul_comm]

theorem expTwoThirds_three_halves_mul_log {u : ℂ} (hu : u ≠ 0) : expTwoThirds ((3 / 2 : ℂ) * Complex.log u) = u := by
  rw [expTwoThirds, ← mul_assoc]
  norm_num
  exact Complex.exp_log hu

theorem exp_neg_logConformalFactor_three_halves_mul_log [Fact BranchedCylinderCoverProperties] {u : ℂ} (hu : u ≠ 0) :
    Real.exp (-(cylinderMetric 0).logConformalFactor ((3 / 2 : ℂ) * Complex.log u)) = 3 / 2 * Real.exp (-branchedCoverMetric.logConformalFactor u) / ‖u‖ := by
  set w := (3 / 2 : ℂ) * Complex.log u with hw
  have hd := (Fact.out : BranchedCylinderCoverProperties).1.deriv_eq w (Set.mem_univ w)
  rw [expTwoThirds_three_halves_mul_log hu] at hd
  have hE : HasDerivAt expTwoThirds (Complex.exp (2 / 3 * w) * (2 / 3)) w := by
    have h := ((hasDerivAt_id' w).const_mul (2 / 3 : ℂ)).cexp
    rw [mul_one] at h
    exact h
  have hE' : Complex.exp (2 / 3 * w) = u := expTwoThirds_three_halves_mul_log hu
  rw [hE.deriv, hE'] at hd
  have hn := congrArg norm hd
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have key : Real.exp ((cylinderMetric 0).logConformalFactor w - branchedCoverMetric.logConformalFactor u) = 2 / 3 * ‖u‖ := by
    rw [← hn]; norm_num; ring
  have : Real.exp (-(cylinderMetric 0).logConformalFactor w) = Real.exp (-branchedCoverMetric.logConformalFactor u) / Real.exp ((cylinderMetric 0).logConformalFactor w - branchedCoverMetric.logConformalFactor u) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [this, key]
  field_simp

theorem toBranchedFrameVariation_eq [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) {u : ℂ} (hu : u ≠ 0) :
    toBranchedFrameVariation y c u = branchedOfCylinderFrame (fun w => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), torusExpIm (-y) w) (toCylinderFrame c w)) u := by
  simp only [branchedOfCylinderFrame, toBranchedFrameVariation, toCylinderFrame, fieldPullback, torusExpIm, im_three_halves_mul_log, exp_three_halves_mul_log hu]
  rw [← fieldSymmetryAction_mul (one_one_mem_unitary (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (one_mem _)),
    ← fieldSymmetryAction_mul (rotationLift_mem_unitary _ (one_mem _)) (mul_mem (one_one_mem_unitary (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (one_mem _)))]
  congr 1
  rw [← rotationLift_zero, ← rotationLift_add_mul, ← rotationLift_add_mul, branchedFrameChange, one_mul, mul_one, torusExp_neg]
  obtain ⟨-, -, -, -, hm, -⟩ := (Fact.out : TypeClassificationProperties)
  rw [(hm y y (Complex.arg u)).2.2]
  congr 3
  · ring
  · ring

theorem fieldSymmetryAction_rotationLift_gaugeInhomogeneousTerm [Fact FrameChangeActionProperties] [Fact BranchedCylinderCoverProperties] (y : Fin 4 → ℝ) {u : ℂ} (hu : u ≠ 0) :
    fieldSymmetryAction (rotationLift (-Complex.arg u) 1) (gaugeInhomogeneousTerm y ((3 / 2 : ℂ) * Complex.log u)) = WithLp.toLp 2 (WithLp.toLp 2
      ![(-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) • torusVector ((3 / 2 : ℝ) • y), 0,
        (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusVector ((3 / 2 : ℝ) • y), 0], 0) := by
  have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  obtain ⟨e0, e2, e1, e3⟩ := fieldSymmetryAction_rotationLift_fst (-Complex.arg u) 1 (gaugeInhomogeneousTerm y ((3 / 2 : ℂ) * Complex.log u))
  apply fieldSpace_ext
  · rw [e0]
    simp only [gaugeInhomogeneousTerm, WithLp.toLp_fst, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply, smul_zero, zero_add]
    rw [exp_neg_logConformalFactor_three_halves_mul_log hu, torusVector_smul, smul_smul, smul_smul, Real.sin_neg, Complex.sin_arg]
    congr 1
    field_simp
  · rw [e1]; simp [gaugeInhomogeneousTerm, InfinitesimalGaugeAlgebra.adjointAction_one]
  · rw [e2]
    simp only [gaugeInhomogeneousTerm, WithLp.toLp_fst, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply, smul_zero, zero_add]
    rw [exp_neg_logConformalFactor_three_halves_mul_log hu, torusVector_smul, smul_smul, smul_smul, Real.cos_neg, Complex.cos_arg hu]
    congr 1
    field_simp
  · rw [e3]; simp [gaugeInhomogeneousTerm, InfinitesimalGaugeAlgebra.adjointAction_one]
  · change bifundamentalDoubletFirstRep.positiveAction (rotationLift (-Complex.arg u) 1) (gaugeInhomogeneousTerm y ((3 / 2 : ℂ) * Complex.log u)).snd = 0
    simp [gaugeInhomogeneousTerm]

theorem toBranchedFrame_eq_gaugeAction [Fact FrameChangeActionProperties] [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact BranchedCylinderCoverProperties] (y : Fin 4 → ℝ) (c : ℂ → FieldSpace)
    (hc : ContDiff ℝ ∞ (toCylinderFrame c)) {u : ℂ} (hu : u ≠ 0) :
    toBranchedFrame y c u = branchedOfCylinderFrame (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) u := by
  have h1 := toBranchedFrameVariation_eq y c hu
  simp only [branchedOfCylinderFrame] at h1 ⊢
  rw [gaugeAction_torusExpIm_neg y _ hc, map_add, ← h1, toBranchedFrame, fieldSymmetryAction_rotationLift_gaugeInhomogeneousTerm y hu]

end TorusGaugeSymmetry
end MonopoleEquations
