import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity

theorem continuous_smoothStepDown (a b : ℝ) : Continuous (smoothStepDown a b) :=
  Real.smoothTransition.continuous.comp (by fun_prop)
theorem smoothStepDown_nonneg (a b x : ℝ) : 0 ≤ smoothStepDown a b x := Real.smoothTransition.nonneg _
theorem smoothStepDown_le_one (a b x : ℝ) : smoothStepDown a b x ≤ 1 := Real.smoothTransition.le_one _
theorem lt_right_of_smoothStepDown_ne_zero {a b x : ℝ} (hab : a < b) (h : smoothStepDown a b x ≠ 0) : x < b := by
  by_contra hx
  exact h (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
theorem left_lt_of_one_sub_smoothStepDown_ne_zero {a b x : ℝ} (hab : a < b) (h : 1 - smoothStepDown a b x ≠ 0) : a < x := by
  by_contra hx
  refine h ?_
  rw [smoothStepDown, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (by linarith)]; linarith
theorem continuous_unitBallBump : Continuous unitBallBump := (continuous_smoothStepDown 1 4).comp (by fun_prop)
theorem unitBallBump_nonneg (w : RealFourSpace) : 0 ≤ unitBallBump w := smoothStepDown_nonneg _ _ _
theorem unitBallBump_le_one (w : RealFourSpace) : unitBallBump w ≤ 1 := smoothStepDown_le_one _ _ _
theorem norm_lt_two_of_unitBallBump_ne_zero {w : RealFourSpace} (h : unitBallBump w ≠ 0) : ‖w‖ < 2 := by
  have := lt_right_of_smoothStepDown_ne_zero (by norm_num) h
  nlinarith [norm_nonneg w]

def IsBoundedContinuous (φ : RealFourSpace → ℝ) : Prop := Continuous φ ∧ ∃ C, ∀ u, |φ u| ≤ C
theorem isBoundedContinuous_unitBallBump_mul {ψ : RealFourSpace → ℝ} (h : Continuous ψ) : IsBoundedContinuous fun w => unitBallBump w * ψ w := by
  refine ⟨continuous_unitBallBump.mul h, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RealFourSpace) 2).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0, fun u => ?_⟩
  by_cases hu : unitBallBump u = 0
  · simp [hu]
  · rw [abs_mul, abs_of_nonneg (unitBallBump_nonneg u)]
    have := hC u (by simpa using (norm_lt_two_of_unitBallBump_ne_zero hu).le)
    calc _ ≤ 1 * |ψ u| := mul_le_mul_of_nonneg_right (unitBallBump_le_one u) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact le_max_of_le_left this
theorem isBoundedContinuous_unitBallBump : IsBoundedContinuous unitBallBump := by simpa using isBoundedContinuous_unitBallBump_mul (ψ := fun _ => 1) continuous_const
theorem IsBoundedContinuous.comp_continuous {φ : RealFourSpace → ℝ} (h : IsBoundedContinuous φ) {z : RealFourSpace → RealFourSpace} (hz : Continuous z) : IsBoundedContinuous fun u => φ (z u) :=
  ⟨h.1.comp hz, h.2.imp fun _ hC _ => hC _⟩
theorem IsBoundedContinuous.integrable {φ : RealFourSpace → ℝ} (h : IsBoundedContinuous φ) (μ : Measure RealFourSpace) [IsFiniteMeasure μ] : Integrable φ μ := by
  obtain ⟨C, hC⟩ := h.2
  exact Integrable.of_bound h.1.aestronglyMeasurable C (Eventually.of_forall hC)

def IsBoundedDensityPlusAtoms (ν : (RealFourSpace → ℝ) → ℝ) : Prop := ∃ (μ : Measure RealFourSpace) (_ : IsFiniteMeasure μ) (F : Set RealFourSpace) (C : NNReal),
  F.Finite ∧ (∀ φ, IsBoundedContinuous φ → ν φ = ∫ u, φ u ∂μ) ∧ ∀ s, MeasurableSet s → Disjoint s F → μ s ≤ C * volume s

theorem isBoundedDensityPlusAtoms_of_eq_integral_add_sum {ι : Type} [Fintype ι] {f : RealFourSpace → ℝ} (hf : IsBoundedContinuous f) (hi : Integrable f) (h0 : ∀ u, 0 ≤ f u)
    (m : ι → ℝ) (hm : ∀ c, 0 ≤ m c) (a : ι → RealFourSpace) (ν : (RealFourSpace → ℝ) → ℝ)
    (hν : ∀ φ, ν φ = (∫ u, φ u * f u) + ∑ c, m c * φ (a c)) : IsBoundedDensityPlusAtoms ν := by
  obtain ⟨C, hC⟩ := hf.2
  have : IsFiniteMeasure (volume.withDensity fun u => ENNReal.ofReal (f u)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  have : ∀ c, IsFiniteMeasure (ENNReal.ofReal (m c) • Measure.dirac (a c)) := fun c =>
    ⟨by simp⟩
  refine ⟨(volume.withDensity fun u => ENNReal.ofReal (f u)) +
    ∑ c, ENNReal.ofReal (m c) • Measure.dirac (a c), inferInstance, range a, C.toNNReal, finite_range a,
    fun φ hφ => ?_, fun s hs hd => ?_⟩
  · rw [hν, integral_add_measure (hφ.integrable _) (hφ.integrable _), integral_finsetSum_measure fun c _ => hφ.integrable _,
      integral_withDensity_eq_integral_toReal_smul hf.1.measurable.ennreal_ofReal (by simp)]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp [ENNReal.toReal_ofReal (h0 u), mul_comm]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [integral_smul_measure, ENNReal.toReal_ofReal (hm c)]
  · have h2 : (∑ c, ENNReal.ofReal (m c) • Measure.dirac (a c)) s = 0 := by
      rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      have : a c ∉ s := fun h => disjoint_left.1 hd h (mem_range_self c)
      simp [Measure.dirac_apply' _ hs, this]
    rw [Measure.add_apply, h2, add_zero, withDensity_apply _ hs]
    calc _ ≤ ∫⁻ _ in s, (C.toNNReal : ENNReal) := lintegral_mono fun u =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC u))
      _ = _ := by simp

theorem IsBoundedDensityPlusAtoms.continuous_apply_comp_affine {ν : (RealFourSpace → ℝ) → ℝ} (h : IsBoundedDensityPlusAtoms ν) {φ : RealFourSpace → ℝ} (hφ : IsBoundedContinuous φ) :
    Continuous fun p : RealFourSpace × (RealFourSpace →L[ℝ] RealFourSpace) => ν fun u => φ (p.2 (u - p.1)) := by
  obtain ⟨μ, _, F, C, -, hν, -⟩ := h
  have : (fun p : RealFourSpace × (RealFourSpace →L[ℝ] RealFourSpace) => ν fun u => φ (p.2 (u - p.1))) =
      fun p => ∫ u, φ (p.2 (u - p.1)) ∂μ := funext fun p => hν _ (hφ.comp_continuous (by fun_prop))
  rw [this]
  obtain ⟨D, hD⟩ := hφ.2
  refine continuous_of_dominated (bound := fun _ => D)
    (fun p => (hφ.1.comp (by fun_prop)).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun u => hD _) (integrable_const _)
    (Eventually.of_forall fun u => hφ.1.comp (by fun_prop))

theorem weightedVariance_le_integral_norm_sub_sq (μ : Measure RealFourSpace) [IsFiniteMeasure μ] {z : RealFourSpace → RealFourSpace} (hz : Continuous z) (w : RealFourSpace) :
    (∫ u, unitBallBump (z u) ∂μ) * (∫ u, unitBallBump (z u) * ‖z u‖ ^ 2 ∂μ) - ∑ m, (∫ u, unitBallBump (z u) * z u m ∂μ) ^ 2 ≤
      (∫ u, unitBallBump (z u) ∂μ) * ∫ u, unitBallBump (z u) * ‖z u - w‖ ^ 2 ∂μ := by
  have i0 := (isBoundedContinuous_unitBallBump.comp_continuous hz).integrable μ
  have i1 : ∀ m, Integrable (fun u => unitBallBump (z u) * z u m) μ := fun m =>
    ((isBoundedContinuous_unitBallBump_mul (ψ := fun w => w m) (by fun_prop)).comp_continuous hz).integrable μ
  have i2 : ∀ m, Integrable (fun u => unitBallBump (z u) * z u m ^ 2) μ := fun m =>
    ((isBoundedContinuous_unitBallBump_mul (ψ := fun w => w m ^ 2) (by fun_prop)).comp_continuous hz).integrable μ
  have e2 : (∫ u, unitBallBump (z u) * ‖z u‖ ^ 2 ∂μ) = ∑ m, ∫ u, unitBallBump (z u) * z u m ^ 2 ∂μ := by
    rw [← integral_finsetSum _ fun m _ => i2 m]
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have e3 : (∫ u, unitBallBump (z u) * ‖z u - w‖ ^ 2 ∂μ) = ∑ m, ((∫ u, unitBallBump (z u) * z u m ^ 2 ∂μ) -
      2 * w m * (∫ u, unitBallBump (z u) * z u m ∂μ) + w m ^ 2 * ∫ u, unitBallBump (z u) ∂μ) := by
    have i3 : ∀ m, Integrable (fun u => unitBallBump (z u) * z u m ^ 2 - 2 * w m * (unitBallBump (z u) * z u m)) μ :=
      fun m => (i2 m).sub ((i1 m).const_mul _)
    have i4 : ∀ m, Integrable (fun u => unitBallBump (z u) * z u m ^ 2 - 2 * w m * (unitBallBump (z u) * z u m) +
      w m ^ 2 * unitBallBump (z u)) μ := fun m => (i3 m).add (i0.const_mul _)
    have : ∀ m, (∫ u, unitBallBump (z u) * z u m ^ 2 ∂μ) -
      2 * w m * (∫ u, unitBallBump (z u) * z u m ∂μ) + w m ^ 2 * ∫ u, unitBallBump (z u) ∂μ =
        ∫ u, (unitBallBump (z u) * z u m ^ 2 - 2 * w m * (unitBallBump (z u) * z u m) + w m ^ 2 * unitBallBump (z u)) ∂μ :=
      fun m => by
        rw [integral_add (i3 m) (i0.const_mul _),
          integral_sub (i2 m) ((i1 m).const_mul _), integral_const_mul, integral_const_mul]
    simp only [this]
    rw [← integral_finsetSum _ fun m _ => i4 m]
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine integral_congr_ae (Eventually.of_forall fun u => Finset.sum_congr rfl fun m _ => ?_)
    simp only [PiLp.sub_apply]; ring
  rw [e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  nlinarith [sq_nonneg ((∫ u, unitBallBump (z u) * z u m ∂μ) - w m * ∫ u, unitBallBump (z u) ∂μ)]

theorem weightedVariance_le_of_diam_le (μ : Measure RealFourSpace) [IsFiniteMeasure μ] {z : RealFourSpace → RealFourSpace} (hz : Continuous z) {S E : Set RealFourSpace}
    (hE : MeasurableSet E) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ u ∈ S, ∀ u' ∈ S, ‖z u‖ < 2 → ‖z u'‖ < 2 → ‖z u - z u'‖ ≤ d)
    (hS : ∀ u, ‖z u‖ < 2 → u ∈ S ∨ u ∈ E) :
    (∫ u, unitBallBump (z u) ∂μ) * (∫ u, unitBallBump (z u) * ‖z u‖ ^ 2 ∂μ) - ∑ m, (∫ u, unitBallBump (z u) * z u m ∂μ) ^ 2 ≤
      μ.real univ * (μ.real univ * d ^ 2 + 16 * μ.real E) := by
  obtain ⟨w, hw, hw'⟩ : ∃ w : RealFourSpace, ‖w‖ ≤ 2 ∧ ∀ u ∈ S, ‖z u‖ < 2 → ‖z u - w‖ ≤ d := by
    by_cases h : ∃ u ∈ S, ‖z u‖ < 2
    · obtain ⟨u', h1, h2⟩ := h
      exact ⟨z u', h2.le, fun u hu h => hd u hu u' h1 h h2⟩
    · exact ⟨0, by simp, fun u hu h' => (h ⟨u, hu, h'⟩).elim⟩
  refine (weightedVariance_le_integral_norm_sub_sq μ hz w).trans (mul_le_mul ?_ ?_
    (integral_nonneg fun u => mul_nonneg (unitBallBump_nonneg _) (sq_nonneg _)) measureReal_nonneg)
  · simpa using integral_mono ((isBoundedContinuous_unitBallBump.comp_continuous hz).integrable μ) (integrable_const (1 : ℝ)) fun u => unitBallBump_le_one _
  · have hi : Integrable (E.indicator fun _ => (16 : ℝ)) μ := (integrable_const _).indicator hE
    calc _ ≤ ∫ u, (d ^ 2 + E.indicator (fun _ => (16 : ℝ)) u) ∂μ := by
          refine integral_mono (((isBoundedContinuous_unitBallBump_mul (ψ := fun v => ‖v - w‖ ^ 2) (by fun_prop)).comp_continuous hz).integrable μ)
            ((integrable_const _).add hi) fun u => ?_
          have hn : 0 ≤ E.indicator (fun _ => (16 : ℝ)) u := indicator_nonneg (fun _ _ => by norm_num) _
          by_cases hu : unitBallBump (z u) = 0
          · simp only [hu, zero_mul]; positivity
          have h2 := norm_lt_two_of_unitBallBump_ne_zero hu
          have h3 : unitBallBump (z u) * ‖z u - w‖ ^ 2 ≤ ‖z u - w‖ ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) (unitBallBump_le_one _)
          refine h3.trans ?_
          rcases hS u h2 with h | h
          · have := pow_le_pow_left₀ (norm_nonneg _) (hw' u h h2) 2
            linarith
          · have h4 : ‖z u - w‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith)
            have := pow_le_pow_left₀ (norm_nonneg _) h4 2
            simp only [indicator_of_mem h]; nlinarith [sq_nonneg d]
      _ = _ := by
          rw [integral_add (integrable_const _) hi, integral_indicator hE]
          simp [mul_comm]

end BubbleTreeContinuity
end MonopoleEquations
