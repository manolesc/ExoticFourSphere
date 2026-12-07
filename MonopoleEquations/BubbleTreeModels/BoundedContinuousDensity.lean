import MonopoleEquations.BubbleTreeModels.UnitBallBumpSubtreeMass
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters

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

theorem IsBoundedContinuous.integrable_mul {φ f : RealFourSpace → ℝ} (h : IsBoundedContinuous φ) (hf : Integrable f) : Integrable fun u => φ u * f u := by
  obtain ⟨C, hC⟩ := h.2
  exact hf.bdd_mul h.1.aestronglyMeasurable (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs]; exact hC u)

theorem exists_finiteMeasure_of_density_add_atoms {ι : Type} [Fintype ι] {f : RealFourSpace → ℝ} (hf : IsBoundedContinuous f) (hi : Integrable f) (h0 : ∀ u, 0 ≤ f u)
    (m : ι → ℝ) (hm : ∀ c, 0 ≤ m c) (a : ι → RealFourSpace) (ν : (RealFourSpace → ℝ) → ℝ)
    (hν : ∀ φ, ν φ = (∫ u, φ u * f u) + ∑ c, m c * φ (a c)) :
    ∃ μ : Measure RealFourSpace, IsFiniteMeasure μ ∧ ∀ φ, IsBoundedContinuous φ → ν φ = ∫ u, φ u ∂μ := by
  have : IsFiniteMeasure (volume.withDensity fun u => ENNReal.ofReal (f u)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  have : ∀ c, IsFiniteMeasure (ENNReal.ofReal (m c) • Measure.dirac (a c)) := fun c =>
    ⟨by simp⟩
  refine ⟨(volume.withDensity fun u => ENNReal.ofReal (f u)) +
    ∑ c, ENNReal.ofReal (m c) • Measure.dirac (a c), inferInstance, fun φ hφ => ?_⟩
  rw [hν, integral_add_measure (hφ.integrable _) (hφ.integrable _), integral_finsetSum_measure fun c _ => hφ.integrable _,
    integral_withDensity_eq_integral_toReal_smul hf.1.measurable.ennreal_ofReal (by simp)]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [ENNReal.toReal_ofReal (h0 u), mul_comm]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp [integral_smul_measure, ENNReal.toReal_ofReal (hm c)]

theorem integral_mul_integral_bump_norm_sub_sq_eq (μ : Measure RealFourSpace) [IsFiniteMeasure μ] {z : RealFourSpace → RealFourSpace} (hz : Continuous z) (w : RealFourSpace) :
    (∫ u, unitBallBump (z u) ∂μ) * ∫ u, unitBallBump (z u) * ‖z u - w‖ ^ 2 ∂μ =
      ((∫ u, unitBallBump (z u) ∂μ) * (∫ u, unitBallBump (z u) * ‖z u‖ ^ 2 ∂μ) -
        ∑ m, (∫ u, unitBallBump (z u) * z u m ∂μ) ^ 2) +
      ∑ m, ((∫ u, unitBallBump (z u) * z u m ∂μ) - w m * ∫ u, unitBallBump (z u) ∂μ) ^ 2 := by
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
  rw [e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

theorem continuous_rescaledCoord {r s k : ℕ} {V : Type} (Λ : ChartPotentialData r s V k) (y : RealFourSpace) (l : ℝ) : Continuous (Λ.rescaledCoord y l) := by
  unfold ChartPotentialData.rescaledCoord; fun_prop

theorem exists_energySpread_eq_localMass_mul_energyFunctional {r s k : ℕ} {V : Type} (Λ : ChartPotentialData r s V k) {μ : Measure RealFourSpace} [IsFiniteMeasure μ]
    (hν : ∀ φ, IsBoundedContinuous φ → Λ.energyFunctional φ = ∫ u, φ u ∂μ) (y : RealFourSpace) (l : ℝ) (h0 : Λ.localMass y l ≠ 0) :
    ∃ w : RealFourSpace, Λ.energySpread y l = Λ.localMass y l * Λ.energyFunctional fun u => unitBallBump (Λ.rescaledCoord y l u) * ‖Λ.rescaledCoord y l u - w‖ ^ 2 := by
  have hz := continuous_rescaledCoord Λ y l
  set z := Λ.rescaledCoord y l
  have hm0 : Λ.localMass y l = ∫ u, unitBallBump (z u) ∂μ := hν _ (isBoundedContinuous_unitBallBump.comp_continuous hz)
  obtain ⟨w, hw⟩ : ∃ w : RealFourSpace, w = WithLp.toLp 2 fun m => (∫ u, unitBallBump (z u) * z u m ∂μ) / Λ.localMass y l :=
    ⟨_, rfl⟩
  refine ⟨w, ?_⟩
  have e := integral_mul_integral_bump_norm_sub_sq_eq μ hz w
  have h2 : ∑ m, ((∫ u, unitBallBump (z u) * z u m ∂μ) - w m * ∫ u, unitBallBump (z u) ∂μ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun m _ => by
      rw [hw]
      simp only
      rw [← hm0, div_mul_cancel₀ _ h0, sub_self]; ring
  rw [h2, add_zero] at e
  rw [hν _ ((isBoundedContinuous_unitBallBump_mul (ψ := fun v => ‖v - _‖ ^ 2) (by fun_prop)).comp_continuous hz), hm0, e]
  unfold ChartPotentialData.energySpread ChartPotentialData.localMass
  rw [hν _ (isBoundedContinuous_unitBallBump.comp_continuous hz), hν _ ((isBoundedContinuous_unitBallBump_mul (ψ := fun w => ‖w‖ ^ 2) (by fun_prop)).comp_continuous hz)]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hν _ ((isBoundedContinuous_unitBallBump_mul (ψ := fun w => w m) (by fun_prop)).comp_continuous hz)]

theorem integral_pos_of_continuous_of_nonneg_of_pos {F : RealFourSpace → ℝ} (hF : Continuous F) (h0 : ∀ u, 0 ≤ F u) (hi : Integrable F) {u1 : RealFourSpace}
    (h1 : 0 < F u1) : 0 < ∫ u, F u := by
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  exact (isOpen_ne_fun hF continuous_const).measure_pos _ ⟨u1, h1.ne'⟩

end ChartTreeParameters
end MonopoleEquations
