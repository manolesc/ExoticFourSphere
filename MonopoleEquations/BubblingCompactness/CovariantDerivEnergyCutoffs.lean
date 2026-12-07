import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.AnnulusCutoffFunctions
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivEnergyEstimate

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem iteratedCovariantDerivNormSq_one (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 1 u x = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  unfold iteratedCovariantDerivNormSq
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ (fun I => by
    simp [List.ofFn_succ, iteratedCovariantDerivAlong])
end

theorem continuous_mul_of_tsupport_subset {U : Set RealFourSpace} (hU : IsOpen U) {χ f : RealFourSpace → ℝ} (hχ : Continuous χ)
    (ht : tsupport χ ⊆ U) (hf : ContinuousOn f U) : Continuous (fun y => χ y * f y) :=
  continuous_of_tsupport fun x hx => hχ.continuousAt.mul
    (hf.continuousAt (hU.mem_nhds (ht (tsupport_mul_subset_left hx))))

theorem integrable_mul_of_tsupport_subset {U : Set RealFourSpace} (hU : IsOpen U) {χ f : RealFourSpace → ℝ} (hχ : Continuous χ)
    (hs : HasCompactSupport χ) (ht : tsupport χ ⊆ U) (hf : ContinuousOn f U) :
    Integrable (fun y => χ y * f y) :=
  (continuous_mul_of_tsupport_subset hU hχ ht hf).integrable_of_hasCompactSupport (hs.mul_right (f' := f))

theorem exists_cutoff_ball : ∃ C0, 0 ≤ C0 ∧ ∀ (z : RealFourSpace) (b : ℝ), 0 < b → b ≤ 1 →
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball z (2 * b) ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ ball z b, χ y = 1) ∧
      ∫ y, (|χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖) ≤ C0 * b ^ 2 := by
  open SpinorAnnulusEnergy in
  obtain ⟨C1, hC1, h1⟩ := exists_integral_rescaledBumpJetSum_le outerBump (outerBump.contDiff (n := ⊤)) (tsupport_contDiffBump_subset_closedBall_two outerBump (by norm_num [outerBump]))
  refine ⟨C1, hC1, fun z b hb hb1 => ?_⟩
  have ho1 : SpinorAnnulusEnergy.outerBump.rIn = 1 := rfl
  have ho2 : SpinorAnnulusEnergy.outerBump.rOut = 3 / 2 := rfl
  have aff : ContDiff ℝ ∞ (fun y : RealFourSpace => b⁻¹ • (y - z)) :=
    (contDiff_id.sub contDiff_const).const_smul b⁻¹
  have c1 : ContDiff ℝ ∞ (fun y => SpinorAnnulusEnergy.outerBump (b⁻¹ • (y - z))) :=
    (SpinorAnnulusEnergy.outerBump.contDiff (n := ⊤)).comp aff
  refine ⟨fun y => SpinorAnnulusEnergy.outerBump (b⁻¹ • (y - z)), c1, ?_⟩
  have nb : ∀ y : RealFourSpace, ‖y - z‖ = dist y z := fun y => (dist_eq_norm y z).symm
  have hsupp : Function.support (fun y => SpinorAnnulusEnergy.outerBump (b⁻¹ • (y - z))) ⊆
      closedBall z (3 * b / 2) := by
    intro y hy
    rw [Function.mem_support] at hy
    rw [mem_closedBall]
    by_contra hc
    rw [not_le] at hc
    exact hy (SpinorAnnulusEnergy.contDiffBump_inv_smul_sub_eq_zero _ hb z y (by rw [ho2, nb]; linarith))
  have hts := closure_minimal hsupp isClosed_closedBall
  refine ⟨(isCompact_closedBall z (3 * b / 2)).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans (closedBall_subset_ball (by linarith)), fun y => ⟨SpinorAnnulusEnergy.outerBump.nonneg,
    SpinorAnnulusEnergy.outerBump.le_one⟩, fun y hy => SpinorAnnulusEnergy.contDiffBump_inv_smul_sub_eq_one _ hb z y ?_, ?_⟩
  · rw [ho1, nb]; rw [mem_ball] at hy; linarith
  · exact (h1 z b hb hb1).2

end CovariantDerivEnergyEstimate
end MonopoleEquations
