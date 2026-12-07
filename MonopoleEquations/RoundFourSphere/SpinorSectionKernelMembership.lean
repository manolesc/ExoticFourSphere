import MonopoleEquations.RoundFourSphere.WeightedInnerDuality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {v : TwoChartConnection r s}

theorem contDiff_and_norm_sq_le_of_isNegativeSpinorSection [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual) (n : ℕ)
    {u : RealFourSpace → V} (hu : v.IsNegativeSpinorSection P n u) :
    ContDiff ℝ ∞ u ∧ ∃ C, ∀ y, ‖u y‖ ^ 2 ≤ C * ((1 + ‖y‖ ^ 2)⁻¹) ^ n := by
  obtain ⟨u1, hw⟩ := hu
  obtain ⟨h1, h2⟩ := negativeAction_clutchingTransition_unitary hP τ hv
  exact ⟨hw.contDiff, (((Fact.out : WeightedSectionCalculus) V _ _ n h1 h2).1 u u1 hw).1⟩

theorem contDiff_and_norm_sq_le_of_isPositiveSpinorSection [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual) (n : ℕ)
    {u : RealFourSpace → V} (hu : v.IsPositiveSpinorSection P n u) :
    ContDiff ℝ ∞ u ∧ ∃ C, ∀ y, ‖u y‖ ^ 2 ≤ C * ((1 + ‖y‖ ^ 2)⁻¹) ^ n := by
  obtain ⟨u1, hw⟩ := hu
  obtain ⟨h1, h2⟩ := positiveAction_clutchingTransition_unitary hP τ hv
  exact ⟨hw.contDiff, (((Fact.out : WeightedSectionCalculus) V _ _ n h1 h2).1 u u1 hw).1⟩

theorem isNegativeSpinorSection_add_smul [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual) (n : ℕ)
    {u u' : RealFourSpace → V} (hu : v.IsNegativeSpinorSection P n u) (hu' : v.IsNegativeSpinorSection P n u') (c : ℝ) :
    v.IsNegativeSpinorSection P n (fun y => u y + c • u' y) := by
  obtain ⟨u1, hw⟩ := hu
  obtain ⟨u1', hw'⟩ := hu'
  obtain ⟨h1, h2⟩ := negativeAction_clutchingTransition_unitary hP τ hv
  exact ⟨u1 + c • u1', (((Fact.out : WeightedSectionCalculus) V _ _ n h1 h2).1 u u1 hw).2.2.2.2 c u' u1' hw'⟩

theorem isNegativeSpinorSection_inv_roundConformalFactor_smul [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual)
    {u : RealFourSpace → V} (hu : v.IsNegativeSpinorSection P 3 u) : v.IsNegativeSpinorSection P 5 (fun y => (roundConformalFactor y)⁻¹ • u y) := by
  obtain ⟨u1, hw⟩ := hu
  obtain ⟨h1, h2⟩ := negativeAction_clutchingTransition_unitary hP τ hv
  exact ⟨_, (((Fact.out : WeightedSectionCalculus) V _ _ 3 h1 h2).1 u u1 hw).2.1⟩

theorem isNegativeSpinorSection_of_hasCompactSupport [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual) (n : ℕ)
    {u : RealFourSpace → V} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : v.IsNegativeSpinorSection P n u := by
  obtain ⟨h1, h2⟩ := negativeAction_clutchingTransition_unitary hP τ hv
  obtain ⟨u1, hw, -⟩ := ((Fact.out : WeightedSectionCalculus) V _ _ n h1 h2).2.2.1 u hu hc
  exact ⟨u1, hw⟩

theorem mem_chiralAdjointL2Kernel_of_mem_chiralAdjointKernel [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual) {ψ : RealFourSpace → V}
    (h : ψ ∈ v.chiralAdjointKernel P) : ψ ∈ v.chiralAdjointL2Kernel P := by
  obtain ⟨hsm, hD⟩ := h
  obtain ⟨hs, C, hC⟩ := contDiff_and_norm_sq_le_of_isNegativeSpinorSection hP τ hv 3 hsm
  exact ⟨hs, hD, integrable_norm_sq_of_le_decay hs.continuous le_rfl hC⟩

theorem add_smul_mem_chiralAdjointKernel [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (hv : v.IsSmoothAntiSelfDual) {u u' : RealFourSpace → V}
    (hu : u ∈ v.chiralAdjointKernel P) (hu' : u' ∈ v.chiralAdjointKernel P) (c : ℝ) : (fun y => u y + c • u' y) ∈ v.chiralAdjointKernel P := by
  refine ⟨isNegativeSpinorSection_add_smul hP τ hv 3 hu.1 hu'.1 c, fun y => ?_⟩
  rw [chiralOperatorAdjoint_add_smul _ (contDiff_and_norm_sq_le_of_isNegativeSpinorSection hP τ hv 3 hu.1).1 (contDiff_and_norm_sq_le_of_isNegativeSpinorSection hP τ hv 3 hu'.1).1, hu.2 y, hu'.2 y]
  simp

theorem zero_mem_chiralAdjointKernel : (0 : RealFourSpace → V) ∈ v.chiralAdjointKernel P := by
  refine ⟨⟨0, ⟨contDiff_const, contDiff_const, fun y _ => by simp⟩⟩, fun y => ?_⟩
  simp [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, flat_directionalDeriv]

theorem add_smul_mem_chiralAdjointL2Kernel (hv : v.IsSmoothAntiSelfDual) {u u' : RealFourSpace → V} (hu : u ∈ v.chiralAdjointL2Kernel P) (hu' : u' ∈ v.chiralAdjointL2Kernel P) (c : ℝ) :
    (fun y => u y + c • u' y) ∈ v.chiralAdjointL2Kernel P := by
  refine ⟨hu.1.add (hu'.1.const_smul c), fun y => ?_, (continuousSqIntegrable_add_smul ⟨hu.1.continuous, hu.2.2⟩
    ⟨hu'.1.continuous, hu'.2.2⟩ c).2⟩
  rw [chiralOperatorAdjoint_add_smul _ hu.1 hu'.1, hu.2.1 y, hu'.2.1 y]
  simp

end ChiralAdjointL2Kernel
end MonopoleEquations
