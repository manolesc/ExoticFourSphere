import MonopoleEquations.RoundFourSphere.SpinorSectionKernelMembership
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointL2Kernel

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {v : TwoChartConnection r s}

theorem mem_chiralAdjointKernel_of_mem_chiralAdjointL2Kernel [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact ChiralOperatorSolvableOrthogonalToKernel] (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ)
    (hv : v.IsSmoothAntiSelfDual) {ψ : RealFourSpace → V} (hψ : ψ ∈ v.chiralAdjointL2Kernel P) : ψ ∈ v.chiralAdjointKernel P := by
  let Zs : Submodule ℝ (RealFourSpace → V) :=
    { carrier := v.chiralAdjointKernel P
      add_mem' := fun {a b} ha hb => by
        convert add_smul_mem_chiralAdjointKernel hP τ hv ha hb 1 using 1; ext y; simp
      zero_mem' := zero_mem_chiralAdjointKernel
      smul_mem' := fun c x hx => by
        convert add_smul_mem_chiralAdjointKernel hP τ hv zero_mem_chiralAdjointKernel hx c using 1; ext y; simp }
  have hZs : ∀ k ∈ Zs, ContinuousSqIntegrable k := fun k hk => by
    obtain ⟨h1, -, h2⟩ := mem_chiralAdjointL2Kernel_of_mem_chiralAdjointKernel hP τ hv hk
    exact ⟨h1.continuous, h2⟩
  haveI : FiniteDimensional ℝ Zs := by
    have h := ((Fact.out : ChiralOperatorSolvableOrthogonalToKernel) r s V P τ hP v hv).1
    have e : Submodule.span ℝ (v.chiralAdjointKernel P) = Zs := Submodule.span_eq Zs
    rwa [e] at h
  have gψ : ContinuousSqIntegrable ψ := ⟨hψ.1.continuous, hψ.2.2⟩
  obtain ⟨z, hz⟩ := invConformalWeightedForm_surjective Zs hZs (weightedInnerDual Zs hZs (fun y => (roundConformalFactor y)⁻¹) continuous_roundConformalFactor_inv 2 abs_roundConformalFactor_inv_le_two ψ gψ)
  have hzZ : (z : RealFourSpace → V) ∈ v.chiralAdjointKernel P := z.2
  set ψ' : RealFourSpace → V := fun y => ψ y + (-1 : ℝ) • (z : RealFourSpace → V) y with hψ'
  have hψ'O : ψ' ∈ v.chiralAdjointL2Kernel P := add_smul_mem_chiralAdjointL2Kernel hv hψ (mem_chiralAdjointL2Kernel_of_mem_chiralAdjointKernel hP τ hv hzZ) (-1)
  have gψ' : ContinuousSqIntegrable ψ' := ⟨hψ'O.1.continuous, hψ'O.2.2⟩
  have orth : ∀ k : Zs, ∫ y, (roundConformalFactor y)⁻¹ * ⟪ψ' y, (k : RealFourSpace → V) y⟫ = 0 := by
    intro k
    have h1 := LinearMap.congr_fun hz k
    rw [invConformalWeightedForm_apply, weightedInnerDual_apply] at h1
    rw [hψ', integral_mul_inner_add_smul_left continuous_roundConformalFactor_inv abs_roundConformalFactor_inv_le_two (hZs k k.2) gψ (hZs z z.2), h1]
    ring
  have key : ∀ y0, ψ' y0 = 0 := by
    intro y0
    let b : ContDiffBump y0 := ⟨1, 2, one_pos, one_lt_two⟩
    have hb : ContDiff ℝ ∞ b := b.contDiff
    set f : RealFourSpace → V := fun y => b y • ψ' y with hf
    have hfs : ContDiff ℝ ∞ f := hb.smul hψ'O.1
    have hfc : HasCompactSupport f := b.hasCompactSupport.smul_right
    have hfneg : v.IsNegativeSpinorSection P 5 f := isNegativeSpinorSection_of_hasCompactSupport hP τ hv 5 hfs hfc
    have gf : ContinuousSqIntegrable f := by
      obtain ⟨h1, C, hC⟩ := contDiff_and_norm_sq_le_of_isNegativeSpinorSection hP τ hv 5 hfneg
      exact ⟨h1.continuous, integrable_norm_sq_of_le_decay h1.continuous (by norm_num) hC⟩
    obtain ⟨z2, hz2⟩ := invConformalWeightedForm_surjective Zs hZs
      (weightedInnerDual Zs hZs (fun _ => (1 : ℝ)) continuous_const 1 (fun _ => by simp) f gf)
    have hpneg : v.IsNegativeSpinorSection P 5 (fun y => (roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y) := isNegativeSpinorSection_inv_roundConformalFactor_smul hP τ hv z2.2.1
    have gpz : ContinuousSqIntegrable (fun y => (roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y) := by
      obtain ⟨h1, C, hC⟩ := contDiff_and_norm_sq_le_of_isNegativeSpinorSection hP τ hv 5 hpneg
      exact ⟨h1.continuous, integrable_norm_sq_of_le_decay h1.continuous (by norm_num) hC⟩
    set f' : RealFourSpace → V := fun y => f y + (-1 : ℝ) • ((roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y) with hf'
    have hf'neg : v.IsNegativeSpinorSection P 5 f' := isNegativeSpinorSection_add_smul hP τ hv 5 hfneg hpneg (-1)
    obtain ⟨hf's, C', hC'⟩ := contDiff_and_norm_sq_le_of_isNegativeSpinorSection hP τ hv 5 hf'neg
    have gf' : ContinuousSqIntegrable f' := ⟨hf's.continuous, integrable_norm_sq_of_le_decay hf's.continuous (by norm_num) hC'⟩
    have h1M : ∀ y : RealFourSpace, |(fun _ : RealFourSpace => (1 : ℝ)) y| ≤ 1 := fun _ => by simp
    have horth : ∀ κ ∈ v.chiralAdjointKernel P, (∫ y, ⟪f' y, κ y⟫) = 0 := by
      intro κ hκ
      have h1 := LinearMap.congr_fun hz2 ⟨κ, hκ⟩
      rw [invConformalWeightedForm_apply, weightedInnerDual_apply] at h1
      have gκ := hZs κ hκ
      have h2 : ∫ y, ⟪f' y, κ y⟫ =
          (∫ y, ⟪f y, κ y⟫) + (-1) * ∫ y, ⟪(roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y, κ y⟫ := by
        simpa only [one_mul] using integral_mul_inner_add_smul_left continuous_const h1M gκ gf gpz (-1)
      have e2 : ∫ y, ⟪(roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y, κ y⟫ =
          ∫ y, (roundConformalFactor y)⁻¹ * ⟪(z2 : RealFourSpace → V) y, κ y⟫ := by
        congr 1; ext y; rw [real_inner_smul_left]
      have e3 : ∫ y, (1 : ℝ) * ⟪f y, κ y⟫ = ∫ y, ⟪f y, κ y⟫ := by simp
      rw [h2, e2]
      change _ + -1 * (∫ y, (roundConformalFactor y)⁻¹ * ⟪(z2 : RealFourSpace → V) y, κ y⟫) = 0
      rw [h1, e3]
      ring
    obtain ⟨χ, hχSP, hχD⟩ := ((Fact.out : ChiralOperatorSolvableOrthogonalToKernel) r s V P τ hP v hv).2 f' hf'neg horth
    obtain ⟨hχs, Cχ, hCχ⟩ := contDiff_and_norm_sq_le_of_isPositiveSpinorSection hP τ hv 3 hχSP
    obtain ⟨-, hmP, hmM⟩ := (Fact.out : GaugeConnectionIdentities).connections_isMetricOn (P := P) hP flat_isSmoothOn_univ hv.contDiff_potential.contDiffOn
    have hDT := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol (P := P) Frame.flat univ v.potential hP
    have eD : covariantFirstOrderOperator Frame.flat (P.positiveSpinorConnection Frame.flat v.potential) P.symbol χ = f' := funext hχD
    have hψ0 : ∀ y, covariantFirstOrderOperator Frame.flat (P.negativeSpinorConnection Frame.flat v.potential) P.adjointSymbol ψ' y = 0 := fun y => by
      have := hψ'O.2.1 y
      simpa [QuaternionicRepresentation.chiralOperatorAdjoint] using this
    have hg := integral_inner_firstOrderOperator_eq_zero_of_sq_integrable hmP hmM hDT hχs hψ'O.1 hψ0
      (integrable_norm_sq_of_le_decay hχs.continuous le_rfl hCχ) gψ'.2 (by rw [eD]; exact gf'.2)
    rw [eD] at hg
    have hfψ : ∫ y, b y * ‖ψ' y‖ ^ 2 = 0 := by
      have h1 : ∫ y, ⟪f' y, ψ' y⟫ =
          (∫ y, ⟪f y, ψ' y⟫) + (-1) * ∫ y, ⟪(roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y, ψ' y⟫ := by
        simpa only [one_mul] using integral_mul_inner_add_smul_left continuous_const h1M gψ' gf gpz (-1)
      have h2 : ∫ y, ⟪(roundConformalFactor y)⁻¹ • (z2 : RealFourSpace → V) y, ψ' y⟫ = 0 := by
        rw [← orth z2]; congr 1; ext y; rw [real_inner_smul_left, real_inner_comm]
      have h3 : ∫ y, ⟪f y, ψ' y⟫ = ∫ y, b y * ‖ψ' y‖ ^ 2 := by
        congr 1; ext y; rw [hf, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [← h3]
      rw [hg, h2, mul_zero, add_zero] at h1
      exact h1.symm
    have hcont : Continuous fun y => b y * ‖ψ' y‖ ^ 2 := hb.continuous.mul (gψ'.1.norm.pow 2)
    have hint : Integrable fun y => b y * ‖ψ' y‖ ^ 2 :=
      gψ'.2.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg b.nonneg, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity) b.le_one)
    have hz0 := apply_eq_zero_of_integral_eq_zero hcont (fun y => mul_nonneg b.nonneg (by positivity)) hint hfψ y0
    have hb0 : b y0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (show (0 : ℝ) ≤ 1 by norm_num))
    simp only [hb0, one_mul, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hz0
    exact hz0
  have hψz : ψ = (z : RealFourSpace → V) := by
    funext y
    have h := key y
    simp only [hψ', neg_one_smul] at h
    exact add_neg_eq_zero.1 h
  rw [hψz]
  exact hzZ

end ChiralAdjointL2Kernel

theorem chiralAdjointL2KernelEqKernel [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact ChiralOperatorSolvableOrthogonalToKernel] : ChiralAdjointL2KernelEqKernel := by
  intro r s V _ _ _ P τ hP v hv
  ext ψ
  exact ⟨fun h => ChiralAdjointL2Kernel.mem_chiralAdjointKernel_of_mem_chiralAdjointL2Kernel hP τ hv h, fun h => ChiralAdjointL2Kernel.mem_chiralAdjointL2Kernel_of_mem_chiralAdjointKernel hP τ hv h⟩

instance instFactOperatorIdentity [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact ChiralOperatorSolvableOrthogonalToKernel] :
    Fact ChiralAdjointL2KernelEqKernel := ⟨chiralAdjointL2KernelEqKernel⟩

end MonopoleEquations
