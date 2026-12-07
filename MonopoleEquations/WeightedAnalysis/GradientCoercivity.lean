import MonopoleEquations.WeightedAnalysis.InnerDiskDerivativeBound
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane FirstOrderOperatorEstimates

theorem gradientTypeCoercive [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightedL2BoundTwoEnds] : GradientTypeCoercive := by
  intro W _ _ _ W' _ _ _ σ γ γs B η hη hB hadj horth htip hfar
  refine ⟨isOrthonormalAnticommuting_of_adjoint_comp_eq_ite γ γs hadj horth, ?_⟩
  have WG := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨C, hC⟩ := (Fact.out : WeightedL2BoundTwoEnds) W η hη
  have hC1 : 1 ≤ max C 1 := le_max_right _ _
  have hCp : 0 < max C 1 := lt_of_lt_of_le one_pos hC1
  obtain ⟨ε, hεpos, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ max C 1 * (2 * ε ^ 2) ≤ 1 / 2 :=
    ⟨1 / (2 * max C 1), by positivity, by
      have h : max C 1 * (2 * (1 / (2 * max C 1)) ^ 2) = 1 / (2 * max C 1) := by
        field_simp
      rw [h, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith⟩
  obtain ⟨Rε, hRε⟩ := htip ε hεpos
  refine ⟨max Rε 10, 1 / (4 * max C 1), by positivity, ?_⟩
  intro f hf hsupp
  have hf' : IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := hf
  have hs : ∀ z, f z ≠ 0 → max Rε 10 < slowWeight z := fun z h => (hsupp z h).1
  have hsε : ∀ z, f z ≠ 0 → Rε < slowWeight z := fun z h => lt_of_le_of_lt (le_max_left _ _) (hs z h)
  have hFi : Integrable (fun z => ‖f z‖ ^ 2 / lengthScale z ^ 2) := integrable_norm_sq_div_lengthScale_sq f hf'.1
  have hGi : Integrable (fun z => ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2) :=
    integrable_norm_sq_div_lengthScale_sq _ (isRapidlyDecaying_firstOrderOperator γ B f hf'.1 hB)
  have hF0 : ∀ z, 0 ≤ ‖f z‖ ^ 2 / lengthScale z ^ 2 := fun z => by positivity
  have hG0 : ∀ z, 0 ≤ ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 := fun z => by positivity
  have hwf : weightedNormSq 0 0 f = ∫ z, ‖f z‖ ^ 2 / lengthScale z ^ 2 := by rw [weightedNormSq, weightedNormIntegrand_zero_zero]
  have hwg : weightedNormSq 0 0 (firstOrderOperator γ B f) = ∫ z, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 := by rw [weightedNormSq, weightedNormIntegrand_zero_zero]
  have hTm : MeasurableSet {z : ℂ | ‖z‖ < 1 / 4} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hFm : MeasurableSet outsideUnitDisk := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hTip : ∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2 ≤
      2 * (∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2) +
        2 * ε ^ 2 * ∫ z, ‖f z‖ ^ 2 / lengthScale z ^ 2 := by
    have h1 : ∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2 ≤
        ∫ z in {z : ℂ | ‖z‖ < 1 / 4},
          (2 * (‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2) + 2 * ε ^ 2 * (‖f z‖ ^ 2 / lengthScale z ^ 2)) :=
      integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
        (((hGi.const_mul 2).add (hFi.const_mul (2 * ε ^ 2))).integrableOn)
        (ae_restrict_of_forall_mem hTm fun z hz =>
          norm_fderiv_apply_add_smul_sq_div_le_of_mem_innerDisk γ γs B η ε Rε hεpos.le hadj horth hRε f hf'.2.1 hsε z hz)
    rw [integral_add (hGi.const_mul 2).integrableOn (hFi.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul] at h1
    have h2 : ∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖f z‖ ^ 2 / lengthScale z ^ 2 ≤ ∫ z, ‖f z‖ ^ 2 / lengthScale z ^ 2 :=
      setIntegral_le_integral hFi (Eventually.of_forall hF0)
    nlinarith [sq_nonneg ε]
  have hFar : ∫ z in outsideUnitDisk, (‖fderiv ℝ f z 1 - (Real.tanh z.re / 2) • f z‖ ^ 2 +
      ‖fderiv ℝ f z Complex.I - (Real.tanh z.im / 2) • f z‖ ^ 2) ≤
        ∫ z in outsideUnitDisk, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hGi.integrableOn
      (ae_restrict_of_forall_mem hFm fun z hz => by
        have hl : lengthScale z = 1 := ((WG.2.2.1 z).2.2.2.2.2.2 (le_of_lt hz)).1
        obtain ⟨e0, e1⟩ := adjoint_firstOrderOperator_eq_of_lengthScale_eq_one γ γs horth B f z hl (hfar z hz).1 (hfar z hz).2
        have := norm_adjoint_sq_add_norm_adjoint_sq_le γ γs hadj horth (firstOrderOperator γ B f z)
        rw [e0, e1] at this
        beta_reduce; rw [hl]; simpa using this)
  have hMid : ∫ z in {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}, ‖f z‖ ^ 2 = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    by_contra hne
    have hfz : f z ≠ 0 := fun h => hne (by simp [h])
    have h1 := hs z hfz
    have h2 := slowWeight_le_ten_of_le_norm_of_norm_le_two z hz.1 hz.2
    have h3 := le_max_right Rε 10
    linarith
  have hsplit : (∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2) +
      (∫ z in outsideUnitDisk, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2) ≤ ∫ z, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 := by
    have hdisj : Disjoint {z : ℂ | ‖z‖ < 1 / 4} outsideUnitDisk := Set.disjoint_left.mpr fun z h1 h2 => by
      simp only [Set.mem_setOf_eq, outsideUnitDisk] at h1 h2; linarith
    rw [← setIntegral_union hdisj hFm hGi.integrableOn hGi.integrableOn]
    exact setIntegral_le_integral hGi (Eventually.of_forall hG0)
  have hGF0 : 0 ≤ ∫ z in outsideUnitDisk, ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 := integral_nonneg hG0
  have hF00 : 0 ≤ ∫ z, ‖f z‖ ^ 2 / lengthScale z ^ 2 := integral_nonneg hF0
  have hT0 : 0 ≤ ∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2 :=
    integral_nonneg fun z => by positivity
  have hFa0 : 0 ≤ ∫ z in outsideUnitDisk, (‖fderiv ℝ f z 1 - (Real.tanh z.re / 2) • f z‖ ^ 2 +
      ‖fderiv ℝ f z Complex.I - (Real.tanh z.im / 2) • f z‖ ^ 2) :=
    integral_nonneg fun z => by positivity
  have hH := hC f hf'.1
  rw [hMid, add_zero, hwf] at hH
  have hX := add_nonneg hT0 hFa0
  have h3 := hH.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hX)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add hTip hFar) hCp.le
  have h5 := mul_le_mul_of_nonneg_right hεC hF00
  rw [hwf, hwg, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

instance instFactGradientCoercive [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightedL2BoundTwoEnds] :
    Fact GradientTypeCoercive := ⟨gradientTypeCoercive⟩

end MonopoleEquations
