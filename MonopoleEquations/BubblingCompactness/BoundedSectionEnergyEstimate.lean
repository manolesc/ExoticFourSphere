import MonopoleEquations.BubblingCompactness.CovariantDerivEnergyCutoffs
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivEnergyEstimate

theorem integral_iteratedCovariantDerivNormSq_le_of_bounded (hcomm : CovariantDerivCommutatorIdentities) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (w : RealFourSpace → ℝ) (S S' : Set RealFourSpace) (κ B : ℝ) (χ : RealFourSpace → ℝ)
    (hS'o : IsOpen S') (hSmeas : MeasurableSet S) (he : e.IsSmoothOn S') (hM : Γ.IsMetricOn S')
    (hψ : ContDiffOn ℝ ∞ ψ S') (hw : IntegrableOn w S')
    (hbd : ∀ y ∈ S', ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤ w y)
    (hχc : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) (hχt : tsupport χ ⊆ S')
    (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (hχ1 : ∀ y ∈ S, χ y = 1)
    (hIL : |∫ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y| ≤ B) :
    ∫ y in S, iteratedCovariantDerivNormSq e Γ 1 ψ y ≤ B / 2 + κ * ∫ y in S', w y := by
  have hcc := hcomm W e S' Γ ψ he hM.contDiffOn hψ
  set f := fun y => iteratedCovariantDerivNormSq e Γ 1 ψ y with hf_def
  set g := fun y => ⟪ψ y, sumCovariantDerivSq e Γ ψ y⟫ with hg_def
  have hfnn : ∀ y, 0 ≤ f y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcovc : ∀ i, ContinuousOn (covariantDerivAlong e Γ i ψ) S' := fun i => (hcc.1 [i]).continuousOn
  have hfc : ContinuousOn f S' := by
    have : f = fun y => ∑ i, ‖covariantDerivAlong e Γ i ψ y‖ ^ 2 := funext fun y => iteratedCovariantDerivNormSq_one _ _ _ _
    rw [this]
    exact continuousOn_finsetSum _ fun i _ => ((hcovc i).norm).pow 2
  have hlapc : ContinuousOn (sumCovariantDerivSq e Γ ψ) S' :=
    continuousOn_finsetSum _ fun i _ => (hcc.1 [i, i]).continuousOn
  have hgc : ContinuousOn g S' := hψ.continuousOn.inner hlapc
  have hχcont : Continuous χ := hχc.continuous
  have hIf := integrable_mul_of_tsupport_subset hS'o hχcont hχs hχt hfc
  have hIg := integrable_mul_of_tsupport_subset hS'o hχcont hχs hχt hgc
  have hχ0 : ∀ y, y ∉ S' → χ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hχt h)
  have hpt : ∀ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y = 2 * (χ y * f y) + 2 * (χ y * g y) := by
    intro y
    by_cases hy : y ∈ S'
    · rw [((hcc.2.2 hM) y hy).2]
      simp only [hf_def, hg_def, iteratedCovariantDerivNormSq_one]
      ring
    · rw [hχ0 y hy]; ring
  have hI : ∫ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y =
      2 * (∫ y, χ y * f y) + 2 * ∫ y, χ y * g y := by
    rw [show (fun y => χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y) =
      fun y => 2 * (χ y * f y) + 2 * (χ y * g y) from funext hpt,
      integral_add (hIf.const_mul 2) (hIg.const_mul 2), integral_const_mul, integral_const_mul]
  have hX : ∫ y in S, f y ≤ ∫ y, χ y * f y := by
    rw [setIntegral_congr_fun hSmeas
      (fun y hy => by show f y = χ y * f y; rw [hχ1 y hy, one_mul] : EqOn f (fun y => χ y * f y) S)]
    exact setIntegral_le_integral hIf
      (Eventually.of_forall fun y => mul_nonneg (hχ01 y).1 (hfnn y))
  have hS'm : MeasurableSet S' := hS'o.measurableSet
  have hind : Integrable (S'.indicator fun y => κ * w y) :=
    IntegrableOn.integrable_indicator (hw.const_mul κ) hS'm
  have hY : |∫ y, χ y * g y| ≤ κ * ∫ y in S', w y := by
    have h1 : ‖∫ y, χ y * g y‖ ≤ ∫ y, S'.indicator (fun y => κ * w y) y := by
      refine norm_integral_le_of_norm_le hind (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ S'
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 y).1]
        obtain ⟨h1, h2⟩ := hbd y hy
        have h3 : |g y| ≤ ‖ψ y‖ * ‖sumCovariantDerivSq e Γ ψ y‖ := abs_real_inner_le_norm _ _
        have h4 : ‖ψ y‖ * ‖sumCovariantDerivSq e Γ ψ y‖ ≤ κ * w y :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 y).2).trans (h3.trans h4)
      · rw [indicator_of_notMem hy, hχ0 y hy, zero_mul, norm_zero]
    rw [integral_indicator hS'm, integral_const_mul, Real.norm_eq_abs] at h1
    exact h1
  rw [hI] at hIL
  have a1 := le_abs_self (2 * (∫ y, χ y * f y) + 2 * ∫ y, χ y * g y)
  have a3 := neg_abs_le (∫ y, χ y * g y)
  show ∫ y in S, f y ≤ _
  linarith

theorem boundedSectionEnergyEstimate_of_identities (hIL : IntegralCutoffFrameSecondDerivBound) (hcomm : CovariantDerivCommutatorIdentities) : BoundedSectionEnergyEstimate := by
  intro K
  obtain ⟨C0a, hC0a, hcutA⟩ := SpinorAnnulusEnergy.exists_cutoff_annulus_integral_le
  obtain ⟨C0b, hC0b, hcutB⟩ := exists_cutoff_ball
  obtain ⟨CI, hCI, hIL'⟩ := hIL K
  refine ⟨CI * (C0a + C0b) + 1, by positivity, ?_⟩
  intro W _ _ e Γ ψ w z b κ S S' hb hb2 hSS he hFB hM hψ hw hbd
  obtain ⟨χ, hχc, hχs, hχt, hχ01, hχ1, hχI, hS'o, hSmeas⟩ : ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ S' ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ (∀ y ∈ S, χ y = 1) ∧
      ∫ y, (|χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖) ≤ (C0a + C0b) * b ^ 2 ∧
      IsOpen S' ∧ MeasurableSet S := by
    have hb2' : 0 ≤ b ^ 2 := by positivity
    rcases hSS with ⟨rfl, rfl⟩ | ⟨a, ha, hab, rfl, rfl⟩
    · obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hcutB z b hb (by linarith)
      refine ⟨χ, h1, h2, h3, h4, h5, h6.trans ?_, isOpen_ball, measurableSet_ball⟩
      nlinarith
    · obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hcutA z a b ha hab (by linarith)
      refine ⟨χ, h1, h2, h3, h4, h5, h6.trans ?_, isOpen_ball.sdiff isClosed_closedBall,
        (isOpen_ball.sdiff isClosed_closedBall).measurableSet⟩
      nlinarith
  have hwb : ∀ y ∈ S', |‖ψ y‖ ^ 2| ≤ κ ^ 2 := by
    intro y hy
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd y hy).1 2
  have hIL1 := hIL' e S' (fun y => ‖ψ y‖ ^ 2) χ (κ ^ 2) he hFB (hψ.norm_sq ℝ) hχc hχs hχt hwb
  have hB : |∫ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y| ≤ CI * κ ^ 2 * ((C0a + C0b) * b ^ 2) :=
    hIL1.trans (mul_le_mul_of_nonneg_left hχI (by positivity))
  have hc := integral_iteratedCovariantDerivNormSq_le_of_bounded hcomm e Γ ψ w S S' κ _ χ hS'o hSmeas he hM hψ hw hbd hχc hχs hχt hχ01 hχ1 hB
  have hκw : 0 ≤ κ * ∫ y in S', w y := by
    by_cases hne : S'.Nonempty
    · obtain ⟨y0, hy0⟩ := hne
      have hκ : 0 ≤ κ := (norm_nonneg _).trans (hbd y0 hy0).1
      refine mul_nonneg hκ (setIntegral_nonneg hS'o.measurableSet fun y hy => ?_)
      exact (norm_nonneg _).trans (hbd y hy).2
    · rw [not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty, integral_zero_measure,
        mul_zero]
  set X := κ * ∫ y in S', w y
  set T := CI * (C0a + C0b)
  have hT : 0 ≤ T := by positivity
  have hY : 0 ≤ κ ^ 2 * b ^ 2 := by positivity
  have hTX := mul_nonneg hT hκw
  have hTY := mul_nonneg hT hY
  have e1 : CI * κ ^ 2 * ((C0a + C0b) * b ^ 2) = T * (κ ^ 2 * b ^ 2) := by ring
  rw [e1] at hc
  nlinarith

end CovariantDerivEnergyEstimate

theorem boundedSectionEnergyEstimate_holds [Fact IntegralCutoffFrameSecondDerivBound] [Fact CovariantDerivCommutatorIdentities] : BoundedSectionEnergyEstimate :=
  CovariantDerivEnergyEstimate.boundedSectionEnergyEstimate_of_identities Fact.out Fact.out

instance instFactBoundedSectionEnergyEstimate [Fact IntegralCutoffFrameSecondDerivBound] [Fact CovariantDerivCommutatorIdentities] : Fact BoundedSectionEnergyEstimate :=
  ⟨boundedSectionEnergyEstimate_holds⟩

end MonopoleEquations
