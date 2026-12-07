import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
import MonopoleEquations.BubblingCompactness.CovariantDerivEnergyCutoffs
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmallBallEnergyBound

theorem pow_three_le_mul_pow_four_add_inv_pow_three (t l : ℝ) (ht : 0 ≤ t) (hl : 0 < l) : t ^ 3 ≤ l * t ^ 4 + l⁻¹ ^ 3 := by
  have hli : 0 < l⁻¹ := inv_pos.2 hl
  by_cases h : 1 ≤ l * t
  · have h3 : 0 ≤ t ^ 3 := by positivity
    have h4 : 0 ≤ l⁻¹ ^ 3 := by positivity
    have : t ^ 3 ≤ (l * t) * t ^ 3 := le_mul_of_one_le_left h3 h
    nlinarith
  · rw [not_le] at h
    have h1 : t ≤ l⁻¹ := by
      rw [← one_div, le_div_iff₀ hl]
      linarith
    have h3 := pow_le_pow_left₀ ht h1 3
    have h4 : 0 ≤ l * t ^ 4 := by positivity
    linarith

theorem sqrt_mul_sqrt_sqrt_le_mul_add_inv_pow_three (u l : ℝ) (hu : 0 ≤ u) (hl : 0 < l) : √u * √(√u) ≤ l * u + l⁻¹ ^ 3 := by
  have h2 : (√(√u)) ^ 2 = √u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have h1 : (√u) ^ 2 = u := Real.sq_sqrt hu
  have h := pow_three_le_mul_pow_four_add_inv_pow_three (√(√u)) l (Real.sqrt_nonneg _) hl
  have e3 : (√(√u)) ^ 3 = √u * √(√u) := by
    rw [pow_succ, h2]
  have e4 : (√(√u)) ^ 4 = u := by
    calc (√(√u)) ^ 4 = ((√(√u)) ^ 2) ^ 2 := by ring
      _ = u := by rw [h2, h1]
  rwa [e3, e4] at h

theorem integral_iteratedCovariantDerivNormSq_le_of_pointwise_bound (hcomm : CovariantDerivCommutatorIdentities) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (f : RealFourSpace → ℝ) (S S' : Set RealFourSpace) (A B B0 : ℝ) (χ : RealFourSpace → ℝ)
    (hS'o : IsOpen S') (hS_meas : MeasurableSet S) (he : e.IsSmoothOn S') (hM : Γ.IsMetricOn S')
    (hψ : ContDiffOn ℝ ∞ ψ S') (hf : IntegrableOn f S') (hf0 : ∀ y ∈ S', 0 ≤ f y)
    (hpt : ∀ y ∈ S', |⟪ψ y, sumCovariantDerivSq e Γ ψ y⟫| ≤ A + B * (f y + iteratedCovariantDerivNormSq e Γ 1 ψ y))
    (hB : 0 ≤ B) (hB2 : B ≤ 1 / 2)
    (hχc : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) (hχt : tsupport χ ⊆ S')
    (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (hχ1 : ∀ y ∈ S, χ y = 1)
    (hIL : |∫ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y| ≤ B0) :
    ∫ y in S, iteratedCovariantDerivNormSq e Γ 1 ψ y ≤ B0 + 2 * A * (∫ y, χ y) + 2 * B * ∫ y in S', f y := by
  open CovariantDerivEnergyEstimate in
  have hcc := hcomm W e S' Γ ψ he hM.contDiffOn hψ
  set h := fun y => iteratedCovariantDerivNormSq e Γ 1 ψ y with hh_def
  set g := fun y => ⟪ψ y, sumCovariantDerivSq e Γ ψ y⟫ with hg_def
  have hhnn : ∀ y, 0 ≤ h y := fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcovc : ∀ i, ContinuousOn (covariantDerivAlong e Γ i ψ) S' := fun i => (hcc.1 [i]).continuousOn
  have hhc : ContinuousOn h S' := by
    have : h = fun y => ∑ i, ‖covariantDerivAlong e Γ i ψ y‖ ^ 2 := funext fun y => iteratedCovariantDerivNormSq_one _ _ _ _
    rw [this]
    exact continuousOn_finsetSum _ fun i _ => ((hcovc i).norm).pow 2
  have hlapc : ContinuousOn (sumCovariantDerivSq e Γ ψ) S' :=
    continuousOn_finsetSum _ fun i _ => (hcc.1 [i, i]).continuousOn
  have hgc : ContinuousOn g S' := hψ.continuousOn.inner hlapc
  have hχcont : Continuous χ := hχc.continuous
  have hIh := integrable_mul_of_tsupport_subset hS'o hχcont hχs hχt hhc
  have hIg := integrable_mul_of_tsupport_subset hS'o hχcont hχs hχt hgc
  have hIχ : Integrable χ := hχcont.integrable_of_hasCompactSupport hχs
  have hχ0 : ∀ y, y ∉ S' → χ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hχt h)
  have hpe : ∀ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y = 2 * (χ y * h y) + 2 * (χ y * g y) := by
    intro y
    by_cases hy : y ∈ S'
    · rw [((hcc.2.2 hM) y hy).2]
      simp only [hh_def, hg_def, iteratedCovariantDerivNormSq_one]
      ring
    · rw [hχ0 y hy]; ring
  have hI : ∫ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y =
      2 * (∫ y, χ y * h y) + 2 * ∫ y, χ y * g y := by
    rw [show (fun y => χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y) =
      fun y => 2 * (χ y * h y) + 2 * (χ y * g y) from funext hpe,
      integral_add (hIh.const_mul 2) (hIg.const_mul 2), integral_const_mul, integral_const_mul]
  have hX : ∫ y in S, h y ≤ ∫ y, χ y * h y := by
    rw [setIntegral_congr_fun hS_meas
      (fun y hy => by show h y = χ y * h y; rw [hχ1 y hy, one_mul] : EqOn h (fun y => χ y * h y) S)]
    exact setIntegral_le_integral hIh
      (Eventually.of_forall fun y => mul_nonneg (hχ01 y).1 (hhnn y))
  have hX0 : 0 ≤ ∫ y, χ y * h y :=
    integral_nonneg fun y => mul_nonneg (hχ01 y).1 (hhnn y)
  have hS'm : MeasurableSet S' := hS'o.measurableSet
  have hF : Integrable (S'.indicator f) := IntegrableOn.integrable_indicator hf hS'm
  have hG : Integrable (fun y => A * χ y + B * S'.indicator f y + B * (χ y * h y)) :=
    ((hIχ.const_mul A).add (hF.const_mul B)).add (hIh.const_mul B)
  have hY : |∫ y, χ y * g y| ≤
      A * (∫ y, χ y) + B * (∫ y in S', f y) + B * ∫ y, χ y * h y := by
    have h1 : ‖∫ y, χ y * g y‖ ≤ ∫ y, (A * χ y + B * S'.indicator f y + B * (χ y * h y)) := by
      refine norm_integral_le_of_norm_le hG (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ S'
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 y).1]
        have h2 : χ y * |g y| ≤ χ y * (A + B * (f y + h y)) :=
          mul_le_mul_of_nonneg_left (hpt y hy) (hχ01 y).1
        have h3 : χ y * (B * f y) ≤ B * f y :=
          mul_le_of_le_one_left (mul_nonneg hB (hf0 y hy)) (hχ01 y).2
        nlinarith
      · rw [indicator_of_notMem hy, hχ0 y hy]; simp
    have hs : Integrable (fun y => A * χ y + B * S'.indicator f y) :=
      (hIχ.const_mul A).add (hF.const_mul B)
    rw [integral_add hs (hIh.const_mul B),
      integral_add (hIχ.const_mul A) (hF.const_mul B), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_indicator hS'm, Real.norm_eq_abs] at h1
    exact h1
  rw [hI] at hIL
  have a1 := le_abs_self (2 * (∫ y, χ y * h y) + 2 * ∫ y, χ y * g y)
  have a3 := neg_abs_le (∫ y, χ y * g y)
  have a4 : B * (∫ y, χ y * h y) ≤ 1 / 2 * ∫ y, χ y * h y :=
    mul_le_mul_of_nonneg_right hB2 hX0
  show ∫ y in S, h y ≤ _
  linarith

theorem smallBallGradientEnergyBound_of_identities (hIL : IntegralCutoffFrameSecondDerivBound) (hcomm : CovariantDerivCommutatorIdentities) : SmallBallGradientEnergyBound := by
  intro K κ E
  obtain ⟨C0, hC0, hcut⟩ := CovariantDerivEnergyEstimate.exists_cutoff_ball
  obtain ⟨CI, hCI, hIL'⟩ := hIL K
  set V := volume.real (ball (0 : RealFourSpace) 1) with hV_def
  have hV : 0 ≤ V := measureReal_nonneg
  set c : ℝ := 1 / (2 * (κ ^ 2 + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hκ2 : 0 ≤ κ ^ 2 := by positivity
  refine ⟨CI * κ ^ 2 * C0 + 2 * κ ^ 2 * (16 * V) * (1 + c⁻¹ ^ 3) + 2 * κ ^ 2 * c * |E| + 1,
    by positivity, ?_⟩
  intro W _ _ e Γ ψ f z b hb hb1 he hFB hM hψ hfI hfE hbd
  obtain ⟨χ, hχc, hχs, hχt, hχ01, hχ1, hχI⟩ := hcut z b hb hb1
  set S' := ball z (2 * b) with hS'
  have hS'o : IsOpen S' := isOpen_ball
  set l := c * b with hl_def
  have hl : 0 < l := by positivity
  have hwb : ∀ y ∈ S', |‖ψ y‖ ^ 2| ≤ κ ^ 2 := by
    intro y hy
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd y hy).2.1 2
  have hIL1 := hIL' e S' (fun y => ‖ψ y‖ ^ 2) χ (κ ^ 2) he hFB (hψ.norm_sq ℝ) hχc hχs hχt hwb
  have hB0 : |∫ y, χ y * frameSumSecondDeriv e (fun y => ‖ψ y‖ ^ 2) y| ≤ CI * κ ^ 2 * (C0 * b ^ 2) :=
    hIL1.trans (mul_le_mul_of_nonneg_left hχI (by positivity))
  have hBle : κ ^ 2 * l ≤ 1 / 2 := by
    have h1 : κ ^ 2 * c ≤ 1 / 2 := by
      rw [hc_def, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ κ ^ 2 * c := by positivity
    calc κ ^ 2 * l = κ ^ 2 * c * b := by rw [hl_def]; ring
      _ ≤ κ ^ 2 * c * 1 := mul_le_mul_of_nonneg_left hb1 h2
      _ ≤ 1 / 2 := by linarith
  have hpt : ∀ y ∈ S', |⟪ψ y, sumCovariantDerivSq e Γ ψ y⟫| ≤
      κ ^ 2 * (1 + l⁻¹ ^ 3) + κ ^ 2 * l * (f y + iteratedCovariantDerivNormSq e Γ 1 ψ y) := by
    intro y hy
    obtain ⟨hf0, hψb, hLb⟩ := hbd y hy
    have hκ : 0 ≤ κ := (norm_nonneg _).trans hψb
    have hu : 0 ≤ f y + iteratedCovariantDerivNormSq e Γ 1 ψ y :=
      add_nonneg hf0 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 := sqrt_mul_sqrt_sqrt_le_mul_add_inv_pow_three _ l hu hl
    have h4 : ‖sumCovariantDerivSq e Γ ψ y‖ ≤ κ * (1 + (l * (f y + iteratedCovariantDerivNormSq e Γ 1 ψ y) + l⁻¹ ^ 3)) :=
      hLb.trans (mul_le_mul_of_nonneg_left (by linarith) hκ)
    calc |⟪ψ y, sumCovariantDerivSq e Γ ψ y⟫| ≤ ‖ψ y‖ * ‖sumCovariantDerivSq e Γ ψ y‖ := abs_real_inner_le_norm _ _
      _ ≤ κ * (κ * (1 + (l * (f y + iteratedCovariantDerivNormSq e Γ 1 ψ y) + l⁻¹ ^ 3))) :=
        mul_le_mul hψb h4 (norm_nonneg _) hκ
      _ = _ := by ring
  have hmain := integral_iteratedCovariantDerivNormSq_le_of_pointwise_bound hcomm e Γ ψ f (ball z b) S' (κ ^ 2 * (1 + l⁻¹ ^ 3)) (κ ^ 2 * l) _ χ hS'o
    measurableSet_ball he hM hψ hfI (fun y hy => (hbd y hy).1) hpt (by positivity)
    hBle hχc hχs hχt hχ01 hχ1 hB0
  have hχ0 : ∀ y, y ∉ S' → χ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hχt h)
  have hvol : ∫ y, χ y ≤ 16 * V * b ^ 4 := by
    have hIχ : Integrable χ := hχc.continuous.integrable_of_hasCompactSupport hχs
    have h1 : ∫ y, χ y = ∫ y in S', χ y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hχ0).symm
    have h2 : ∫ y in S', χ y ≤ ∫ y in S', (1 : ℝ) :=
      setIntegral_mono_on hIχ.integrableOn
        (integrableOn_const (measure_ball_lt_top.ne)) hS'o.measurableSet
        (fun y _ => (hχ01 y).2)
    have h3 : ∫ y in S', (1 : ℝ) = 16 * V * b ^ 4 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, hS', SpinorAnnulusEnergy.volume_real_ball_eq_pow_mul z (by positivity)]
      ring
    linarith
  have hχI0 : 0 ≤ ∫ y, χ y := integral_nonneg fun y => (hχ01 y).1
  have hb2 : b ^ 2 ≤ b := by nlinarith
  have hb4 : b ^ 4 ≤ b := by
    have : b ^ 4 = b * b ^ 3 := by ring
    rw [this]
    exact mul_le_of_le_one_right hb.le (pow_le_one₀ hb.le hb1)
  have t1 : CI * κ ^ 2 * (C0 * b ^ 2) ≤ CI * κ ^ 2 * C0 * b := by
    have : 0 ≤ CI * κ ^ 2 * C0 := by positivity
    calc CI * κ ^ 2 * (C0 * b ^ 2) = CI * κ ^ 2 * C0 * b ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb2 this
  have t2 : 2 * (κ ^ 2 * (1 + l⁻¹ ^ 3)) * (∫ y, χ y) ≤
      2 * κ ^ 2 * (16 * V) * (1 + c⁻¹ ^ 3) * b := by
    have e1 : (1 + l⁻¹ ^ 3) * b ^ 4 = b ^ 4 + c⁻¹ ^ 3 * b := by
      rw [hl_def]; field_simp
    have h0 : 0 ≤ 2 * (κ ^ 2 * (1 + l⁻¹ ^ 3)) := by positivity
    have hci : 0 ≤ c⁻¹ ^ 3 := by positivity
    calc 2 * (κ ^ 2 * (1 + l⁻¹ ^ 3)) * (∫ y, χ y)
        ≤ 2 * (κ ^ 2 * (1 + l⁻¹ ^ 3)) * (16 * V * b ^ 4) := mul_le_mul_of_nonneg_left hvol h0
      _ = 2 * κ ^ 2 * (16 * V) * ((1 + l⁻¹ ^ 3) * b ^ 4) := by ring
      _ = 2 * κ ^ 2 * (16 * V) * (b ^ 4 + c⁻¹ ^ 3 * b) := by rw [e1]
      _ ≤ 2 * κ ^ 2 * (16 * V) * (b + c⁻¹ ^ 3 * b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have t3 : 2 * (κ ^ 2 * l) * ∫ y in S', f y ≤ 2 * κ ^ 2 * c * |E| * b := by
    have h1 : ∫ y in S', f y ≤ |E| := hfE.trans (le_abs_self E)
    calc 2 * (κ ^ 2 * l) * ∫ y in S', f y ≤ 2 * (κ ^ 2 * l) * |E| :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [hl_def]; ring
  nlinarith

end SmallBallEnergyBound

theorem smallBallGradientEnergyBound_holds [Fact IntegralCutoffFrameSecondDerivBound] [Fact CovariantDerivCommutatorIdentities] : SmallBallGradientEnergyBound :=
  SmallBallEnergyBound.smallBallGradientEnergyBound_of_identities Fact.out Fact.out

instance instFactSmallBallGradientEnergyBound [Fact IntegralCutoffFrameSecondDerivBound] [Fact CovariantDerivCommutatorIdentities] : Fact SmallBallGradientEnergyBound :=
  ⟨smallBallGradientEnergyBound_holds⟩

end MonopoleEquations
