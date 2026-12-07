import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedBasic
open scoped Topology ContDiff Nat
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TameFamilyCalculus
open WeightedPuncturedPlane

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)

theorem continuousOn_slowWeight (hW : ScaleFunctionsProperties) : ContinuousOn slowWeight originComplement := (hW.2.2.2.2.2.2.1 : IsWeight slowWeight).contDiffOn.continuousOn
theorem continuousOn_lengthScale (hW : ScaleFunctionsProperties) : ContinuousOn lengthScale originComplement := (hW.2.2.2.2.2.1 : IsWeight lengthScale).contDiffOn.continuousOn
theorem continuousOn_slowWeight_rpow (hW : ScaleFunctionsProperties) (p : ℝ) : ContinuousOn (fun z => slowWeight z ^ p) originComplement :=
  (continuousOn_slowWeight hW).rpow_const fun z _ => Or.inl (slowWeight_pos hW z).ne'

theorem continuousOn_weightedNormIntegrand (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (q : ℝ) (k : ℕ) :
    ContinuousOn (weightedNormIntegrand q k f) originComplement := by
  show ContinuousOn (fun z => slowWeight z ^ (2 * q) * scaledJetNormSq k f z / lengthScale z ^ 2) originComplement
  exact ((continuousOn_slowWeight_rpow hW _).mul (continuousOn_scaledJetNormSq hJ k hf)).div ((continuousOn_lengthScale hW).pow 2)
    fun z _ => (pow_pos (lengthScale_pos z) 2).ne'

theorem integrable_weightedNormIntegrand (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) (k : ℕ)
    (hqp : q + p ≤ -2) : Integrable (weightedNormIntegrand q k f) := by
  obtain ⟨C, hC, hCf⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf k
  have hint : Integrable (fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := hW.2.2.2.2.2.2.2.2.2.2.1
  have hmeas : AEStronglyMeasurable (weightedNormIntegrand q k f) volume := by
    have := (continuousOn_weightedNormIntegrand hW hJ hf.contDiffOn q k).aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_puncturedPlane] at this
  refine (hint.const_mul C).mono' hmeas ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  have he := pow_pos (lengthScale_pos z) 2
  have hq := slowWeight_rpow_pos hW z (2 * q)
  have hw0 : 0 ≤ weightedNormIntegrand q k f z := div_nonneg (mul_nonneg hq.le (scaledJetNormSq_nonneg _ _ _)) he.le
  rw [Real.norm_eq_abs, abs_of_nonneg hw0]
  show slowWeight z ^ (2 * q) * scaledJetNormSq k f z / lengthScale z ^ 2 ≤ C * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2)
  rw [mul_div_assoc']
  refine (div_le_div_iff_of_pos_right he).2 ?_
  have h2 : slowWeight z ^ (2 * q) * slowWeight z ^ (2 * p) ≤ slowWeight z ^ (-4 : ℝ) := by
    rw [← slowWeight_rpow_two_mul_add hW]; exact slowWeight_rpow_le_rpow_of_le hW z (by linarith)
  calc slowWeight z ^ (2 * q) * scaledJetNormSq k f z ≤ slowWeight z ^ (2 * q) * (C * slowWeight z ^ (2 * p)) :=
        mul_le_mul_of_nonneg_left (hCf z hz) hq.le
    _ = C * (slowWeight z ^ (2 * q) * slowWeight z ^ (2 * p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC

theorem exists_scaledJetNormSq_le_of_slowWeight_le (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (k : ℕ)
    (p R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, slowWeight z ≤ R → scaledJetNormSq k f z ≤ C * slowWeight z ^ (2 * p) := by
  have hK : IsCompact {z | z ∈ originComplement ∧ slowWeight z ≤ R} := hW.2.2.2.2.2.2.2.2.2.1 R
  have hc : ContinuousOn (fun z => scaledJetNormSq k f z / slowWeight z ^ (2 * p)) {z | z ∈ originComplement ∧ slowWeight z ≤ R} :=
    ((continuousOn_scaledJetNormSq hJ k hf).div (continuousOn_slowWeight_rpow hW _) (fun z _ => (slowWeight_rpow_pos hW z _).ne')).mono fun z hz => hz.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun z hz hR => ?_⟩
  have h1 := hC z ⟨hz, hR⟩
  rw [Real.norm_eq_abs] at h1
  have : scaledJetNormSq k f z / slowWeight z ^ (2 * p) ≤ max C 0 := (le_abs_self _).trans (h1.trans (le_max_left _ _))
  rwa [div_le_iff₀ (slowWeight_rpow_pos hW z _)] at this

theorem isOpen_puncturedPlane_inter_slowWeight_preimage_Ioi (hW : ScaleFunctionsProperties) (R : ℝ) : IsOpen (originComplement ∩ slowWeight ⁻¹' Ioi R) :=
  (continuousOn_slowWeight hW).isOpen_inter_preimage isOpen_puncturedPlane isOpen_Ioi

theorem isRapidlyDecaying_of_eq_zero_of_lt_slowWeight (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {f : ℂ → A} {R : ℝ} (hf : ContDiffOn ℝ ∞ f originComplement)
    (h0 : ∀ z ∈ originComplement, R < slowWeight z → f z = 0) : IsRapidlyDecaying f := by
  intro p
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_of_slowWeight_le hW hJ hf k p R
  refine ⟨C, fun z hz => ?_⟩
  by_cases hR : slowWeight z ≤ R
  · exact hCf z hz hR
  · have he : f =ᶠ[𝓝 z] fun _ => (0 : A) := by
      filter_upwards [(isOpen_puncturedPlane_inter_slowWeight_preimage_Ioi hW R).mem_nhds ⟨hz, not_le.1 hR⟩] with w hw
      exact h0 w hw.1 hw.2
    rw [scaledJetNormSq_congr_of_eventuallyEq hJ k he, scaledJetNormSq_const, norm_zero]
    have := slowWeight_rpow_pos hW z (2 * p)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem isScaledDerivBounded_of_eqOn_open_cover (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {f g g' : ℂ → A} {p : ℝ} {O O' : Set ℂ}
    (hf : ContDiffOn ℝ ∞ f originComplement) (hO : IsOpen O) (hO' : IsOpen O')
    (hR : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (hg : EqOn f g O) (hg' : EqOn f g' O')
    (tg : IsScaledDerivBounded p g) (tg' : IsScaledDerivBounded p g') : IsScaledDerivBounded p f := by
  obtain ⟨R, hR⟩ := hR
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C, hC, hCf⟩ := exists_scaledJetNormSq_le_of_slowWeight_le hW hJ hf k p R
  obtain ⟨D, hD, hDg⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW tg k
  obtain ⟨D', hD', hDg'⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW tg' k
  refine ⟨C + D + D', fun z hz => ?_⟩
  have hp := (slowWeight_rpow_pos hW z (2 * p)).le
  by_cases hr : slowWeight z ≤ R
  · exact (hCf z hz hr).trans (by nlinarith)
  · rcases hR z hz (not_le.1 hr) with h | h
    · rw [scaledJetNormSq_congr_of_eventuallyEq hJ k (hg.eventuallyEq_of_mem (hO.mem_nhds h))]
      exact (hDg z hz).trans (by nlinarith)
    · rw [scaledJetNormSq_congr_of_eventuallyEq hJ k (hg'.eventuallyEq_of_mem (hO'.mem_nhds h))]
      exact (hDg' z hz).trans (by nlinarith)

theorem isScaledDerivBounded_zero_contDiff_comp (hW : ScaleFunctionsProperties) {f : ℂ → A} {G : A → A'} (hA : FiniteDimensional ℝ A)
    (hG : ContDiff ℝ ∞ G) (hf : IsScaledDerivBounded 0 f) : IsScaledDerivBounded 0 (G ∘ f) := by
  have := hA
  refine ⟨hG.comp_contDiffOn hf.contDiffOn, fun k => ?_⟩
  obtain ⟨M, hM⟩ := exists_norm_le_mul_slowWeight_rpow hW hf
  obtain ⟨C, hC, hCf⟩ := exists_nonneg_scaledJetNormSq_le_of_isScaledDerivBounded hW hf k
  have hcG : Continuous fun y => ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i G y‖ :=
    continuous_finsetSum _ fun i _ =>
      (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨CG, hCG⟩ := (isCompact_closedBall (0 : A) M).exists_bound_of_continuousOn hcG.continuousOn
  set B := max 1 (√C) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨∑ n ∈ Finset.range (k + 1), (n ! * CG * B ^ n) ^ 2, fun z hz => ?_⟩
  rw [mul_zero, Real.rpow_zero, mul_one]
  have hfz : f z ∈ Metric.closedBall (0 : A) M := by
    have := hM z hz; rw [Real.rpow_zero, mul_one] at this; simpa using this
  have hell := lengthScale_pos z
  have hfj : ∀ j, j ≤ k → ‖iteratedFDeriv ℝ j f z‖ ≤ B / lengthScale z ^ j := by
    intro j hj
    have h1 := sq_scaled_norm_iteratedFDeriv_le_scaledJetNormSq hj f z
    have h2 := hCf z hz
    rw [mul_zero, Real.rpow_zero, mul_one] at h2
    have h3 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ √C :=
      Real.le_sqrt_of_sq_le (h1.trans h2)
    rw [le_div_iff₀ (pow_pos hell j), mul_comm]
    exact h3.trans (le_max_right _ _)
  unfold scaledJetNormSq
  refine Finset.sum_le_sum fun n hn => ?_
  have hnk : n ≤ k := by simp at hn; omega
  refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg hell.le _) (norm_nonneg _)) ?_ 2
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := n) (s := originComplement) (t := univ) (x := z)
    (N := ∞) hG.contDiffOn hf.contDiffOn (by exact_mod_cast le_top) uniqueDiffOn_univ isOpen_puncturedPlane.uniqueDiffOn
    (mapsTo_univ _ _) hz (C := CG) (D := B / lengthScale z) (fun i hi => by
      rw [iteratedFDerivWithin_univ]
      have := hCG (f z) hfz
      rw [Real.norm_eq_abs] at this
      refine le_trans ?_ ((le_abs_self _).trans this)
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G (f z)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane hz]
      refine (hfj i (by omega)).trans ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_right (le_self_pow₀ hB1 (by omega)) (pow_pos hell i).le)
  rw [iteratedFDerivWithin_of_isOpen n isOpen_puncturedPlane hz] at h
  calc lengthScale z ^ n * ‖iteratedFDeriv ℝ n (G ∘ f) z‖ ≤ lengthScale z ^ n * (n ! * CG * (B / lengthScale z) ^ n) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hell.le _)
    _ = n ! * CG * B ^ n := by rw [div_pow]; field_simp

end TameFamilyCalculus
end MonopoleEquations
