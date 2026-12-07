import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedIntegrabilityImprovement
open WeightedPuncturedPlane

theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := zero_lt_one.trans_le (one_le_slowWeight z)
theorem lengthScale_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
theorem isWeight_lengthScale [Fact ScaleFunctionsProperties] : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isWeight_slowWeight [Fact ScaleFunctionsProperties] : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem ae_mem_puncturedPlane : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ originComplement :=
  compl_mem_ae_iff.mpr (measure_singleton 0)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {j k : ℕ} (h : j ≤ k) (f : ℂ → W) (z : ℂ) : scaledJetNormSq j f z ≤ scaledJetNormSq k f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => sq_nonneg _

theorem weightedNormIntegrand_nonneg [Fact ScaleFunctionsProperties] (p : ℝ) (k : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (slowWeight_pos z).le _) (scaledJetNormSq_nonneg _ _ _)) (sq_nonneg _)

theorem weightedNormIntegrand_mono [Fact ScaleFunctionsProperties] {p q : ℝ} {j k : ℕ} (hq : q ≤ p) (hj : j ≤ k) (f : ℂ → W) (z : ℂ) :
    weightedNormIntegrand q j f z ≤ weightedNormIntegrand p k f z := by
  unfold weightedNormIntegrand
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_slowWeight z) (by linarith)) (scaledJetNormSq_mono hj f z)
    (scaledJetNormSq_nonneg _ _ _) (Real.rpow_nonneg (slowWeight_pos z).le _)

theorem continuousOn_weightedNormIntegrand [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (p : ℝ) (k : ℕ) {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) :
    ContinuousOn (weightedNormIntegrand p k f) originComplement :=
  ((isWeight_slowWeight.contDiffOn.continuousOn.rpow_const fun z _ => Or.inl (slowWeight_pos z).ne').mul
    (((Fact.out : ScaledJetCalculus) W W W k).1 f hf).1).div (isWeight_lengthScale.contDiffOn.continuousOn.pow 2)
    fun z _ => pow_ne_zero _ (lengthScale_pos z).ne'

theorem aestronglyMeasurable_weightedNormIntegrand [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (p : ℝ) (k : ℕ) {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) :
    AEStronglyMeasurable (weightedNormIntegrand p k f) volume := by
  have := (continuousOn_weightedNormIntegrand p k hf).aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
  rw [show originComplement = ({0}ᶜ : Set ℂ) from rfl, MeasureTheory.restrict_compl_singleton] at this
  exact this

theorem integrable_weightedNormIntegrand_of_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] {p q : ℝ} {j k : ℕ} (hq : q ≤ p) (hj : j ≤ k) {f : ℂ → W}
    (hf : ContDiffOn ℝ ∞ f originComplement) (hi : Integrable (weightedNormIntegrand p k f)) : Integrable (weightedNormIntegrand q j f) :=
  hi.mono' (aestronglyMeasurable_weightedNormIntegrand q j hf) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedNormIntegrand_nonneg _ _ _ _)]; exact weightedNormIntegrand_mono hq hj f z)

theorem integrable_of_eventually_eq_of_integral_le {F : ℕ → ℂ → ℝ} {G : ℂ → ℝ} {M : ℝ} (hF : ∀ n, Integrable (F n))
    (hF0 : ∀ n z, 0 ≤ F n z) (hM : ∀ n, ∫ z, F n z ≤ M)
    (hlim : ∀ᵐ z ∂(volume : Measure ℂ), ∀ᶠ n in atTop, F n z = G z) : Integrable G := by
  have hmG : AEStronglyMeasurable G volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).1)
      (hlim.mono fun z hz => tendsto_const_nhds.congr' (hz.mono fun n h => h.symm))
  have hG0 : 0 ≤ᵐ[volume] G := hlim.mono fun z hz => by
    obtain ⟨n, hn⟩ := hz.exists; rw [← hn]; exact hF0 n z
  refine ⟨hmG, (hasFiniteIntegral_iff_ofReal hG0).2 ?_⟩
  have h1 : ∫⁻ z, ENNReal.ofReal (G z) = ∫⁻ z, liminf (fun n => ENNReal.ofReal (F n z)) atTop := by
    refine lintegral_congr_ae (hlim.mono fun z hz => ?_)
    exact ((tendsto_const_nhds (x := ENNReal.ofReal (G z))).congr'
      (hz.mono fun n h => by simp [h])).liminf_eq.symm
  have h2 := lintegral_liminf_le' (μ := volume) (u := atTop)
    (f := fun n z => ENNReal.ofReal (F n z)) fun n => (hF n).1.aemeasurable.ennreal_ofReal
  have h3 : ∀ n, ∫⁻ z, ENNReal.ofReal (F n z) ≤ ENNReal.ofReal M := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (Eventually.of_forall (hF0 n))]
    exact ENNReal.ofReal_le_ofReal (hM n)
  calc ∫⁻ z, ENNReal.ofReal (G z) ≤ ENNReal.ofReal M := by
        rw [h1]; exact h2.trans (liminf_le_of_frequently_le' (Frequently.of_forall h3))
    _ < ⊤ := ENNReal.ofReal_lt_top

end WeightedIntegrabilityImprovement
end MonopoleEquations
