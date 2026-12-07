import MonopoleEquations.WeightedAnalysis.ScaledJetInnerProduct
open scoped Topology ContDiff RealInnerProductSpace
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedJetInnerProduct
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def weightedJetIntegrand (i : ℕ) (f g : ℂ → W) (z : ℂ) : ℝ := slowWeight z ^ (2 * i) * scaledJetInner i f g z / lengthScale z ^ 2

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem weightedJetIntegrand_zero (f g : ℂ → W) (z : ℂ) : weightedJetIntegrand 0 f g z = ⟪f z, g z⟫ / lengthScale z ^ 2 := by
  simp [weightedJetIntegrand, scaledJetInner, sumCoordInner]

theorem weightedJetIntegrand_comm (i : ℕ) (f g : ℂ → W) (z : ℂ) : weightedJetIntegrand i f g z = weightedJetIntegrand i g f z := by
  rw [weightedJetIntegrand, weightedJetIntegrand, scaledJetInner_comm]

theorem weightedJetIntegrand_self_nonneg (i : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ weightedJetIntegrand i f f z := by
  unfold weightedJetIntegrand
  have := scaledJetInner_self_nonneg i f z
  have : 0 ≤ slowWeight z ^ (2 * i) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  positivity

theorem weightedNormIntegrand_natCast (k : ℕ) (f : ℂ → W) (z : ℂ) :
    weightedNormIntegrand (k : ℝ) k f z = slowWeight z ^ (2 * k) * scaledJetNormSq k f z / lengthScale z ^ 2 := by
  unfold weightedNormIntegrand
  rw [show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → W) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {i k : ℕ} (h : i ≤ k) (f : ℂ → W) (z : ℂ) : scaledJetNormSq i f z ≤ scaledJetNormSq k f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => sq_nonneg _

theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1

theorem continuousOn_lengthScale [Fact ScaleFunctionsProperties] : ContinuousOn lengthScale originComplement := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1.contDiffOn.continuousOn

theorem continuousOn_slowWeight [Fact ScaleFunctionsProperties] : ContinuousOn slowWeight originComplement := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1.contDiffOn.continuousOn

theorem abs_weightedJetIntegrand_le (i : ℕ) (f g : ℂ → W) (z : ℂ) :
    |weightedJetIntegrand i f g z| ≤ 2 ^ i * (weightedNormIntegrand (i : ℝ) i f z + weightedNormIntegrand (i : ℝ) i g z) := by
  have h0 : 0 ≤ slowWeight z ^ (2 * i) / lengthScale z ^ 2 := by
    have : 0 ≤ slowWeight z ^ (2 * i) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    positivity
  have e : weightedJetIntegrand i f g z = slowWeight z ^ (2 * i) / lengthScale z ^ 2 * scaledJetInner i f g z := by unfold weightedJetIntegrand; ring
  rw [e, abs_mul, abs_of_nonneg h0, weightedNormIntegrand_natCast, weightedNormIntegrand_natCast]
  calc slowWeight z ^ (2 * i) / lengthScale z ^ 2 * |scaledJetInner i f g z|
      ≤ slowWeight z ^ (2 * i) / lengthScale z ^ 2 * (2 ^ i * (scaledJetNormSq i f z + scaledJetNormSq i g z)) :=
        mul_le_mul_of_nonneg_left (abs_scaledJetInner_le i f g z) h0
    _ = _ := by ring

theorem weightedJetIntegrand_self_le [Fact ScaleFunctionsProperties] {i k : ℕ} (hik : i ≤ k) (f : ℂ → W) (z : ℂ) :
    weightedJetIntegrand i f f z ≤ 2 ^ k * weightedNormIntegrand (k : ℝ) k f z := by
  rw [weightedNormIntegrand_natCast]
  have hr : slowWeight z ^ (2 * i) ≤ slowWeight z ^ (2 * k) := pow_le_pow_right₀ (one_le_slowWeight z) (by omega)
  have hr0 : 0 ≤ slowWeight z ^ (2 * i) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have h2 : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hik
  have hq1 := scaledJetInner_self_le i f z
  have hj := scaledJetNormSq_mono hik f z
  have hj0 := scaledJetNormSq_nonneg i f z
  have hl := lengthScale_pos z
  unfold weightedJetIntegrand
  rw [div_le_iff₀ (by positivity)]
  calc slowWeight z ^ (2 * i) * scaledJetInner i f f z ≤ slowWeight z ^ (2 * i) * (2 ^ i * scaledJetNormSq i f z) :=
        mul_le_mul_of_nonneg_left hq1 hr0
    _ ≤ slowWeight z ^ (2 * k) * (2 ^ k * scaledJetNormSq k f z) :=
        mul_le_mul hr (mul_le_mul h2 hj hj0 (by positivity)) (mul_nonneg (by positivity) hj0) (hr0.trans hr)
    _ = 2 ^ k * (slowWeight z ^ (2 * k) * scaledJetNormSq k f z / lengthScale z ^ 2) * lengthScale z ^ 2 := by field_simp

theorem weightedNormIntegrand_le_weightedJetIntegrand (k : ℕ) (f : ℂ → W) (z : ℂ) : weightedNormIntegrand (k : ℝ) k f z ≤ 2 ^ k * weightedJetIntegrand k f f z := by
  rw [weightedNormIntegrand_natCast]
  have hr0 : 0 ≤ slowWeight z ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have hl := lengthScale_pos z
  have h := mul_le_mul_of_nonneg_left (scaledJetNormSq_le_scaledJetInner_self k f z) hr0
  unfold weightedJetIntegrand
  rw [div_le_iff₀ (by positivity)]
  calc slowWeight z ^ (2 * k) * scaledJetNormSq k f z ≤ slowWeight z ^ (2 * k) * (2 ^ k * scaledJetInner k f f z) := h
    _ = 2 ^ k * (slowWeight z ^ (2 * k) * scaledJetInner k f f z / lengthScale z ^ 2) * lengthScale z ^ 2 := by field_simp

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)

theorem integrable_of_continuousOn_of_abs_le {Φ g : ℂ → ℝ} (hΦ : ContinuousOn Φ originComplement) (hg : Integrable g)
    (hb : ∀ z ∈ originComplement, |Φ z| ≤ g z) : Integrable Φ := by
  have hm : AEStronglyMeasurable Φ volume := by
    have := hΦ.aestronglyMeasurable (μ := volume) isOpen_puncturedPlane.measurableSet
    rwa [originComplement, restrict_compl_singleton] at this
  refine hg.mono' hm ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  rw [Real.norm_eq_abs]; exact hb z hz

theorem continuousOn_weightedJetIntegrand [Fact ScaleFunctionsProperties] {f g : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) (hg : ContDiffOn ℝ ∞ g originComplement)
    (i : ℕ) : ContinuousOn (weightedJetIntegrand i f g) originComplement :=
  ((continuousOn_slowWeight.pow _).mul (continuousOn_scaledJetInner continuousOn_lengthScale hf hg i)).div (continuousOn_lengthScale.pow 2)
    fun z _ => pow_ne_zero _ (lengthScale_pos z).ne'

theorem integrable_weightedNormIntegrand_natCast [Fact ScaledDerivBoundedCalculus] (i : ℕ) {f : ℂ → W} (hf : IsRapidlyDecaying f) : Integrable (weightedNormIntegrand (i : ℝ) i f) :=
  ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-2 - i) f (hf _) |>.2.2.2.2 i i (by linarith)

theorem integrable_weightedJetIntegrand [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (i : ℕ) {f g : ℂ → W} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) :
    Integrable (weightedJetIntegrand i f g) :=
  integrable_of_continuousOn_of_abs_le (continuousOn_weightedJetIntegrand (hf 0).contDiffOn (hg 0).contDiffOn i) (((integrable_weightedNormIntegrand_natCast i hf).add (integrable_weightedNormIntegrand_natCast i hg)).const_mul (2 ^ i))
    fun z _ => abs_weightedJetIntegrand_le i f g z

end WeightedJetInnerProduct
end MonopoleEquations
