import Mathlib
import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped ENNReal
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedPreimageCount

variable {A : ℕ → Set RealFourSpace} {σ : ℕ → ℝ}

def signedIndicator (A : ℕ → Set RealFourSpace) (σ : ℕ → ℝ) (n : ℕ) (y : RealFourSpace) : ℝ := σ n * (A n).indicator (fun _ => (1 : ℝ)) y

def signedCount (A : ℕ → Set RealFourSpace) (σ : ℕ → ℝ) (y : RealFourSpace) : ℝ := ∑' n, signedIndicator A σ n y

theorem measurable_signedIndicator (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) : Measurable (signedIndicator A σ n) :=
  measurable_const.mul (measurable_const.indicator (hA n))

theorem enorm_signedIndicator (hσ : ∀ n, σ n = 1 ∨ σ n = -1) (n : ℕ) (y : RealFourSpace) :
    ‖signedIndicator A σ n y‖ₑ = (A n).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  unfold signedIndicator
  by_cases hy : y ∈ A n
  · rcases hσ n with h | h <;> simp [hy, h]
  · simp [hy]

theorem lintegral_enorm_signedIndicator (hA : ∀ n, MeasurableSet (A n)) (hσ : ∀ n, σ n = 1 ∨ σ n = -1) (n : ℕ) :
    ∫⁻ y, ‖signedIndicator A σ n y‖ₑ = volume (A n) := by
  simp_rw [enorm_signedIndicator hσ]
  rw [lintegral_indicator_const (hA n)]
  simp

theorem ae_eventually_not_mem_of_tsum_volume_ne_top (hs : ∑' n, volume (A n) ≠ ∞) : ∀ᵐ y, ∃ M, ∀ n, M ≤ n → y ∉ A n := by
  filter_upwards [ae_eventually_notMem hs] with y hy
  exact eventually_atTop.1 hy

theorem hasSum_signedIndicator_of_eventually_not_mem {y : RealFourSpace} {M : ℕ} (h : ∀ n, M ≤ n → y ∉ A n) :
    HasSum (fun n => signedIndicator A σ n y) (∑ n ∈ Finset.range M, signedIndicator A σ n y) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  simp [signedIndicator, h n hn]

theorem exists_signedIndicator_eq_intCast (hσ : ∀ n, σ n = 1 ∨ σ n = -1) (n : ℕ) (y : RealFourSpace) : ∃ k : ℤ, signedIndicator A σ n y = k := by
  classical
  refine ⟨if y ∈ A n then (if σ n = 1 then 1 else -1) else 0, ?_⟩
  by_cases hy : y ∈ A n
  · rcases hσ n with h | h <;> simp [signedIndicator, hy, h]
  · simp [signedIndicator, hy]

theorem ae_exists_signedCount_eq_intCast (hσ : ∀ n, σ n = 1 ∨ σ n = -1) (hs : ∑' n, volume (A n) ≠ ∞) :
    ∀ᵐ y, ∃ k : ℤ, signedCount A σ y = k := by
  filter_upwards [ae_eventually_not_mem_of_tsum_volume_ne_top hs] with y ⟨M, hM⟩
  choose k hk using exists_signedIndicator_eq_intCast (A := A) hσ
  refine ⟨∑ n ∈ Finset.range M, k n y, ?_⟩
  rw [signedCount, (hasSum_signedIndicator_of_eventually_not_mem hM).tsum_eq]
  push_cast
  exact Finset.sum_congr rfl fun n _ => hk n y

theorem integrable_signedCount (hA : ∀ n, MeasurableSet (A n)) (hσ : ∀ n, σ n = 1 ∨ σ n = -1)
    (hs : ∑' n, volume (A n) ≠ ∞) : Integrable (signedCount A σ) := by
  have hae : ∀ᵐ y, HasSum (fun n => signedIndicator A σ n y) (signedCount A σ y) := by
    filter_upwards [ae_eventually_not_mem_of_tsum_volume_ne_top hs] with y ⟨M, hM⟩
    have := hasSum_signedIndicator_of_eventually_not_mem (σ := σ) hM
    rwa [signedCount, this.tsum_eq]
  have hmeas : AEStronglyMeasurable (signedCount A σ) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun M y => ∑ n ∈ Finset.range M, signedIndicator A σ n y) (fun M => ?_) ?_
    · exact (Finset.measurable_sum _ (fun n _ => measurable_signedIndicator hA n)).aestronglyMeasurable
    · filter_upwards [hae] with y hy
      exact hy.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc ∫⁻ y, ‖signedCount A σ y‖ₑ ≤ ∫⁻ y, ∑' n, ‖signedIndicator A σ n y‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_eventually_not_mem_of_tsum_volume_ne_top hs] with y ⟨M, hM⟩
        rw [signedCount, (hasSum_signedIndicator_of_eventually_not_mem hM).tsum_eq]
        exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
    _ = ∑' n, ∫⁻ y, ‖signedIndicator A σ n y‖ₑ := lintegral_tsum (fun n => (measurable_signedIndicator hA n).enorm.aemeasurable)
    _ = ∑' n, volume (A n) := by simp_rw [lintegral_enorm_signedIndicator hA hσ]
    _ < ∞ := lt_top_iff_ne_top.2 hs

theorem integral_mul_signedCount_eq_tsum (hA : ∀ n, MeasurableSet (A n)) (hσ : ∀ n, σ n = 1 ∨ σ n = -1)
    (hs : ∑' n, volume (A n) ≠ ∞) (φ : RealFourSpace → ℝ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ y, |φ y| ≤ C) : ∫ y, φ y * signedCount A σ y = ∑' n, ∫ y, φ y * signedIndicator A σ n y := by
  simp_rw [signedCount, ← tsum_mul_left]
  apply integral_tsum
  · intro n
    exact (hφ.measurable.mul (measurable_signedIndicator hA n)).aestronglyMeasurable
  · have hb : ∀ n, ∫⁻ y, ‖φ y * signedIndicator A σ n y‖ₑ ≤ ENNReal.ofReal C * volume (A n) := by
      intro n
      rw [← lintegral_enorm_signedIndicator hA hσ n, ← lintegral_const_mul _ (measurable_signedIndicator hA n).enorm]
      refine lintegral_mono fun y => ?_
      rw [enorm_mul]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hC y)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs

end SignedPreimageCount
end MonopoleEquations
