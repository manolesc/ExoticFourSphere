import MonopoleEquations.WeightedAnalysis.JetNormsAndWeightSublevels
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierConvolutionEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatPointwiseJetBound
open scoped Topology ContDiff
open MeasureTheory Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexPairCoordinates
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_subseq_integral_scaledJetNormSq_sub_lt [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (f : ℕ → ℂ → W) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) originComplement) (k : ℕ)
    (R C : ℝ) (h : ∀ n, ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq (k + 1) (f n) z ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R}, scaledJetNormSq k (f (φ m) - f (φ n)) z < ε := by
  obtain ⟨M1, hM1, hT1⟩ := exists_integralJetNormSq_comp_comparable (V := W) (k + 1) (R + 1)
  obtain ⟨M0, hM0, hT0⟩ := exists_integralJetNormSq_comp_comparable (V := W) k (R + 1)
  have hvol₁ := volume_real_closedBall_pos (r := 1) one_pos
  have hvol₂ := volume_real_closedBall_pos (r := 2) two_pos
  have hb : ∀ n, integralJetNormSq (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} (closedBall 0 2)) (k + 1) (f n ∘ fstComplexProj) ≤
      M1 * (volume.real (closedBall (0 : ℂ) 2) * C) := fun n => by
    refine (hT1 (f n) (hf n) {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} _ (isCompact_slowWeight_le _) (slowWeight_sublevel_mono (by linarith)) (isCompact_closedBall (0 : ℂ) 2)).1.trans ?_
    gcongr
    exact (setIntegral_scaledJetNormSq_mono_set (k + 1) (hf n) (slowWeight_sublevel_mono (by linarith)) (isCompact_slowWeight_le _) (slowWeight_sublevel_subset_puncturedPlane _)).trans (h n)
  obtain ⟨φ, hφ, hc⟩ := (Fact.out : FlatCompactJetEmbedding) W _ _ _ k (fun n => f n ∘ fstComplexProj) _ (compactNesting_complexPairPreimage R)
    (fun n => (contDiffOn_comp_fstComplexProj (hf n)).mono (complexPairPreimage_subset_preimage _)) hb
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hc (ε * volume.real (closedBall (0 : ℂ) 1) / M0) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := (hT0 (f (φ m) - f (φ n)) ((hf _).sub (hf _)) _ _ (isCompact_slowWeight_le R) (slowWeight_sublevel_mono (by linarith))
    (isCompact_closedBall (0 : ℂ) 1)).2
  have h2 : integralJetNormSq (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z ≤ R} (closedBall 0 1)) k ((f (φ m) - f (φ n)) ∘ fstComplexProj) <
      ε * volume.real (closedBall (0 : ℂ) 1) / M0 := hN m hm n hn
  have h3 : volume.real (closedBall (0 : ℂ) 1) * ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R}, scaledJetNormSq k (f (φ m) - f (φ n)) z <
      volume.real (closedBall (0 : ℂ) 1) * ε := by
    calc _ ≤ _ := h1
      _ < M0 * (ε * volume.real (closedBall (0 : ℂ) 1) / M0) := by gcongr
      _ = _ := by field_simp
  exact lt_of_mul_lt_mul_left h3 hvol₁.le

theorem tendsto_integral_scaledJetNormSq_succ_of_sub_lt [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (f : ℕ → ℂ → W) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) originComplement) (k : ℕ)
    (R : ℝ) (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq (k + 1) (f m - f n) z < ε)
    (ht : Tendsto (fun n => ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq k (f n) z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R}, scaledJetNormSq (k + 1) (f n) z) atTop (𝓝 0) := by
  obtain ⟨M1, hM1, hT1⟩ := exists_integralJetNormSq_comp_comparable (V := W) (k + 1) (R + 1)
  obtain ⟨M0, hM0, hT0⟩ := exists_integralJetNormSq_comp_comparable (V := W) k (R + 1)
  have hvol₁ := volume_real_closedBall_pos (r := 1) one_pos
  have hvol₂ := volume_real_closedBall_pos (r := 2) two_pos
  set vol₂ := volume.real (closedBall (0 : ℂ) 2)
  set vol₁ := volume.real (closedBall (0 : ℂ) 1)
  have hyp1 : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, integralJetNormSq (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} (closedBall 0 2))
      (k + 1) ((fun n => f n ∘ fstComplexProj) m - (fun n => f n ∘ fstComplexProj) n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / (M1 * vol₂)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := (hT1 (f m - f n) ((hf _).sub (hf _)) {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} _ (isCompact_slowWeight_le _) (slowWeight_sublevel_mono (by linarith))
      (isCompact_closedBall (0 : ℂ) 2)).1
    have h2 := setIntegral_scaledJetNormSq_mono_set (k + 1) ((hf m).sub (hf n)) (slowWeight_sublevel_mono (show R + 1 / 2 ≤ R + 1 by linarith))
      (isCompact_slowWeight_le _) (slowWeight_sublevel_subset_puncturedPlane _)
    calc integralJetNormSq _ (k + 1) ((f m - f n) ∘ fstComplexProj) ≤ _ := h1
      _ ≤ M1 * (vol₂ * ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq (k + 1) (f m - f n) z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hvol₂.le) hM1.le
      _ < M1 * (vol₂ * (ε / (M1 * vol₂))) := by gcongr; exact hN m hm n hn
      _ = ε := by field_simp
  have hyp2 : Tendsto (fun n => integralJetNormSq (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} (closedBall 0 2)) k
      ((fun n => f n ∘ fstComplexProj) n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ht.const_mul vol₂).const_mul M0) (fun n => integralJetNormSq_nonneg _ _ _) fun n => ?_
    have h1 := (hT0 (f n) (hf n) {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} _ (isCompact_slowWeight_le _) (slowWeight_sublevel_mono (by linarith)) (isCompact_closedBall (0 : ℂ) 2)).1
    have h2 := setIntegral_scaledJetNormSq_mono_set k (hf n) (slowWeight_sublevel_mono (show R + 1 / 2 ≤ R + 1 by linarith)) (isCompact_slowWeight_le _) (slowWeight_sublevel_subset_puncturedPlane _)
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hvol₂.le) hM0.le)
  have hinj := (Fact.out : FlatJetIntegralClosable) W _ _ _ k (fun n => f n ∘ fstComplexProj) (compactNesting_complexPairPreimage R)
    (fun n => (contDiffOn_comp_fstComplexProj (hf n)).mono (complexPairPreimage_subset_preimage _)) hyp1 hyp2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hinj.const_mul M1).div_const vol₁) (fun n => integral_nonneg fun z => scaledJetNormSq_nonneg _ _ _)
    fun n => ?_
  have h1 := (hT1 (f n) (hf n) _ _ (isCompact_slowWeight_le R) (slowWeight_sublevel_mono (by linarith)) (isCompact_closedBall (0 : ℂ) 1)).2
  show _ ≤ M1 * integralJetNormSq _ (k + 1) (f n ∘ fstComplexProj) / vol₁
  rw [le_div_iff₀ hvol₁, mul_comm]
  exact h1

end ComplexPairCoordinates
end MonopoleEquations
