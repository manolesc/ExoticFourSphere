import MonopoleEquations.WeightedAnalysis.ScaledJetIntegralConvergence
open scoped Topology ContDiff
open MeasureTheory Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexPairCoordinates
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_contDiffOn_tendsto_of_uniformly_close_scaledJet [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (f : ℕ → ℂ → W) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) originComplement)
    (h : ∀ (k : ℕ) (R : ℝ), ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ originComplement, slowWeight z ≤ R → scaledJetNormSq k (f m - f n) z < ε) :
    ∃ g, ContDiffOn ℝ ∞ g originComplement ∧ ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k (f n - g) z) atTop (𝓝 0) := by
  have hyp : ∀ K k, IsCompact K → K ⊆ fstComplexProj ⁻¹' originComplement → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ K,
      jetNormSq k ((fun n => f n ∘ fstComplexProj) m - (fun n => f n ∘ fstComplexProj) n) x < ε := by
    intro K k hK hKU ε hε
    have hPK : IsCompact (fstComplexProj '' K) := hK.image fstComplexProj.continuous
    obtain ⟨R0, hR0⟩ := hPK.bddAbove_image (continuousOn_slowWeight.mono (image_subset_iff.2 hKU))
    obtain ⟨c, hc, hc1, hcl⟩ := exists_pos_le_lengthScale_of_slowWeight_le R0
    obtain ⟨M, hM, hcmp⟩ := exists_bound_jetNormSq_comp_scaledJetNormSq (W := W) k hc hc1
    obtain ⟨N, hN⟩ := h k R0 (ε / M) (by positivity)
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have hz : fstComplexProj x ∈ originComplement := hKU hx
    have hr : slowWeight (fstComplexProj x) ≤ R0 := hR0 (mem_image_of_mem _ (mem_image_of_mem _ hx))
    have h1 := (hcmp (f m - f n) ((hf m).sub (hf n)) x hz (hcl _ hz hr).1 (hcl _ hz hr).2).1
    calc jetNormSq k ((f m - f n) ∘ fstComplexProj) x ≤ M * scaledJetNormSq k (f m - f n) (fstComplexProj x) := h1
      _ < M * (ε / M) := by gcongr; exact hN m hm n hn _ hz hr
      _ = ε := by field_simp
  obtain ⟨G, hG, hconv⟩ := (Fact.out : SmoothFunctionsComplete) W (fstComplexProj ⁻¹' originComplement) (fun n => f n ∘ fstComplexProj) isOpen_preimage_puncturedPlane
    (fun n => contDiffOn_comp_fstComplexProj (hf n)) hyp
  have hlim : ∀ x ∈ fstComplexProj ⁻¹' originComplement, Tendsto (fun n => f n (fstComplexProj x)) atTop (𝓝 (G x)) := by
    intro x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hconv {x} 0 isCompact_singleton (singleton_subset_iff.2 hx) (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn x rfl
    rw [jetNormSq_zero] at h1
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  have hGP : ∀ x ∈ fstComplexProj ⁻¹' originComplement, G x = G (fstComplexEmbedding (fstComplexProj x)) := by
    intro x hx
    have hx' : fstComplexEmbedding (fstComplexProj x) ∈ fstComplexProj ⁻¹' originComplement := by show fstComplexProj (fstComplexEmbedding (fstComplexProj x)) ∈ originComplement; rw [fstComplexProj_fstComplexEmbedding]; exact hx
    have h2 := hlim _ hx'
    rw [fstComplexProj_fstComplexEmbedding] at h2
    exact tendsto_nhds_unique (hlim x hx) h2
  have hg : ContDiffOn ℝ ∞ (fun z => G (fstComplexEmbedding z)) originComplement :=
    hG.comp fstComplexEmbedding.contDiff.contDiffOn fun z hz => show fstComplexProj (fstComplexEmbedding z) ∈ originComplement by rw [fstComplexProj_fstComplexEmbedding]; exact hz
  refine ⟨fun z => G (fstComplexEmbedding z), hg, fun k z hz => ?_⟩
  obtain ⟨c, hc, hc1, hcl⟩ := exists_pos_le_lengthScale_of_slowWeight_le (slowWeight z)
  obtain ⟨M, hM, hcmp⟩ := exists_bound_jetNormSq_comp_scaledJetNormSq (W := W) k hc hc1
  have hSz : fstComplexProj (fstComplexEmbedding z) ∈ originComplement := by rw [fstComplexProj_fstComplexEmbedding]; exact hz
  have heq : ∀ n, jetNormSq k ((f n - fun z => G (fstComplexEmbedding z)) ∘ fstComplexProj) (fstComplexEmbedding z) =
      jetNormSq k ((fun n => f n ∘ fstComplexProj) n - G) (fstComplexEmbedding z) := fun n => by
    refine jetNormSq_congr_of_eventuallyEq k ?_
    filter_upwards [isOpen_preimage_puncturedPlane.mem_nhds hSz] with y hy
    simp only [Function.comp, Pi.sub_apply]
    rw [← hGP y hy]
  have hbd : ∀ n, scaledJetNormSq k (f n - fun z => G (fstComplexEmbedding z)) z ≤ M * jetNormSq k ((fun n => f n ∘ fstComplexProj) n - G) (fstComplexEmbedding z) := by
    intro n
    have h1 := (hcmp (f n - fun z => G (fstComplexEmbedding z)) ((hf n).sub hg) (fstComplexEmbedding z) hSz (by rw [fstComplexProj_fstComplexEmbedding]; exact (hcl z hz le_rfl).1)
      (by rw [fstComplexProj_fstComplexEmbedding]; exact (hcl z hz le_rfl).2)).2
    rw [fstComplexProj_fstComplexEmbedding] at h1
    rw [← heq n]
    exact h1
  have ht : Tendsto (fun n => jetNormSq k ((fun n => f n ∘ fstComplexProj) n - G) (fstComplexEmbedding z)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hconv {fstComplexEmbedding z} k isCompact_singleton (singleton_subset_iff.2 hSz) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (jetNormSq_nonneg _ _ _)]
    exact hN n hn _ rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ht.const_mul M)
    (fun n => scaledJetNormSq_nonneg _ _ _) hbd

end ComplexPairCoordinates

open ComplexPairCoordinates in
theorem localCompactEmbeddingAndLimits [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : LocalCompactEmbeddingAndLimits := by
  intro W _ _ _ f hf
  exact ⟨fun k R C h => exists_subseq_integral_scaledJetNormSq_sub_lt f hf k R C h, fun k R hc ht => tendsto_integral_scaledJetNormSq_succ_of_sub_lt f hf k R hc ht, fun h => exists_contDiffOn_tendsto_of_uniformly_close_scaledJet f hf h⟩

instance instFactLocalCompactEmbeddingAndLimits [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] : Fact LocalCompactEmbeddingAndLimits := ⟨localCompactEmbeddingAndLimits⟩

end MonopoleEquations
