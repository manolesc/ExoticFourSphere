import MonopoleEquations.WeightedAnalysis.WeightedCompletenessLimit
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedScaleCompleteness
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W}

theorem tendsto_levelNorm_sub_of_tendsto_scaledJetNormSq [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {u : ℕ → rapidEquivariantSubmodule σ} (hu : ∀ k, s.IsFundamentalSeq k u) {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement)
    (hlim : ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k ((u n).1 - g) z) atTop (𝓝 0))
    (v : rapidEquivariantSubmodule σ) (hv : v.1 = originComplement.indicator g) (k : ℕ) :
    Tendsto (fun n => s.levelNorm k (u n - v)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hs.exists_inner_self_comparable_weightedNormSq k
  have hint : Integrable (fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.1
  set I := ∫ z, slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => by
    have := (Real.rpow_pos_of_pos (slowWeight_pos z) (-4 : ℝ)).le
    positivity
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)
  have key : ∀ ε > 0, ∃ M, ∀ n ≥ M, s.innerForm k (u n - v) (u n - v) ≤ C * (ε * I) := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_weighted_scaledJetNormSq_sub_limit_le hs hu hg hlim k hε
    refine ⟨M, fun n hn => ?_⟩
    refine (hC (u n - v)).1.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have e1 : ((u n - v : rapidEquivariantSubmodule σ) : ℂ → W) = (u n).1 - v.1 := rfl
    rw [e1, hv, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg _ _ _ z)
      (hint.const_mul ε) ?_
    filter_upwards [hae] with z hz
    have hg' : (u n).1 - originComplement.indicator g =ᶠ[𝓝 z] (u n).1 - g := by
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
      simp [Set.indicator_of_mem hw]
    unfold weightedNormIntegrand
    rw [scaledJetNormSq_congr hg' k]
    have h1 := weighted_scaledJetNormSq_le_rpow_neg_four_mul k ((u n).1 - g) z
    have h2 := hM n hn z hz
    have h3 : slowWeight z ^ (2 * (k : ℝ)) * scaledJetNormSq k ((u n).1 - g) z ≤ ε * slowWeight z ^ (-4 : ℝ) :=
      h1.trans (by
        have := (Real.rpow_pos_of_pos (slowWeight_pos z) (-4 : ℝ)).le
        nlinarith)
    have he : 0 ≤ lengthScale z ^ 2 := sq_nonneg _
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h3 he
  have hip : Tendsto (fun n => s.innerForm k (u n - v) (u n - v)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      lt_of_lt_of_le ha ((s.inner_zero_self_nonneg _).trans (s.inner_zero_le k _)), fun a ha => ?_⟩
    obtain ⟨M, hM⟩ := key (a / (2 * (C * I + 1))) (by positivity)
    refine eventually_atTop.2 ⟨M, fun n hn => (hM n hn).trans_lt ?_⟩
    have h1 : C * (a / (2 * (C * I + 1)) * I) = a * (C * I) / (2 * (C * I + 1)) := by ring
    rw [h1, div_lt_iff₀ (by positivity)]
    have : 0 ≤ C * I := by positivity
    nlinarith
  have := (Real.continuous_sqrt.tendsto 0).comp hip
  simpa [InnerProductScale.levelNorm, Function.comp_def] using this

end WeightedScaleCompleteness

open WeightedScaleCompleteness WeightedPuncturedPlane in
theorem standardScaleComplete [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact LocalCompactEmbeddingAndLimits] : StandardScaleComplete := by
  intro W _ _ _ σ s hs u hu
  have hsm : ∀ n, ContDiffOn ℝ ∞ (u n).1 originComplement := fun n => contDiffOn_val (u n)
  obtain ⟨g, hg, hlim⟩ := ((Fact.out : LocalCompactEmbeddingAndLimits) W (fun n => (u n).1) hsm).2.2 fun k R ε hε => by
    obtain ⟨M, hM⟩ := exists_weighted_scaledJetNormSq_sub_lt hs hu k hε
    exact ⟨M, fun m hm n hn z hz _ => lt_of_le_of_lt (scaledJetNormSq_le_weighted k _ z) (hM m hm n hn z hz)⟩
  exact ⟨⟨originComplement.indicator g, indicator_mem_of_tendsto_scaledJetNormSq hs hu hg hlim⟩, fun k => tendsto_levelNorm_sub_of_tendsto_scaledJetNormSq hs hu hg hlim _ rfl k⟩

instance instFactStandardCompleteness
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact LocalCompactEmbeddingAndLimits] : Fact StandardScaleComplete :=
  ⟨standardScaleComplete⟩
end MonopoleEquations
