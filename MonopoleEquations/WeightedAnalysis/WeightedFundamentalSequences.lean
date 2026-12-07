import MonopoleEquations.WeightedAnalysis.ScaledJetNormInequalities
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedScaleCompleteness
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W}

theorem isRapidlyDecaying_val (v : rapidEquivariantSubmodule σ) : IsRapidlyDecaying v.1 := v.2.1

theorem contDiffOn_val (v : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ v.1 originComplement := (v.2.1 0).contDiffOn

theorem exists_inner_sub_lt_of_isFundamentalSeq {S : Type} [AddCommGroup S] [Module ℝ S] (s : InnerProductScale S) {k : ℕ} {u : ℕ → S}
    (hu : s.IsFundamentalSeq k u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ m ≥ M, ∀ n ≥ M, s.innerForm k (u m - u n) (u m - u n) < δ := by
  obtain ⟨M, hM⟩ := hu (√δ) (Real.sqrt_pos.2 hδ)
  exact ⟨M, fun m hm n hn =>
    (Real.sqrt_lt_sqrt_iff ((s.inner_zero_self_nonneg _).trans (s.inner_zero_le _ _))).1 (hM m hm n hn)⟩

theorem exists_weighted_scaledJetNormSq_le_inner [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ v : rapidEquivariantSubmodule σ, ∀ z ∈ originComplement,
      slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N v.1 z ≤ C * s.innerForm (N + 4) v v := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetPointwiseBound) W N).2 ((N : ℝ) + 4)
  obtain ⟨D, hD0, hD⟩ := hs.exists_inner_self_comparable_weightedNormSq (N + 4)
  refine ⟨max C 0 * D, by positivity, fun v z hz => ?_⟩
  have hint : Integrable (weightedNormIntegrand ((N : ℝ) + 4) (N + 4) v.1) :=
    (((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 _ v.1 (isRapidlyDecaying_val v (-((N : ℝ) + 4) - 2))).2.2.2.2 _ _
      (by linarith)
  have h1 := hC v.1 (contDiffOn_val v) hint z hz
  have hw : 0 ≤ weightedNormSq ((N : ℝ) + 4) (N + 4) v.1 := integral_nonneg fun z => weightedNormIntegrand_nonneg _ _ _ z
  have h2 := (hD v).2
  have e : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
  rw [e] at h2
  calc slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N v.1 z ≤ C * weightedNormSq ((N : ℝ) + 4) (N + 4) v.1 := h1
    _ ≤ max C 0 * weightedNormSq ((N : ℝ) + 4) (N + 4) v.1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
    _ ≤ max C 0 * (D * s.innerForm (N + 4) v v) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = max C 0 * D * s.innerForm (N + 4) v v := by ring

theorem exists_weighted_scaledJetNormSq_sub_lt [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {u : ℕ → rapidEquivariantSubmodule σ} (hu : ∀ k, s.IsFundamentalSeq k u) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ m ≥ M, ∀ n ≥ M, ∀ z ∈ originComplement,
      slowWeight z ^ (2 * ((N : ℝ) + 4)) * scaledJetNormSq N ((u m).1 - (u n).1) z < ε := by
  obtain ⟨C, hC0, hC⟩ := exists_weighted_scaledJetNormSq_le_inner hs N
  obtain ⟨M, hM⟩ := exists_inner_sub_lt_of_isFundamentalSeq s (hu (N + 4)) (δ := ε / (C + 1)) (by positivity)
  refine ⟨M, fun m hm n hn z hz => ?_⟩
  have h1 := hC (u m - u n) z hz
  have h2 := hM m hm n hn
  have h3 : 0 ≤ s.innerForm (N + 4) (u m - u n) (u m - u n) := (s.inner_zero_self_nonneg _).trans (s.inner_zero_le _ _)
  have e : ((u m - u n : rapidEquivariantSubmodule σ) : ℂ → W) = (u m).1 - (u n).1 := rfl
  rw [e] at h1
  have h4 : (C + 1) * s.innerForm (N + 4) (u m - u n) (u m - u n) < (C + 1) * (ε / (C + 1)) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  have h5 : (C + 1) * (ε / (C + 1)) = ε := by field_simp
  nlinarith

end WeightedScaleCompleteness
end MonopoleEquations
