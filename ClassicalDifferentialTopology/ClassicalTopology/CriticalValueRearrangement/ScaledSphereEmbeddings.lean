import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SphereLevelSetFlow
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CrossingTimeSmoothness
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LevelSetSubmanifold
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ImmersionOfInjectiveDerivative
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped Manifold Topology ContDiff Bundle EuclideanSpace
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {d : ℕ} (lam k : ℕ)

def stableUnstableIndexEquiv (h : lam + k = d) : Fin lam ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr h)

lemma stableUnstableIndexEquiv_inl (h : lam + k = d) (a : Fin lam) : ((stableUnstableIndexEquiv lam k h (Sum.inl a) : Fin d) : ℕ) = a := by
  simp [stableUnstableIndexEquiv]

lemma stableUnstableIndexEquiv_inr (h : lam + k = d) (j : Fin k) : ((stableUnstableIndexEquiv lam k h (Sum.inr j) : Fin d) : ℕ) = lam + j := by
  simp [stableUnstableIndexEquiv]

lemma stableUnstableIndexEquiv_symm_of_lt (h : lam + k = d) {i : Fin d} (hi : (i : ℕ) < lam) :
    (stableUnstableIndexEquiv lam k h).symm i = Sum.inl ⟨i, hi⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp [stableUnstableIndexEquiv]

lemma stableUnstableIndexEquiv_symm_of_le (h : lam + k = d) {i : Fin d} (hi : lam ≤ (i : ℕ)) :
    (stableUnstableIndexEquiv lam k h).symm i = Sum.inr ⟨i - lam, by omega⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp [stableUnstableIndexEquiv]; omega

def unstableCoordEmbedding (h : lam + k = d) : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i => Sum.elim (fun _ => (0 : ℝ)) (fun j => u j) ((stableUnstableIndexEquiv lam k h).symm i)
      map_add' := fun u v => by
        ext i; cases hs : (stableUnstableIndexEquiv lam k h).symm i <;> simp [hs]
      map_smul' := fun c u => by
        ext i; cases hs : (stableUnstableIndexEquiv lam k h).symm i <;> simp [hs] }

lemma unstableCoordEmbedding_apply_of_lt (h : lam + k = d) (u : EuclideanSpace ℝ (Fin k)) {i : Fin d}
    (hi : (i : ℕ) < lam) : unstableCoordEmbedding lam k h u i = 0 := by
  simp [unstableCoordEmbedding, stableUnstableIndexEquiv_symm_of_lt lam k h hi]

lemma unstableCoordEmbedding_apply_of_le (h : lam + k = d) (u : EuclideanSpace ℝ (Fin k)) {i : Fin d}
    (hi : lam ≤ (i : ℕ)) : unstableCoordEmbedding lam k h u i = u ⟨i - lam, by omega⟩ := by
  simp [unstableCoordEmbedding, stableUnstableIndexEquiv_symm_of_le lam k h hi]

lemma memUnstableSubspace_unstableCoordEmbedding (h : lam + k = d) (u : EuclideanSpace ℝ (Fin k)) :
    MemUnstableSubspace lam (unstableCoordEmbedding lam k h u) := fun _ hi => unstableCoordEmbedding_apply_of_lt lam k h u hi

lemma sum_sq_unstableCoordEmbedding (h : lam + k = d) (u : EuclideanSpace ℝ (Fin k)) :
    ∑ i, (unstableCoordEmbedding lam k h u i) ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [← Equiv.sum_comp (stableUnstableIndexEquiv lam k h), Fintype.sum_sum_type]
  simp only [unstableCoordEmbedding, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, zero_add, Real.norm_eq_abs, sq_abs]

lemma unstableCoordEmbedding_injective (h : lam + k = d) : Injective (unstableCoordEmbedding lam k h) := by
  intro u v huv
  ext j
  have := congr_fun huv (stableUnstableIndexEquiv lam k h (Sum.inr j))
  simpa [unstableCoordEmbedding] using this

lemma unstableCoordEmbedding_smul_mem_unstableSphere (h : lam + k = d) {ε : ℝ} (hε : 0 ≤ ε) (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    unstableCoordEmbedding lam k h (ε • (u : EuclideanSpace ℝ (Fin k))) ∈ unstableSphere lam ε := by
  refine ⟨memUnstableSubspace_unstableCoordEmbedding lam k h _, ?_⟩
  rw [sum_sq_unstableCoordEmbedding, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  simp [norm_eq_of_mem_sphere u]

lemma exists_eq_unstableCoordEmbedding_smul (h : lam + k = d) {ε : ℝ} (hε : 0 < ε) {y : Fin d → ℝ}
    (hy : y ∈ unstableSphere lam ε) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, unstableCoordEmbedding lam k h (ε • (u : EuclideanSpace ℝ (Fin k))) = y := by
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j => ε⁻¹ * y (stableUnstableIndexEquiv lam k h (Sum.inr j))
  have hv : unstableCoordEmbedding lam k h (ε • v) = y := by
    ext i
    by_cases hi : (i : ℕ) < lam
    · rw [unstableCoordEmbedding_apply_of_lt lam k h _ hi, hy.1 i hi]
    · rw [unstableCoordEmbedding_apply_of_le lam k h _ (not_lt.1 hi)]
      have : stableUnstableIndexEquiv lam k h (Sum.inr ⟨i - lam, by omega⟩) = i := by
        ext; rw [stableUnstableIndexEquiv_inr]; dsimp only; omega
      simp [v, this, hε.ne']
  have hnorm : ‖v‖ = 1 := by
    have h1 : ∑ i, (unstableCoordEmbedding lam k h (ε • v) i) ^ 2 = ε ^ 2 := by rw [hv]; exact hy.2
    rw [sum_sq_unstableCoordEmbedding, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow] at h1
    have h2 : ‖v‖ ^ 2 = 1 := by
      have := mul_left_cancel₀ (pow_ne_zero 2 hε.ne') (h1.trans (mul_one _).symm)
      exact this
    nlinarith [norm_nonneg v]
  exact ⟨⟨v, by simp [hnorm]⟩, hv⟩

def stableCoordEmbedding (h : lam + k = d) : EuclideanSpace ℝ (Fin lam) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i => Sum.elim (fun a => u a) (fun _ => (0 : ℝ)) ((stableUnstableIndexEquiv lam k h).symm i)
      map_add' := fun u v => by
        ext i; cases hs : (stableUnstableIndexEquiv lam k h).symm i <;> simp [hs]
      map_smul' := fun c u => by
        ext i; cases hs : (stableUnstableIndexEquiv lam k h).symm i <;> simp [hs] }

lemma stableCoordEmbedding_apply_of_lt (h : lam + k = d) (u : EuclideanSpace ℝ (Fin lam)) {i : Fin d}
    (hi : (i : ℕ) < lam) : stableCoordEmbedding lam k h u i = u ⟨i, hi⟩ := by
  simp [stableCoordEmbedding, stableUnstableIndexEquiv_symm_of_lt lam k h hi]

lemma stableCoordEmbedding_apply_of_le (h : lam + k = d) (u : EuclideanSpace ℝ (Fin lam)) {i : Fin d}
    (hi : lam ≤ (i : ℕ)) : stableCoordEmbedding lam k h u i = 0 := by
  simp [stableCoordEmbedding, stableUnstableIndexEquiv_symm_of_le lam k h hi]

lemma memStableSubspace_stableCoordEmbedding (h : lam + k = d) (u : EuclideanSpace ℝ (Fin lam)) :
    MemStableSubspace lam (stableCoordEmbedding lam k h u) := fun _ hi => stableCoordEmbedding_apply_of_le lam k h u hi

lemma sum_sq_stableCoordEmbedding (h : lam + k = d) (u : EuclideanSpace ℝ (Fin lam)) :
    ∑ i, (stableCoordEmbedding lam k h u i) ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [← Equiv.sum_comp (stableUnstableIndexEquiv lam k h), Fintype.sum_sum_type]
  simp only [stableCoordEmbedding, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero, Real.norm_eq_abs, sq_abs]

lemma stableCoordEmbedding_injective (h : lam + k = d) : Injective (stableCoordEmbedding lam k h) := by
  intro u v huv
  ext a
  have := congr_fun huv (stableUnstableIndexEquiv lam k h (Sum.inl a))
  simpa [stableCoordEmbedding] using this

lemma stableCoordEmbedding_smul_mem_stableSphere (h : lam + k = d) {ε : ℝ} (hε : 0 ≤ ε) (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    stableCoordEmbedding lam k h (ε • (u : EuclideanSpace ℝ (Fin lam))) ∈ stableSphere lam ε := by
  refine ⟨memStableSubspace_stableCoordEmbedding lam k h _, ?_⟩
  rw [sum_sq_stableCoordEmbedding, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  simp [norm_eq_of_mem_sphere u]

lemma exists_eq_stableCoordEmbedding_smul (h : lam + k = d) {ε : ℝ} (hε : 0 < ε) {y : Fin d → ℝ}
    (hy : y ∈ stableSphere lam ε) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1, stableCoordEmbedding lam k h (ε • (u : EuclideanSpace ℝ (Fin lam))) = y := by
  let v : EuclideanSpace ℝ (Fin lam) := WithLp.toLp 2 fun a => ε⁻¹ * y (stableUnstableIndexEquiv lam k h (Sum.inl a))
  have hv : stableCoordEmbedding lam k h (ε • v) = y := by
    ext i
    by_cases hi : (i : ℕ) < lam
    · rw [stableCoordEmbedding_apply_of_lt lam k h _ hi]
      have : stableUnstableIndexEquiv lam k h (Sum.inl ⟨i, hi⟩) = i := by ext; rw [stableUnstableIndexEquiv_inl]
      simp [v, this, hε.ne']
    · rw [stableCoordEmbedding_apply_of_le lam k h _ (not_lt.1 hi), hy.1 i (not_lt.1 hi)]
  have hnorm : ‖v‖ = 1 := by
    have h1 : ∑ i, (stableCoordEmbedding lam k h (ε • v) i) ^ 2 = ε ^ 2 := by rw [hv]; exact hy.2
    rw [sum_sq_stableCoordEmbedding, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow] at h1
    have h2 : ‖v‖ ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hε.ne') (h1.trans (mul_one _).symm)
    nlinarith [norm_nonneg v]
  exact ⟨⟨v, by simp [hnorm]⟩, hv⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData.IsolatedCriticalPair

variable {S : GradientSlabData I M} {b : ℝ} {p q : M} (T : S.IsolatedCriticalPair p q b)
include T

lemma mem_orbitsMeetingLevel_of_lower_lt_of_lt_level {z : M} (h₁ : S.heightFunction p < S.heightFunction z) (h₂ : S.heightFunction z < b) : z ∈ S.orbitsMeetingLevel b := by
  rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) z with hS | hB | hA
  · exact hS
  · exfalso
    have := T.forwardLimit_eq_of_mem_orbitsBelowLevel hB (T.heightFunction_lowerCriticalPoint_mem_Ioo.1.trans h₁)
    have h3 := S.heightFunction_le_forwardLimit z
    rw [this] at h3
    exact absurd h₁ (not_lt.2 h3)
  · exact absurd (lt_heightFunction_of_mem_orbitsAboveLevel hA) (not_lt.2 h₂.le)

lemma mem_orbitsMeetingLevel_of_level_lt_of_lt_upper {z : M} (h₁ : b < S.heightFunction z) (h₂ : S.heightFunction z < S.heightFunction q) : z ∈ S.orbitsMeetingLevel b := by
  rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) z with hS | hB | hA
  · exact hS
  · exact absurd (heightFunction_lt_of_mem_orbitsBelowLevel hB) (not_lt.2 h₁.le)
  · exfalso
    have := T.backwardLimit_eq_of_mem_orbitsAboveLevel hA (h₂.trans T.heightFunction_upperCriticalPoint_mem_Ioo.2)
    have h3 := S.backwardLimit_le_heightFunction z
    rw [this] at h3
    exact absurd h₂ (not_lt.2 h3)

lemma levelProjection_mem_levelSetFlowAbove {b₁ : ℝ} (hb₁ : S.heightFunction p < b₁) (hb₁b : b₁ < b) {z : M} (hz : z ∈ S.levelSetFlowAbove b₁ (S.heightFunction p)) :
    S.levelProjection b z ∈ S.levelSetFlowAbove b (S.heightFunction p) := by
  have hzS : z ∈ S.orbitsMeetingLevel b := T.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (hz.1 ▸ hb₁) (hz.1 ▸ hb₁b)
  refine ⟨heightFunction_levelProjection hzS, fun t => ?_⟩
  rw [GradientSlabData.levelProjection, ← S.cutoffFlow_add]; exact hz.2 _

lemma levelProjection_injOn_lowerLevel {b₁ : ℝ} (hb₁ : S.heightFunction p < b₁) (hb₁q : b₁ < S.heightFunction q) :
    InjOn (S.levelProjection b) (S.heightFunction ⁻¹' {b₁} ∩ S.orbitsMeetingLevel b) := by
  have hreg₁ : S.RegularInteriorLevel b₁ := (T.of_level hb₁ hb₁q).regularInteriorLevel_level
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 : z₁ = S.cutoffFlow (-S.crossingTime b z₁) (S.levelProjection b z₁) := (S.flow_neg_crossingTime_levelProjection z₁).symm
  have h2 : z₂ = S.cutoffFlow (-S.crossingTime b z₂) (S.levelProjection b z₁) := by rw [heq]; exact (S.flow_neg_crossingTime_levelProjection z₂).symm
  have hF1 : S.heightFunction (S.cutoffFlow (-S.crossingTime b z₁) (S.levelProjection b z₁)) = b₁ := by rw [← h1]; exact hz₁.1
  have hF2 : S.heightFunction (S.cutoffFlow (-S.crossingTime b z₂) (S.levelProjection b z₁)) = b₁ := by rw [← h2]; exact hz₂.1
  have := hreg₁.time_eq_of_heightFunction_flow_eq hF1 hF2
  rw [h1, h2, this]

lemma levelSetFlowAbove_subset_image_levelProjection {b₁ : ℝ} (hb₁ : S.heightFunction p < b₁) (hb₁b : b₁ < b) (hb₁q : b₁ < S.heightFunction q) :
    S.levelSetFlowAbove b (S.heightFunction p) ⊆ S.levelProjection b '' S.levelSetFlowAbove b₁ (S.heightFunction p) := by
  intro w hw
  have T₁ : S.IsolatedCriticalPair p q b₁ := T.of_level hb₁ hb₁q
  have hwS : w ∈ S.orbitsMeetingLevel b₁ := T₁.mem_orbitsMeetingLevel_of_level_lt_of_lt_upper (hw.1 ▸ hb₁b) (hw.1 ▸ T.level_lt_upper)
  refine ⟨S.levelProjection b₁ w, ⟨heightFunction_levelProjection hwS, fun t => ?_⟩, ?_⟩
  · rw [GradientSlabData.levelProjection, ← S.cutoffFlow_add]; exact hw.2 _
  · have hwb : w ∈ S.orbitsMeetingLevel b := ⟨0, by rw [S.cutoffFlow_zero]; exact hw.1⟩
    show S.levelProjection b (S.cutoffFlow (S.crossingTime b₁ w) w) = w
    rw [T.regularInteriorLevel_level.levelProjection_flow hwb, T.regularInteriorLevel_level.levelProjection_eq_self hw.1]

theorem levelSetFlowAbove_eq_image_levelProjection {b₁ : ℝ} (hb₁ : S.heightFunction p < b₁) (hb₁b : b₁ < b) (hb₁q : b₁ < S.heightFunction q) :
    S.levelSetFlowAbove b (S.heightFunction p) = S.levelProjection b '' S.levelSetFlowAbove b₁ (S.heightFunction p) :=
  Subset.antisymm (T.levelSetFlowAbove_subset_image_levelProjection hb₁ hb₁b hb₁q)
    (by rintro _ ⟨z, hz, rfl⟩; exact T.levelProjection_mem_levelSetFlowAbove hb₁ hb₁b hz)

lemma levelProjection_mem_levelSetFlowBelow {b₂ : ℝ} (hb₂ : b < b₂) (hb₂q : b₂ < S.heightFunction q) {z : M} (hz : z ∈ S.levelSetFlowBelow b₂ (S.heightFunction q)) :
    S.levelProjection b z ∈ S.levelSetFlowBelow b (S.heightFunction q) := by
  have hzS : z ∈ S.orbitsMeetingLevel b := T.mem_orbitsMeetingLevel_of_level_lt_of_lt_upper (hz.1 ▸ hb₂) (hz.1 ▸ hb₂q)
  refine ⟨heightFunction_levelProjection hzS, fun t => ?_⟩
  rw [GradientSlabData.levelProjection, ← S.cutoffFlow_add]; exact hz.2 _

lemma levelProjection_injOn_upperLevel {b₂ : ℝ} (hb₂p : S.heightFunction p < b₂) (hb₂q : b₂ < S.heightFunction q) :
    InjOn (S.levelProjection b) (S.heightFunction ⁻¹' {b₂} ∩ S.orbitsMeetingLevel b) :=
  T.levelProjection_injOn_lowerLevel hb₂p hb₂q

lemma levelSetFlowBelow_subset_image_levelProjection {b₂ : ℝ} (hb₂ : b < b₂) (hb₂q : b₂ < S.heightFunction q) :
    S.levelSetFlowBelow b (S.heightFunction q) ⊆ S.levelProjection b '' S.levelSetFlowBelow b₂ (S.heightFunction q) := by
  intro w hw
  have hb₂p : S.heightFunction p < b₂ := T.lower_lt_level.trans hb₂
  have T₂ : S.IsolatedCriticalPair p q b₂ := T.of_level hb₂p hb₂q
  have hwS : w ∈ S.orbitsMeetingLevel b₂ := T₂.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (hw.1 ▸ T.lower_lt_level) (hw.1 ▸ hb₂)
  refine ⟨S.levelProjection b₂ w, ⟨heightFunction_levelProjection hwS, fun t => ?_⟩, ?_⟩
  · rw [GradientSlabData.levelProjection, ← S.cutoffFlow_add]; exact hw.2 _
  · have hwb : w ∈ S.orbitsMeetingLevel b := ⟨0, by rw [S.cutoffFlow_zero]; exact hw.1⟩
    show S.levelProjection b (S.cutoffFlow (S.crossingTime b₂ w) w) = w
    rw [T.regularInteriorLevel_level.levelProjection_flow hwb, T.regularInteriorLevel_level.levelProjection_eq_self hw.1]

theorem levelSetFlowBelow_eq_image_levelProjection {b₂ : ℝ} (hb₂ : b < b₂) (hb₂q : b₂ < S.heightFunction q) :
    S.levelSetFlowBelow b (S.heightFunction q) = S.levelProjection b '' S.levelSetFlowBelow b₂ (S.heightFunction q) :=
  Subset.antisymm (T.levelSetFlowBelow_subset_image_levelProjection hb₂ hb₂q)
    (by rintro _ ⟨z, hz, rfl⟩; exact T.levelProjection_mem_levelSetFlowBelow hb₂ hb₂q hz)

end GradientSlabData.IsolatedCriticalPair

namespace GradientSlabData.AdaptedChart

variable {S : GradientSlabData I M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) {k : ℕ}

def scaledUnstableEmbedding (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  ε • unstableCoordEmbedding lam k hk

omit [FiniteDimensional ℝ E] in
lemma scaledUnstableEmbedding_apply (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    scaledUnstableEmbedding (E := E) hk ε u = unstableCoordEmbedding lam k hk (ε • u) := by
  simp [scaledUnstableEmbedding, map_smul]

omit [FiniteDimensional ℝ E] in
lemma scaledUnstableEmbedding_injective (hk : lam + k = Module.finrank ℝ E) {ε : ℝ} (hε : ε ≠ 0) :
    Injective (scaledUnstableEmbedding (E := E) hk ε) := by
  intro u v h
  rw [scaledUnstableEmbedding_apply, scaledUnstableEmbedding_apply] at h
  exact smul_right_injective _ hε (unstableCoordEmbedding_injective lam k hk h)

def unstableChartMap (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : EuclideanSpace ℝ (Fin k)) : M :=
  Ψ.chart.symm (scaledUnstableEmbedding (E := E) hk ε u)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma scaledUnstableEmbedding_mem_chart_target (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    scaledUnstableEmbedding (E := E) hk ε u ∈ Ψ.chart.target := by
  rw [scaledUnstableEmbedding_apply]
  exact hball (mem_closedBall_zero_iff.2 ((norm_le_of_mem_unstableSphere lam hε.le
    (unstableCoordEmbedding_smul_mem_unstableSphere lam k hk hε.le u)).trans hεR))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma contMDiffAt_unstableChartMap (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I ∞ (Ψ.unstableChartMap hk ε) u := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (scaledUnstableEmbedding (E := E) hk ε) u :=
    (scaledUnstableEmbedding (E := E) hk ε).contMDiff u
  exact ((Ψ.contMDiffOn_symm _ (Ψ.scaledUnstableEmbedding_mem_chart_target hk hε hεR hball u)).contMDiffAt
    (Ψ.chart.open_target.mem_nhds (Ψ.scaledUnstableEmbedding_mem_chart_target hk hε hεR hball u))).comp
    (u : EuclideanSpace ℝ (Fin k)) h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma mfderiv_unstableChartMap_injective (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (Ψ.unstableChartMap hk ε) u) := by
  have hy := Ψ.scaledUnstableEmbedding_mem_chart_target hk hε hεR hball u
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
      (scaledUnstableEmbedding (E := E) hk ε) u
      (scaledUnstableEmbedding (E := E) hk ε) := (scaledUnstableEmbedding (E := E) hk ε).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I Ψ.chart.symm (scaledUnstableEmbedding (E := E) hk ε u)
      (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I Ψ.chart.symm (scaledUnstableEmbedding (E := E) hk ε u)) :=
    (Ψ.mdifferentiable.symm.mdifferentiableAt hy).hasMFDerivAt
  change Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (Ψ.chart.symm ∘ scaledUnstableEmbedding (E := E) hk ε) u)
  rw [(h2.comp (u : EuclideanSpace ℝ (Fin k)) h1).mfderiv]
  exact (Ψ.mdifferentiable.symm.mfderiv_injective hy).comp (scaledUnstableEmbedding_injective hk hε.ne')

def unstableSphereToLevel (b : ℝ) (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : M :=
  S.levelProjection b (Ψ.unstableChartMap hk ε u)

def scaledStableEmbedding (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) :
    EuclideanSpace ℝ (Fin lam) →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  ε • stableCoordEmbedding lam k hk

omit [FiniteDimensional ℝ E] in
lemma scaledStableEmbedding_apply (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : EuclideanSpace ℝ (Fin lam)) :
    scaledStableEmbedding (E := E) hk ε u = stableCoordEmbedding lam k hk (ε • u) := by
  simp [scaledStableEmbedding, map_smul]

omit [FiniteDimensional ℝ E] in
lemma scaledStableEmbedding_injective (hk : lam + k = Module.finrank ℝ E) {ε : ℝ} (hε : ε ≠ 0) :
    Injective (scaledStableEmbedding (E := E) hk ε) := by
  intro u v h
  rw [scaledStableEmbedding_apply, scaledStableEmbedding_apply] at h
  exact smul_right_injective _ hε (stableCoordEmbedding_injective lam k hk h)

def stableChartMap (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : EuclideanSpace ℝ (Fin lam)) : M :=
  Ψ.chart.symm (scaledStableEmbedding (E := E) hk ε u)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma scaledStableEmbedding_mem_chart_target (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    scaledStableEmbedding (E := E) hk ε u ∈ Ψ.chart.target := by
  rw [scaledStableEmbedding_apply]
  exact hball (mem_closedBall_zero_iff.2 ((norm_le_of_mem_stableSphere lam hε.le
    (stableCoordEmbedding_smul_mem_stableSphere lam k hk hε.le u)).trans hεR))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma contMDiffAt_stableChartMap (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam)) I ∞ (Ψ.stableChartMap hk ε) u := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam)) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (scaledStableEmbedding (E := E) hk ε) u :=
    (scaledStableEmbedding (E := E) hk ε).contMDiff u
  exact ((Ψ.contMDiffOn_symm _ (Ψ.scaledStableEmbedding_mem_chart_target hk hε hεR hball u)).contMDiffAt
    (Ψ.chart.open_target.mem_nhds (Ψ.scaledStableEmbedding_mem_chart_target hk hε hεR hball u))).comp
    (u : EuclideanSpace ℝ (Fin lam)) h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma mfderiv_stableChartMap_injective (hk : lam + k = Module.finrank ℝ E) {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin lam)) I (Ψ.stableChartMap hk ε) u) := by
  have hy := Ψ.scaledStableEmbedding_mem_chart_target hk hε hεR hball u
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam)) 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)
      (scaledStableEmbedding (E := E) hk ε) u
      (scaledStableEmbedding (E := E) hk ε) := (scaledStableEmbedding (E := E) hk ε).hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I Ψ.chart.symm (scaledStableEmbedding (E := E) hk ε u)
      (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I Ψ.chart.symm (scaledStableEmbedding (E := E) hk ε u)) :=
    (Ψ.mdifferentiable.symm.mdifferentiableAt hy).hasMFDerivAt
  change Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin lam)) I (Ψ.chart.symm ∘ scaledStableEmbedding (E := E) hk ε) u)
  rw [(h2.comp (u : EuclideanSpace ℝ (Fin lam)) h1).mfderiv]
  exact (Ψ.mdifferentiable.symm.mfderiv_injective hy).comp (scaledStableEmbedding_injective hk hε.ne')

def stableSphereToLevel (b : ℝ) (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : M :=
  S.levelProjection b (Ψ.stableChartMap hk ε u)

end GradientSlabData.AdaptedChart

namespace GradientSlabData.IsolatedCriticalPair

variable {S : GradientSlabData I M} {b : ℝ} {p q : M} (T : S.IsolatedCriticalPair p q b) {lam k : ℕ} (Ψ : S.AdaptedChart p lam)
include T

omit T in
structure IsAdmissibleRadiusBelow (T : S.IsolatedCriticalPair p q b) (Ψ : S.AdaptedChart p lam) (R ε : ℝ) : Prop where
  radius_pos : 0 < ε
  radius_lt : ε < R
  closedBall_subset_target : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target
  value_add_sq_lt_level : S.heightFunction p + ε ^ 2 < b

variable {Ψ} {R ε : ℝ}

lemma unstableChartMap_mem_levelSetFlowAbove (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    Ψ.unstableChartMap hk ε u ∈ S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p) :=
  Ψ.image_unstableSphere_subset_levelSetFlowAbove h.radius_pos h.radius_lt.le h.closedBall_subset_target
    ⟨_, by rw [GradientSlabData.AdaptedChart.scaledUnstableEmbedding_apply]; exact unstableCoordEmbedding_smul_mem_unstableSphere lam k hk h.radius_pos.le u, rfl⟩

lemma unstableChartMap_mem_orbitsMeetingLevel (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : Ψ.unstableChartMap hk ε u ∈ S.orbitsMeetingLevel b := by
  have h1 := (T.unstableChartMap_mem_levelSetFlowAbove hk h u).1
  exact T.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (by rw [h1]; nlinarith [h.radius_pos]) (by rw [h1]; exact h.value_add_sq_lt_level)

lemma unstableSphereToLevel_mem_levelSetFlowAbove (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : Ψ.unstableSphereToLevel b hk ε u ∈ S.levelSetFlowAbove b (S.heightFunction p) :=
  T.levelProjection_mem_levelSetFlowAbove (by nlinarith [h.radius_pos]) h.value_add_sq_lt_level (T.unstableChartMap_mem_levelSetFlowAbove hk h u)

lemma heightFunction_unstableSphereToLevel (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) : S.heightFunction (Ψ.unstableSphereToLevel b hk ε u) = b :=
  (T.unstableSphereToLevel_mem_levelSetFlowAbove hk h u).1

theorem range_unstableSphereToLevel [SigmaCompactSpace M] (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε) :
    range (Ψ.unstableSphereToLevel b hk ε) = S.levelSetFlowAbove b (S.heightFunction p) := by
  refine Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact T.unstableSphereToLevel_mem_levelSetFlowAbove hk h u) fun w hw => ?_
  have hb₁q : S.heightFunction p + ε ^ 2 < S.heightFunction q := h.value_add_sq_lt_level.trans T.level_lt_upper
  rw [T.levelSetFlowAbove_eq_image_levelProjection (by nlinarith [h.radius_pos]) h.value_add_sq_lt_level hb₁q,
    T.levelSetFlowAbove_eq_image_unstableSphere Ψ h.radius_pos h.radius_lt h.closedBall_subset_target hb₁q] at hw
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
  obtain ⟨u, hu⟩ := exists_eq_unstableCoordEmbedding_smul lam k hk h.radius_pos hy
  exact ⟨u, by rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, GradientSlabData.AdaptedChart.unstableChartMap, GradientSlabData.AdaptedChart.scaledUnstableEmbedding_apply, hu]⟩

theorem unstableSphereToLevel_injective (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε) :
    Injective (Ψ.unstableSphereToLevel b hk ε) := by
  intro u v huv
  have hb₁q : S.heightFunction p + ε ^ 2 < S.heightFunction q := h.value_add_sq_lt_level.trans T.level_lt_upper
  have h1 := T.levelProjection_injOn_lowerLevel (by nlinarith [h.radius_pos]) hb₁q
    ⟨(T.unstableChartMap_mem_levelSetFlowAbove hk h u).1, T.unstableChartMap_mem_orbitsMeetingLevel hk h u⟩
    ⟨(T.unstableChartMap_mem_levelSetFlowAbove hk h v).1, T.unstableChartMap_mem_orbitsMeetingLevel hk h v⟩ huv
  have h2 := Ψ.chart.symm.injOn (Ψ.scaledUnstableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt.le h.closedBall_subset_target u)
    (Ψ.scaledUnstableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt.le h.closedBall_subset_target v) h1
  exact Subtype.ext (GradientSlabData.AdaptedChart.scaledUnstableEmbedding_injective hk h.radius_pos.ne' h2)

variable {m : ℕ}

theorem contMDiff_unstableSphereToLevel (hk : lam + (m + 1) = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε) :
    ContMDiff (𝓡 m) I ∞ (Ψ.unstableSphereToLevel b hk ε) := fun u =>
  ((T.regularInteriorLevel_level.contMDiffAt_levelProjection (T.unstableChartMap_mem_orbitsMeetingLevel hk h u)).comp (u : EuclideanSpace ℝ (Fin (m + 1)))
    (Ψ.contMDiffAt_unstableChartMap hk h.radius_pos h.radius_lt.le h.closedBall_subset_target u)).comp u (contMDiff_coe_sphere u)

theorem mfderiv_unstableSphereToLevel_injective (hk : lam + (m + 1) = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusBelow Ψ R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Injective (mfderiv (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u) := by
  set b₁ := S.heightFunction p + ε ^ 2 with hb₁
  have hb₁q : b₁ < S.heightFunction q := h.value_add_sq_lt_level.trans T.level_lt_upper
  have hreg₁ : S.RegularInteriorLevel b₁ := (T.of_level (by rw [hb₁]; nlinarith [h.radius_pos]) hb₁q).regularInteriorLevel_level
  set ψ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → M := fun u => Ψ.unstableChartMap hk ε u with hψ
  have hψd : ∀ v, Injective (mfderiv (𝓡 m) I ψ v) := by
    intro v
    have hc := contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (m := ∞) v
    have h1 := (Ψ.contMDiffAt_unstableChartMap hk h.radius_pos h.radius_lt.le h.closedBall_subset_target v).mdifferentiableAt (by simp)
    have h2 := hc.mdifferentiableAt (by simp)
    rw [hψ, show (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => Ψ.unstableChartMap hk ε u) =
      Ψ.unstableChartMap hk ε ∘ Subtype.val from rfl, mfderiv_comp v h1 h2]
    exact (Ψ.mfderiv_unstableChartMap_injective hk h.radius_pos h.radius_lt.le h.closedBall_subset_target v).comp (mfderiv_coe_sphere_injective v)
  have hleft : S.levelProjection b₁ ∘ Ψ.unstableSphereToLevel b hk ε = ψ := by
    ext v
    have hvS₁ : Ψ.unstableChartMap hk ε v ∈ S.orbitsMeetingLevel b₁ := ⟨0, by rw [S.cutoffFlow_zero]; exact (T.unstableChartMap_mem_levelSetFlowAbove hk h v).1⟩
    show S.levelProjection b₁ (S.cutoffFlow (S.crossingTime b (Ψ.unstableChartMap hk ε v)) (Ψ.unstableChartMap hk ε v)) = Ψ.unstableChartMap hk ε v
    rw [hreg₁.levelProjection_flow hvS₁, hreg₁.levelProjection_eq_self (T.unstableChartMap_mem_levelSetFlowAbove hk h v).1]
  have hf : MDifferentiableAt (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u :=
    (T.contMDiff_unstableSphereToLevel hk h u).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I (S.levelProjection b₁) (Ψ.unstableSphereToLevel b hk ε u) := by
    refine (hreg₁.contMDiffAt_levelProjection ?_).mdifferentiableAt (by simp)
    rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, GradientSlabData.levelProjection, flow_mem_orbitsMeetingLevel_iff]
    exact ⟨0, by rw [S.cutoffFlow_zero]; exact (T.unstableChartMap_mem_levelSetFlowAbove hk h u).1⟩
  have key := mfderiv_comp u hg hf
  rw [hleft] at key
  have hinj := hψd u
  rw [key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv I I (S.levelProjection b₁) (Ψ.unstableSphereToLevel b hk ε u)) ((mfderiv (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u) v₁) =
    (mfderiv I I (S.levelProjection b₁) (Ψ.unstableSphereToLevel b hk ε u)) ((mfderiv (𝓡 m) I (Ψ.unstableSphereToLevel b hk ε) u) v₂)
  rw [hv]

omit T in
structure IsAdmissibleRadiusAbove (T : S.IsolatedCriticalPair p q b) (Ψ : S.AdaptedChart q lam) (R ε : ℝ) : Prop where
  radius_pos : 0 < ε
  radius_lt : ε < R
  closedBall_subset_target : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target
  level_lt_value_sub_sq : b < S.heightFunction q - ε ^ 2

variable {Ψ' : S.AdaptedChart q lam}

lemma stableChartMap_mem_levelSetFlowBelow (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusAbove Ψ' R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    Ψ'.stableChartMap hk ε u ∈ S.levelSetFlowBelow (S.heightFunction q - ε ^ 2) (S.heightFunction q) :=
  Ψ'.image_stableSphere_subset_levelSetFlowBelow h.radius_pos h.radius_lt.le h.closedBall_subset_target
    ⟨_, by rw [GradientSlabData.AdaptedChart.scaledStableEmbedding_apply]; exact stableCoordEmbedding_smul_mem_stableSphere lam k hk h.radius_pos.le u, rfl⟩

lemma stableChartMap_mem_orbitsMeetingLevel (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusAbove Ψ' R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : Ψ'.stableChartMap hk ε u ∈ S.orbitsMeetingLevel b := by
  have h1 := (T.stableChartMap_mem_levelSetFlowBelow hk h u).1
  exact T.mem_orbitsMeetingLevel_of_level_lt_of_lt_upper (by rw [h1]; exact h.level_lt_value_sub_sq) (by rw [h1]; nlinarith [h.radius_pos])

lemma stableSphereToLevel_mem_levelSetFlowBelow (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusAbove Ψ' R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : Ψ'.stableSphereToLevel b hk ε u ∈ S.levelSetFlowBelow b (S.heightFunction q) :=
  T.levelProjection_mem_levelSetFlowBelow h.level_lt_value_sub_sq (by nlinarith [h.radius_pos]) (T.stableChartMap_mem_levelSetFlowBelow hk h u)

lemma heightFunction_stableSphereToLevel (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusAbove Ψ' R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) : S.heightFunction (Ψ'.stableSphereToLevel b hk ε u) = b :=
  (T.stableSphereToLevel_mem_levelSetFlowBelow hk h u).1

theorem range_stableSphereToLevel [SigmaCompactSpace M] (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusAbove Ψ' R ε) :
    range (Ψ'.stableSphereToLevel b hk ε) = S.levelSetFlowBelow b (S.heightFunction q) := by
  refine Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact T.stableSphereToLevel_mem_levelSetFlowBelow hk h u) fun w hw => ?_
  have hb₂p : S.heightFunction p < S.heightFunction q - ε ^ 2 := T.lower_lt_level.trans h.level_lt_value_sub_sq
  rw [T.levelSetFlowBelow_eq_image_levelProjection h.level_lt_value_sub_sq (by nlinarith [h.radius_pos]),
    T.levelSetFlowBelow_eq_image_stableSphere Ψ' h.radius_pos h.radius_lt h.closedBall_subset_target hb₂p] at hw
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
  obtain ⟨u, hu⟩ := exists_eq_stableCoordEmbedding_smul lam k hk h.radius_pos hy
  exact ⟨u, by rw [GradientSlabData.AdaptedChart.stableSphereToLevel, GradientSlabData.AdaptedChart.stableChartMap, GradientSlabData.AdaptedChart.scaledStableEmbedding_apply, hu]⟩

theorem stableSphereToLevel_injective (hk : lam + k = Module.finrank ℝ E) (h : T.IsAdmissibleRadiusAbove Ψ' R ε) :
    Injective (Ψ'.stableSphereToLevel b hk ε) := by
  intro u v huv
  have hb₂p : S.heightFunction p < S.heightFunction q - ε ^ 2 := T.lower_lt_level.trans h.level_lt_value_sub_sq
  have h1 := T.levelProjection_injOn_upperLevel hb₂p (by nlinarith [h.radius_pos])
    ⟨(T.stableChartMap_mem_levelSetFlowBelow hk h u).1, T.stableChartMap_mem_orbitsMeetingLevel hk h u⟩
    ⟨(T.stableChartMap_mem_levelSetFlowBelow hk h v).1, T.stableChartMap_mem_orbitsMeetingLevel hk h v⟩ huv
  have h2 := Ψ'.chart.symm.injOn (Ψ'.scaledStableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt.le h.closedBall_subset_target u)
    (Ψ'.scaledStableEmbedding_mem_chart_target hk h.radius_pos h.radius_lt.le h.closedBall_subset_target v) h1
  exact Subtype.ext (GradientSlabData.AdaptedChart.scaledStableEmbedding_injective hk h.radius_pos.ne' h2)

theorem contMDiff_stableSphereToLevel {l : ℕ} {Ψ' : S.AdaptedChart q (l + 1)} (hk : (l + 1) + k = Module.finrank ℝ E)
    (h : T.IsAdmissibleRadiusAbove Ψ' R ε) : ContMDiff (𝓡 l) I ∞ (Ψ'.stableSphereToLevel b hk ε) := fun u =>
  ((T.regularInteriorLevel_level.contMDiffAt_levelProjection (T.stableChartMap_mem_orbitsMeetingLevel hk h u)).comp (u : EuclideanSpace ℝ (Fin (l + 1)))
    (Ψ'.contMDiffAt_stableChartMap hk h.radius_pos h.radius_lt.le h.closedBall_subset_target u)).comp u (contMDiff_coe_sphere u)

theorem mfderiv_stableSphereToLevel_injective {l : ℕ} {Ψ' : S.AdaptedChart q (l + 1)} (hk : (l + 1) + k = Module.finrank ℝ E)
    (h : T.IsAdmissibleRadiusAbove Ψ' R ε) (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :
    Injective (mfderiv (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u) := by
  set b₂ := S.heightFunction q - ε ^ 2 with hb₂
  have hb₂p : S.heightFunction p < b₂ := T.lower_lt_level.trans h.level_lt_value_sub_sq
  have hreg₂ : S.RegularInteriorLevel b₂ := (T.of_level hb₂p (by rw [hb₂]; nlinarith [h.radius_pos])).regularInteriorLevel_level
  set ψ : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 → M := fun u => Ψ'.stableChartMap hk ε u with hψ
  have hψd : ∀ v, Injective (mfderiv (𝓡 l) I ψ v) := by
    intro v
    have hc := contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (l + 1))) (n := l) (m := ∞) v
    have h1 := (Ψ'.contMDiffAt_stableChartMap hk h.radius_pos h.radius_lt.le h.closedBall_subset_target v).mdifferentiableAt (by simp)
    have h2 := hc.mdifferentiableAt (by simp)
    rw [hψ, show (fun u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1 => Ψ'.stableChartMap hk ε u) =
      Ψ'.stableChartMap hk ε ∘ Subtype.val from rfl, mfderiv_comp v h1 h2]
    exact (Ψ'.mfderiv_stableChartMap_injective hk h.radius_pos h.radius_lt.le h.closedBall_subset_target v).comp (mfderiv_coe_sphere_injective v)
  have hleft : S.levelProjection b₂ ∘ Ψ'.stableSphereToLevel b hk ε = ψ := by
    ext v
    have hvS₂ : Ψ'.stableChartMap hk ε v ∈ S.orbitsMeetingLevel b₂ := ⟨0, by rw [S.cutoffFlow_zero]; exact (T.stableChartMap_mem_levelSetFlowBelow hk h v).1⟩
    show S.levelProjection b₂ (S.cutoffFlow (S.crossingTime b (Ψ'.stableChartMap hk ε v)) (Ψ'.stableChartMap hk ε v)) = Ψ'.stableChartMap hk ε v
    rw [hreg₂.levelProjection_flow hvS₂, hreg₂.levelProjection_eq_self (T.stableChartMap_mem_levelSetFlowBelow hk h v).1]
  have hf : MDifferentiableAt (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u :=
    (T.contMDiff_stableSphereToLevel hk h u).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt I I (S.levelProjection b₂) (Ψ'.stableSphereToLevel b hk ε u) := by
    refine (hreg₂.contMDiffAt_levelProjection ?_).mdifferentiableAt (by simp)
    rw [GradientSlabData.AdaptedChart.stableSphereToLevel, GradientSlabData.levelProjection, flow_mem_orbitsMeetingLevel_iff]
    exact ⟨0, by rw [S.cutoffFlow_zero]; exact (T.stableChartMap_mem_levelSetFlowBelow hk h u).1⟩
  have key := mfderiv_comp u hg hf
  rw [hleft] at key
  have hinj := hψd u
  rw [key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv I I (S.levelProjection b₂) (Ψ'.stableSphereToLevel b hk ε u)) ((mfderiv (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u) v₁) =
    (mfderiv I I (S.levelProjection b₂) (Ψ'.stableSphereToLevel b hk ε u)) ((mfderiv (𝓡 l) I (Ψ'.stableSphereToLevel b hk ε) u) v₂)
  rw [hv]

end GradientSlabData.IsolatedCriticalPair

end

section

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ}

omit [T2Space M] in
lemma RegularInteriorLevel.isRegularValue (hb : S.RegularInteriorLevel b) : IsRegularValue n S.heightFunction b :=
  ⟨S.contMDiff_heightFunction, fun x hx => hb.not_isCriticalPoint x hx⟩

namespace IsolatedCriticalPair

variable {p q : M} (T : S.IsolatedCriticalPair p q b) {lam m : ℕ} {Ψ : S.AdaptedChart p lam} {R ε : ℝ}
include T

def unstableSphere (T : S.IsolatedCriticalPair p q b) (Ψ : S.AdaptedChart p lam)
    (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h : T.IsAdmissibleRadiusBelow Ψ R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : ↥(S.heightFunction ⁻¹' {b}) :=
  ⟨Ψ.unstableSphereToLevel b hk ε u, T.heightFunction_unstableSphereToLevel hk h u⟩

variable [IsRegularValue n S.heightFunction b] (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  (h : T.IsAdmissibleRadiusBelow Ψ R ε)

omit [IsRegularValue n S.heightFunction b] in
@[simp] lemma coe_unstableSphere (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ((T.unstableSphere Ψ hk h u : ↥(S.heightFunction ⁻¹' {b})) : M) = Ψ.unstableSphereToLevel b hk ε u := rfl

theorem contMDiff_unstableSphere : ContMDiff (𝓡 m) (𝓡 n) ∞ (T.unstableSphere Ψ hk h) :=
  (T.contMDiff_unstableSphereToLevel hk h).codRestrict_preimage _

omit [IsRegularValue n S.heightFunction b] in
theorem unstableSphere_injective : Injective (T.unstableSphere Ψ hk h) :=
  fun _ _ huv => T.unstableSphereToLevel_injective hk h (congrArg Subtype.val huv)

theorem mfderiv_unstableSphere_injective (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    Injective (mfderiv (𝓡 m) (𝓡 n) (T.unstableSphere Ψ hk h) u) := by
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 n) (T.unstableSphere Ψ hk h) u :=
    (T.contMDiff_unstableSphere hk h u).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (T.unstableSphere Ψ hk h u) :=
    (RegularValuePreimage.contMDiff_levelSet_inclusion _).mdifferentiableAt (by simp)
  have key := mfderiv_comp u h2 h1
  have hinj := T.mfderiv_unstableSphereToLevel_injective hk h u
  rw [show Ψ.unstableSphereToLevel b hk ε = Subtype.val ∘ T.unstableSphere Ψ hk h from rfl, key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (T.unstableSphere Ψ hk h u)) ((mfderiv (𝓡 m) (𝓡 n) (T.unstableSphere Ψ hk h) u) v₁) =
    (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (T.unstableSphere Ψ hk h u)) ((mfderiv (𝓡 m) (𝓡 n) (T.unstableSphere Ψ hk h) u) v₂)
  rw [hv]

theorem isSmoothEmbedding_unstableSphere :
    Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 n) ∞ (T.unstableSphere Ψ hk h) :=
  ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.isSmoothEmbedding_of_injective_mfderiv_of_compactSpace (by simp)
    (T.contMDiff_unstableSphere hk h) (T.mfderiv_unstableSphere_injective hk h) (T.unstableSphere_injective hk h)

omit [IsRegularValue n S.heightFunction b] in
theorem image_coe_range_unstableSphere [SigmaCompactSpace M] :
    Subtype.val '' range (T.unstableSphere Ψ hk h) = S.levelSetFlowAbove b (S.heightFunction p) := by
  rw [← range_comp]; exact T.range_unstableSphereToLevel hk h

variable {l : ℕ} {Ψ' : S.AdaptedChart q (l + 1)} {k : ℕ}

omit hk h in
def stableSphere (T : S.IsolatedCriticalPair p q b) (Ψ' : S.AdaptedChart q (l + 1))
    (hk : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h : T.IsAdmissibleRadiusAbove Ψ' R ε)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) : ↥(S.heightFunction ⁻¹' {b}) :=
  ⟨Ψ'.stableSphereToLevel b hk ε u, T.heightFunction_stableSphereToLevel hk h u⟩

omit hk h
variable (hk' : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h' : T.IsAdmissibleRadiusAbove Ψ' R ε)

omit [IsRegularValue n S.heightFunction b] in
@[simp] lemma coe_stableSphere (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :
    ((T.stableSphere Ψ' hk' h' u : ↥(S.heightFunction ⁻¹' {b})) : M) = Ψ'.stableSphereToLevel b hk' ε u := rfl

theorem contMDiff_stableSphere : ContMDiff (𝓡 l) (𝓡 n) ∞ (T.stableSphere Ψ' hk' h') :=
  (T.contMDiff_stableSphereToLevel hk' h').codRestrict_preimage _

omit [IsRegularValue n S.heightFunction b] in
theorem stableSphere_injective : Injective (T.stableSphere Ψ' hk' h') :=
  fun _ _ huv => T.stableSphereToLevel_injective hk' h' (congrArg Subtype.val huv)

theorem mfderiv_stableSphere_injective (u : sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1) :
    Injective (mfderiv (𝓡 l) (𝓡 n) (T.stableSphere Ψ' hk' h') u) := by
  have h1 : MDifferentiableAt (𝓡 l) (𝓡 n) (T.stableSphere Ψ' hk' h') u :=
    (T.contMDiff_stableSphere hk' h' u).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(S.heightFunction ⁻¹' {b}) → M) (T.stableSphere Ψ' hk' h' u) :=
    (RegularValuePreimage.contMDiff_levelSet_inclusion _).mdifferentiableAt (by simp)
  have key := mfderiv_comp u h2 h1
  have hinj := T.mfderiv_stableSphereToLevel_injective hk' h' u
  rw [show Ψ'.stableSphereToLevel b hk' ε = Subtype.val ∘ T.stableSphere Ψ' hk' h' from rfl, key] at hinj
  intro v₁ v₂ hv
  refine hinj ?_
  change (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (T.stableSphere Ψ' hk' h' u)) ((mfderiv (𝓡 l) (𝓡 n) (T.stableSphere Ψ' hk' h') u) v₁) =
    (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (T.stableSphere Ψ' hk' h' u)) ((mfderiv (𝓡 l) (𝓡 n) (T.stableSphere Ψ' hk' h') u) v₂)
  rw [hv]

theorem isSmoothEmbedding_stableSphere :
    Manifold.IsSmoothEmbedding (𝓡 l) (𝓡 n) ∞ (T.stableSphere Ψ' hk' h') :=
  ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.isSmoothEmbedding_of_injective_mfderiv_of_compactSpace (by simp)
    (T.contMDiff_stableSphere hk' h') (T.mfderiv_stableSphere_injective hk' h') (T.stableSphere_injective hk' h')

omit [IsRegularValue n S.heightFunction b] in
theorem image_coe_range_stableSphere [SigmaCompactSpace M] :
    Subtype.val '' range (T.stableSphere Ψ' hk' h') = S.levelSetFlowBelow b (S.heightFunction q) := by
  rw [← range_comp]; exact T.range_stableSphereToLevel hk' h'

end IsolatedCriticalPair

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
