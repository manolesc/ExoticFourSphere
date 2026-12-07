import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormData
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.BlockOperator

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData.AdaptedChart

variable {S : GradientSlabData I M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam)

theorem levelProjection_eq_chart_symm_normalFormFlow {c : ℝ} (hc : S.RegularInteriorLevel c) {x : M} (hx : x ∈ Ψ.chart.source) {t₁ t₂ : ℝ}
    (h0 : (0 : ℝ) ∈ Ioo t₁ t₂) (hin : ∀ s ∈ Ioo t₁ t₂, normalFormFlow lam s (Ψ.chart x) ∈ Ψ.chart.target)
    {sa sb : ℝ} (hsa : sa ∈ Ioo t₁ t₂) (hsb : sb ∈ Ioo t₁ t₂) (hab : sa ≤ sb)
    (ha : S.heightFunction (Ψ.chart.symm (normalFormFlow lam sa (Ψ.chart x))) ≤ c) (hb : c ≤ S.heightFunction (Ψ.chart.symm (normalFormFlow lam sb (Ψ.chart x)))) :
    x ∈ S.orbitsMeetingLevel c ∧ S.crossingTime c x ∈ Icc sa sb ∧ S.levelProjection c x = Ψ.chart.symm (normalFormFlow lam (S.crossingTime c x) (Ψ.chart x)) := by
  have hθ : ∀ s ∈ Ioo t₁ t₂, S.cutoffFlow s x = Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x)) := fun s hs =>
    Ψ.flow_eq_symm_normalFormFlow hx h0 hin hs
  have hcont : ContinuousOn (fun s => S.heightFunction (S.cutoffFlow s x)) (Icc sa sb) := (S.continuous_heightFunction_flow x).continuousOn
  have hmem : c ∈ Icc (S.heightFunction (S.cutoffFlow sa x)) (S.heightFunction (S.cutoffFlow sb x)) := by
    rw [hθ sa hsa, hθ sb hsb]; exact ⟨ha, hb⟩
  obtain ⟨s₁, hs₁, hFs₁⟩ := intermediate_value_Icc hab hcont hmem
  have hτ : S.crossingTime c x = s₁ := hc.crossingTime_eq_of_heightFunction_flow_eq hFs₁
  refine ⟨⟨s₁, hFs₁⟩, hτ ▸ hs₁, ?_⟩
  show S.cutoffFlow (S.crossingTime c x) x = _
  rw [hτ]
  exact hθ s₁ ⟨hsa.1.trans_le hs₁.1, hs₁.2.trans_lt hsb.2⟩

end GradientSlabData.AdaptedChart

lemma norm_ofLp_le {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) : ‖(WithLp.ofLp y : Fin m → ℝ)‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => PiLp.norm_apply_le y i

end

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} (Fr : T.NormalFormData lam k)

def lowerWorkingLevel : ℝ := S.heightFunction p + Fr.sliceParameter ^ 2

def upperWorkingLevel : ℝ := S.heightFunction q - Fr.sliceParameter ^ 2

lemma lowerWorkingLevel_eq : Fr.lowerWorkingLevel = S.heightFunction p + Fr.sliceParameter ^ 2 := rfl
lemma upperWorkingLevel_eq : Fr.upperWorkingLevel = S.heightFunction q - Fr.sliceParameter ^ 2 := rfl

lemma sliceParameter_sq_pos : 0 < Fr.sliceParameter ^ 2 := pow_pos Fr.sliceParameter_pos 2

lemma lowerCriticalValue_lt_lowerWorkingLevel : S.heightFunction p < Fr.lowerWorkingLevel := by rw [lowerWorkingLevel_eq]; linarith [Fr.sliceParameter_sq_pos]

lemma lowerWorkingLevel_lt_upperWorkingLevel : Fr.lowerWorkingLevel < Fr.upperWorkingLevel := by rw [lowerWorkingLevel_eq, upperWorkingLevel_eq]; linarith [Fr.heightFunction_add_lt_heightFunction_sub, Fr.sliceParameter_sq_pos]

lemma upperWorkingLevel_lt_upperCriticalValue : Fr.upperWorkingLevel < S.heightFunction q := by rw [upperWorkingLevel_eq]; linarith [Fr.sliceParameter_sq_pos]

lemma lowerCriticalValue_lt_upperWorkingLevel : S.heightFunction p < Fr.upperWorkingLevel := Fr.lowerCriticalValue_lt_lowerWorkingLevel.trans Fr.lowerWorkingLevel_lt_upperWorkingLevel

lemma lowerWorkingLevel_lt_upperCriticalValue : Fr.lowerWorkingLevel < S.heightFunction q := Fr.lowerWorkingLevel_lt_upperWorkingLevel.trans Fr.upperWorkingLevel_lt_upperCriticalValue

lemma isolatedCriticalPair_lowerWorkingLevel : S.IsolatedCriticalPair p q Fr.lowerWorkingLevel := T.of_level Fr.lowerCriticalValue_lt_lowerWorkingLevel Fr.lowerWorkingLevel_lt_upperCriticalValue

lemma isolatedCriticalPair_upperWorkingLevel : S.IsolatedCriticalPair p q Fr.upperWorkingLevel := T.of_level Fr.lowerCriticalValue_lt_upperWorkingLevel Fr.upperWorkingLevel_lt_upperCriticalValue

lemma regularInteriorLevel_lowerWorkingLevel : S.RegularInteriorLevel Fr.lowerWorkingLevel := Fr.isolatedCriticalPair_lowerWorkingLevel.regularInteriorLevel_level

lemma regularInteriorLevel_upperWorkingLevel : S.RegularInteriorLevel Fr.upperWorkingLevel := Fr.isolatedCriticalPair_upperWorkingLevel.regularInteriorLevel_level

lemma heightFunction_lowerChart_symm {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ} (hw : w ∈ Fr.lowerChart.chart.target) :
    S.heightFunction (Fr.lowerChart.chart.symm w) = S.heightFunction p + normalFormQuadratic lam w := by
  have := Fr.lowerChart.eq_add_normalFormQuadratic _ (Fr.lowerChart.chart.map_target hw)
  rwa [Fr.lowerChart.chart.right_inv hw] at this

lemma heightFunction_upperChart_symm {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ} (hw : w ∈ Fr.upperChart.chart.target) :
    S.heightFunction (Fr.upperChart.chart.symm w) = S.heightFunction q + normalFormQuadratic (lam + 1) w := by
  have := Fr.upperChart.eq_add_normalFormQuadratic _ (Fr.upperChart.chart.map_target hw)
  rwa [Fr.upperChart.chart.right_inv hw] at this

lemma tripleConcatEquiv_mem_lowerChart_target {y : Fin lam → ℝ} {u : ℝ} {z : Fin k → ℝ} (hy : ‖y‖ ≤ Fr.radius) (hu : |u| ≤ Fr.radius)
    (hz : ‖z‖ ≤ Fr.radius) : tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z) ∈ Fr.lowerChart.chart.target :=
  Fr.closedBall_subset_lowerChart_target (mem_closedBall_zero_iff.2 ((norm_tripleConcatEquiv_le_iff Fr.index_succ_add_eq_finrank y u z Fr.radius_pos.le).2 ⟨hy, hu, hz⟩))

lemma tripleConcatEquiv_mem_upperChart_target {y : Fin lam → ℝ} {u : ℝ} {z : Fin k → ℝ} (hy : ‖y‖ ≤ Fr.radius) (hu : |u| ≤ Fr.radius)
    (hz : ‖z‖ ≤ Fr.radius) : tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z) ∈ Fr.upperChart.chart.target :=
  Fr.closedBall_subset_upperChart_target (mem_closedBall_zero_iff.2 ((norm_tripleConcatEquiv_le_iff Fr.index_succ_add_eq_finrank y u z Fr.radius_pos.le).2 ⟨hy, hu, hz⟩))

lemma heightFunction_lowerChart_symm_tripleConcatEquiv (y : EuclideanSpace ℝ (Fin lam)) (u : ℝ) (z : EuclideanSpace ℝ (Fin k))
    (h : tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp y, u, WithLp.ofLp z) ∈ Fr.lowerChart.chart.target) :
    S.heightFunction (Fr.lowerChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp y, u, WithLp.ofLp z))) = S.heightFunction p - ‖y‖ ^ 2 + u ^ 2 + ‖z‖ ^ 2 := by
  rw [Fr.heightFunction_lowerChart_symm h, normalFormQuadratic_tripleConcatEquiv, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; ring

lemma heightFunction_upperChart_symm_tripleConcatEquiv (y : EuclideanSpace ℝ (Fin lam)) (u : ℝ) (z : EuclideanSpace ℝ (Fin k))
    (h : tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp y, u, WithLp.ofLp z) ∈ Fr.upperChart.chart.target) :
    S.heightFunction (Fr.upperChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp y, u, WithLp.ofLp z))) = S.heightFunction q - ‖y‖ ^ 2 - u ^ 2 + ‖z‖ ^ 2 := by
  rw [Fr.heightFunction_upperChart_symm h, normalFormQuadratic_succ_tripleConcatEquiv, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; ring

def lowerSliceCrossing (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) :=
  (WithLp.toLp 2 ((((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 / (2 * Fr.sliceParameter)) • ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).1),
    WithLp.toLp 2 (((2 * Fr.sliceParameter) / ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1) • ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.2))

def upperSliceCrossing (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) :=
  (WithLp.toLp 2 ((-((2 * Fr.sliceParameter) / ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1)) • ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).1),
    WithLp.toLp 2 ((-(((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 / (2 * Fr.sliceParameter))) • ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.2))

lemma two_mul_sliceParameter_pos : 0 < 2 * Fr.sliceParameter := by linarith [Fr.sliceParameter_pos]

lemma two_mul_sliceParameter_ne_zero : 2 * Fr.sliceParameter ≠ 0 := Fr.two_mul_sliceParameter_pos.ne'

lemma lowerSliceCrossing_tripleConcatEquiv (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    Fr.lowerSliceCrossing (tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z)) = (WithLp.toLp 2 ((u / (2 * Fr.sliceParameter)) • y), WithLp.toLp 2 (((2 * Fr.sliceParameter) / u) • z)) := by
  simp only [lowerSliceCrossing, ContinuousLinearEquiv.symm_apply_apply]

lemma upperSliceCrossing_tripleConcatEquiv (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) :
    Fr.upperSliceCrossing (tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z)) =
      (WithLp.toLp 2 ((-((2 * Fr.sliceParameter) / u)) • y), WithLp.toLp 2 ((-(u / (2 * Fr.sliceParameter))) • z)) := by
  simp only [upperSliceCrossing, ContinuousLinearEquiv.symm_apply_apply]

lemma lowerSliceCrossing_tripleConcatEquiv_slice (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.lowerSliceCrossing (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2)) = v := by
  rw [lowerSliceCrossing_tripleConcatEquiv, div_self Fr.two_mul_sliceParameter_ne_zero, one_smul, one_smul]

lemma upperSliceCrossing_tripleConcatEquiv_slice (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.upperSliceCrossing (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, -(2 * Fr.sliceParameter), WithLp.ofLp v.2)) = v := by
  rw [upperSliceCrossing_tripleConcatEquiv, div_neg, neg_neg, div_self Fr.two_mul_sliceParameter_ne_zero, neg_div, neg_neg, div_self Fr.two_mul_sliceParameter_ne_zero, one_smul, one_smul]

lemma lowerSliceCrossing_axis_eq_zero (u : ℝ) : Fr.lowerSliceCrossing (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, u, 0)) = 0 := by
  rw [lowerSliceCrossing_tripleConcatEquiv, smul_zero, smul_zero]; rfl

lemma upperSliceCrossing_axis_eq_zero (u : ℝ) : Fr.upperSliceCrossing (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, u, 0)) = 0 := by
  rw [upperSliceCrossing_tripleConcatEquiv, smul_zero, smul_zero]; rfl

lemma lowerSliceCrossing_normalFormFlow (s : ℝ) {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hw : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 ≠ 0) : Fr.lowerSliceCrossing (normalFormFlow lam s w) = Fr.lowerSliceCrossing w := by
  obtain ⟨⟨y, u, z⟩, rfl⟩ := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply] at hw
  change u ≠ 0 at hw
  rw [normalFormFlow_tripleConcatEquiv, lowerSliceCrossing_tripleConcatEquiv, lowerSliceCrossing_tripleConcatEquiv, smul_smul, smul_smul]
  have h1 : Real.exp s * u / (2 * Fr.sliceParameter) * Real.exp (-s) = u / (2 * Fr.sliceParameter) := by
    rw [Real.exp_neg]; field_simp
  have h2 : 2 * Fr.sliceParameter / (Real.exp s * u) * Real.exp s = 2 * Fr.sliceParameter / u := by
    field_simp
  rw [h1, h2]

lemma upperSliceCrossing_normalFormFlow (s : ℝ) {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hw : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 ≠ 0) :
    Fr.upperSliceCrossing (normalFormFlow (lam + 1) s w) = Fr.upperSliceCrossing w := by
  obtain ⟨⟨y, u, z⟩, rfl⟩ := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply] at hw
  change u ≠ 0 at hw
  rw [normalFormFlow_succ_tripleConcatEquiv, upperSliceCrossing_tripleConcatEquiv, upperSliceCrossing_tripleConcatEquiv, smul_smul, smul_smul]
  have h1 : -(2 * Fr.sliceParameter / (Real.exp (-s) * u)) * Real.exp (-s) = -(2 * Fr.sliceParameter / u) := by
    have := Real.exp_pos (-s); field_simp
  have h2 : -(Real.exp (-s) * u / (2 * Fr.sliceParameter)) * Real.exp s = -(u / (2 * Fr.sliceParameter)) := by
    rw [Real.exp_neg]; field_simp
  rw [h1, h2]

lemma contDiffAt_lowerSliceCrossing {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hw : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 ≠ 0) : ContDiffAt ℝ ∞ Fr.lowerSliceCrossing w := by
  have hl : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w) w := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm.contDiff.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1) w :=
    contDiffAt_fst.comp w (contDiffAt_snd.comp w hl)
  have hy : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).1) w := contDiffAt_fst.comp w hl
  have hz : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.2) w :=
    contDiffAt_snd.comp w (contDiffAt_snd.comp w hl)
  refine ContDiffAt.prodMk ?_ ?_
  · exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp w ((hu.div contDiffAt_const Fr.two_mul_sliceParameter_ne_zero).smul hy)
  · exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp w ((contDiffAt_const.div hu hw).smul hz)

lemma contDiffAt_upperSliceCrossing {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hw : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 ≠ 0) : ContDiffAt ℝ ∞ Fr.upperSliceCrossing w := by
  have hl : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w) w := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm.contDiff.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1) w :=
    contDiffAt_fst.comp w (contDiffAt_snd.comp w hl)
  have hy : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).1) w := contDiffAt_fst.comp w hl
  have hz : ContDiffAt ℝ ∞ (fun w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ =>
      ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.2) w :=
    contDiffAt_snd.comp w (contDiffAt_snd.comp w hl)
  refine ContDiffAt.prodMk ?_ ?_
  · exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp w ((contDiffAt_const.div hu hw).neg.smul hy)
  · exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp w ((hu.div contDiffAt_const Fr.two_mul_sliceParameter_ne_zero).neg.smul hz)

def lowerSliceEmbedding (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : M :=
  Fr.lowerChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2))

def upperSliceEmbedding (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : M :=
  Fr.upperChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, -(2 * Fr.sliceParameter), WithLp.ofLp v.2))

lemma lowerSliceEmbedding_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.lowerSliceEmbedding v = Fr.lowerChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2)) := rfl
lemma upperSliceEmbedding_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.upperSliceEmbedding v = Fr.upperChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, -(2 * Fr.sliceParameter), WithLp.ofLp v.2)) := rfl

def lowerSliceAxisPoint : M := Fr.lowerChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0))

def upperLevelAxisPoint : M := Fr.upperChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0))

def lowerLevelAxisPoint : M := Fr.lowerChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, Fr.sliceParameter, 0))

def upperSliceAxisPoint : M := Fr.upperChart.chart.symm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -(2 * Fr.sliceParameter), 0))

lemma lowerSliceEmbedding_zero : Fr.lowerSliceEmbedding 0 = Fr.lowerSliceAxisPoint := rfl
lemma upperSliceEmbedding_zero : Fr.upperSliceEmbedding 0 = Fr.upperSliceAxisPoint := rfl

lemma norm_ofLp_fst_le (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    ‖(WithLp.ofLp v.1 : Fin lam → ℝ)‖ ≤ ‖v‖ :=
  (norm_ofLp_le v.1).trans (norm_fst_le v)

lemma norm_ofLp_snd_le (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    ‖(WithLp.ofLp v.2 : Fin k → ℝ)‖ ≤ ‖v‖ :=
  (norm_ofLp_le v.2).trans (norm_snd_le v)

lemma abs_two_mul_sliceParameter : |2 * Fr.sliceParameter| = 2 * Fr.sliceParameter := abs_of_pos Fr.two_mul_sliceParameter_pos

lemma tripleConcatEquiv_slice_mem_lowerChart_target {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2) ∈ Fr.lowerChart.chart.target :=
  Fr.tripleConcatEquiv_mem_lowerChart_target ((norm_ofLp_fst_le v).trans hv) (by rw [Fr.abs_two_mul_sliceParameter]; exact Fr.two_mul_sliceParameter_le_radius)
    ((norm_ofLp_snd_le v).trans hv)

lemma tripleConcatEquiv_slice_mem_upperChart_target {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, -(2 * Fr.sliceParameter), WithLp.ofLp v.2) ∈ Fr.upperChart.chart.target :=
  Fr.tripleConcatEquiv_mem_upperChart_target ((norm_ofLp_fst_le v).trans hv) (by rw [abs_neg, Fr.abs_two_mul_sliceParameter]; exact Fr.two_mul_sliceParameter_le_radius)
    ((norm_ofLp_snd_le v).trans hv)

lemma lowerSliceEmbedding_mem_lowerChart_source {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    Fr.lowerSliceEmbedding v ∈ Fr.lowerChart.chart.source :=
  Fr.lowerChart.chart.map_target (Fr.tripleConcatEquiv_slice_mem_lowerChart_target hv)

lemma upperSliceEmbedding_mem_upperChart_source {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    Fr.upperSliceEmbedding v ∈ Fr.upperChart.chart.source :=
  Fr.upperChart.chart.map_target (Fr.tripleConcatEquiv_slice_mem_upperChart_target hv)

lemma lowerChart_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    Fr.lowerChart.chart (Fr.lowerSliceEmbedding v) = tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2) :=
  Fr.lowerChart.chart.right_inv (Fr.tripleConcatEquiv_slice_mem_lowerChart_target hv)

lemma upperChart_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    Fr.upperChart.chart (Fr.upperSliceEmbedding v) = tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, -(2 * Fr.sliceParameter), WithLp.ofLp v.2) :=
  Fr.upperChart.chart.right_inv (Fr.tripleConcatEquiv_slice_mem_upperChart_target hv)

lemma heightFunction_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    S.heightFunction (Fr.lowerSliceEmbedding v) = S.heightFunction p - ‖v.1‖ ^ 2 + 4 * Fr.sliceParameter ^ 2 + ‖v.2‖ ^ 2 := by
  rw [lowerSliceEmbedding_def, Fr.heightFunction_lowerChart_symm_tripleConcatEquiv _ _ _ (Fr.tripleConcatEquiv_slice_mem_lowerChart_target hv)]; ring

lemma heightFunction_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) :
    S.heightFunction (Fr.upperSliceEmbedding v) = S.heightFunction q - ‖v.1‖ ^ 2 - 4 * Fr.sliceParameter ^ 2 + ‖v.2‖ ^ 2 := by
  rw [upperSliceEmbedding_def, Fr.heightFunction_upperChart_symm_tripleConcatEquiv _ _ _ (Fr.tripleConcatEquiv_slice_mem_upperChart_target hv)]; ring

lemma contMDiffAt_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.radius) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) (𝓡 (n + 1)) ∞ Fr.lowerSliceEmbedding v := by
  have h1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) =>
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2)) :=
    (tripleConcatEquiv Fr.index_succ_add_eq_finrank).contDiff.comp (((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst).prodMk
      (contDiff_const.prodMk ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd)))
  exact ((Fr.lowerChart.contMDiffOn_symm _ (Fr.tripleConcatEquiv_slice_mem_lowerChart_target hv.le)).contMDiffAt
    (Fr.lowerChart.chart.open_target.mem_nhds (Fr.tripleConcatEquiv_slice_mem_lowerChart_target hv.le))).comp v h1.contMDiff.contMDiffAt

lemma contMDiffAt_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.radius) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) (𝓡 (n + 1)) ∞ Fr.upperSliceEmbedding v := by
  have h1 : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) =>
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, -(2 * Fr.sliceParameter), WithLp.ofLp v.2)) :=
    (tripleConcatEquiv Fr.index_succ_add_eq_finrank).contDiff.comp (((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst).prodMk
      (contDiff_const.prodMk ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd)))
  exact ((Fr.upperChart.contMDiffOn_symm _ (Fr.tripleConcatEquiv_slice_mem_upperChart_target hv.le)).contMDiffAt
    (Fr.upperChart.chart.open_target.mem_nhds (Fr.tripleConcatEquiv_slice_mem_upperChart_target hv.le))).comp v h1.contMDiff.contMDiffAt

lemma continuousAt_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.radius) :
    ContinuousAt Fr.lowerSliceEmbedding v := (Fr.contMDiffAt_lowerSliceEmbedding hv).continuousAt
lemma continuousAt_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.radius) :
    ContinuousAt Fr.upperSliceEmbedding v := (Fr.contMDiffAt_upperSliceEmbedding hv).continuousAt

lemma lowerSliceAxisPoint_mem_connectingOrbit : Fr.lowerSliceAxisPoint ∈ T.connectingOrbit Fr.orbitPoint := Fr.lowerChart_axis_mem_connectingOrbit (2 * Fr.sliceParameter) ⟨Fr.two_mul_sliceParameter_pos, Fr.two_mul_sliceParameter_le_radius⟩
lemma lowerLevelAxisPoint_mem_connectingOrbit : Fr.lowerLevelAxisPoint ∈ T.connectingOrbit Fr.orbitPoint := Fr.lowerChart_axis_mem_connectingOrbit Fr.sliceParameter ⟨Fr.sliceParameter_pos, Fr.sliceParameter_le_radius⟩
lemma upperLevelAxisPoint_mem_connectingOrbit : Fr.upperLevelAxisPoint ∈ T.connectingOrbit Fr.orbitPoint := Fr.upperChart_axis_mem_connectingOrbit Fr.sliceParameter ⟨Fr.sliceParameter_pos, Fr.sliceParameter_le_radius⟩
lemma upperSliceAxisPoint_mem_connectingOrbit : Fr.upperSliceAxisPoint ∈ T.connectingOrbit Fr.orbitPoint := Fr.upperChart_axis_mem_connectingOrbit (2 * Fr.sliceParameter) ⟨Fr.two_mul_sliceParameter_pos, Fr.two_mul_sliceParameter_le_radius⟩

lemma tripleConcatEquiv_axis_mem_lowerChart_target {r : ℝ} (hr : |r| ≤ Fr.radius) : tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, r, 0) ∈ Fr.lowerChart.chart.target :=
  Fr.tripleConcatEquiv_mem_lowerChart_target (by rw [norm_zero]; exact Fr.radius_pos.le) hr (by rw [norm_zero]; exact Fr.radius_pos.le)

lemma tripleConcatEquiv_axis_mem_upperChart_target {r : ℝ} (hr : |r| ≤ Fr.radius) : tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, r, 0) ∈ Fr.upperChart.chart.target :=
  Fr.tripleConcatEquiv_mem_upperChart_target (by rw [norm_zero]; exact Fr.radius_pos.le) hr (by rw [norm_zero]; exact Fr.radius_pos.le)

lemma heightFunction_lowerLevelAxisPoint : S.heightFunction Fr.lowerLevelAxisPoint = Fr.lowerWorkingLevel := by
  rw [lowerLevelAxisPoint, Fr.heightFunction_lowerChart_symm (Fr.tripleConcatEquiv_axis_mem_lowerChart_target (by rw [abs_of_pos Fr.sliceParameter_pos]; exact Fr.sliceParameter_le_radius)), normalFormQuadratic_tripleConcatEquiv, lowerWorkingLevel_eq]
  simp

lemma heightFunction_upperLevelAxisPoint : S.heightFunction Fr.upperLevelAxisPoint = Fr.upperWorkingLevel := by
  rw [upperLevelAxisPoint, Fr.heightFunction_upperChart_symm (Fr.tripleConcatEquiv_axis_mem_upperChart_target (by rw [abs_neg, abs_of_pos Fr.sliceParameter_pos]; exact Fr.sliceParameter_le_radius)),
    normalFormQuadratic_succ_tripleConcatEquiv, upperWorkingLevel_eq]
  simp [sub_eq_add_neg]

lemma upperLevelAxisPoint_mem_upperChart_source : Fr.upperLevelAxisPoint ∈ Fr.upperChart.chart.source :=
  Fr.upperChart.chart.map_target (Fr.tripleConcatEquiv_axis_mem_upperChart_target (by rw [abs_neg, abs_of_pos Fr.sliceParameter_pos]; exact Fr.sliceParameter_le_radius))

lemma lowerLevelAxisPoint_mem_lowerChart_source : Fr.lowerLevelAxisPoint ∈ Fr.lowerChart.chart.source :=
  Fr.lowerChart.chart.map_target (Fr.tripleConcatEquiv_axis_mem_lowerChart_target (by rw [abs_of_pos Fr.sliceParameter_pos]; exact Fr.sliceParameter_le_radius))

lemma upperChart_upperLevelAxisPoint : Fr.upperChart.chart Fr.upperLevelAxisPoint = tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0) :=
  Fr.upperChart.chart.right_inv (Fr.tripleConcatEquiv_axis_mem_upperChart_target (by rw [abs_neg, abs_of_pos Fr.sliceParameter_pos]; exact Fr.sliceParameter_le_radius))

lemma lowerChart_lowerLevelAxisPoint : Fr.lowerChart.chart Fr.lowerLevelAxisPoint = tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, Fr.sliceParameter, 0) :=
  Fr.lowerChart.chart.right_inv (Fr.tripleConcatEquiv_axis_mem_lowerChart_target (by rw [abs_of_pos Fr.sliceParameter_pos]; exact Fr.sliceParameter_le_radius))

lemma levelProjection_eq_of_mem_connectingOrbit {c : ℝ} (hc : S.RegularInteriorLevel c) {x x' : M} (hx : x ∈ T.connectingOrbit Fr.orbitPoint) (hx' : x' ∈ T.connectingOrbit Fr.orbitPoint)
    (hF : S.heightFunction x' = c) : x ∈ S.orbitsMeetingLevel c ∧ S.levelProjection c x = x' := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨t', rfl⟩ := hx'
  have h1 : S.heightFunction (S.cutoffFlow (t' - t) (S.cutoffFlow t Fr.orbitPoint)) = c := by rwa [← S.cutoffFlow_add, sub_add_cancel]
  refine ⟨⟨t' - t, h1⟩, ?_⟩
  show S.cutoffFlow (S.crossingTime c (S.cutoffFlow t Fr.orbitPoint)) (S.cutoffFlow t Fr.orbitPoint) = S.cutoffFlow t' Fr.orbitPoint
  rw [hc.crossingTime_eq_of_heightFunction_flow_eq h1, ← S.cutoffFlow_add, sub_add_cancel]

lemma lowerSliceAxisPoint_mem_orbitsMeetingLevel : Fr.lowerSliceAxisPoint ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel := (Fr.levelProjection_eq_of_mem_connectingOrbit Fr.regularInteriorLevel_upperWorkingLevel Fr.lowerSliceAxisPoint_mem_connectingOrbit Fr.upperLevelAxisPoint_mem_connectingOrbit Fr.heightFunction_upperLevelAxisPoint).1

lemma levelProjection_lowerSliceAxisPoint : S.levelProjection Fr.upperWorkingLevel Fr.lowerSliceAxisPoint = Fr.upperLevelAxisPoint :=
  (Fr.levelProjection_eq_of_mem_connectingOrbit Fr.regularInteriorLevel_upperWorkingLevel Fr.lowerSliceAxisPoint_mem_connectingOrbit Fr.upperLevelAxisPoint_mem_connectingOrbit Fr.heightFunction_upperLevelAxisPoint).2

lemma upperSliceAxisPoint_mem_orbitsMeetingLevel : Fr.upperSliceAxisPoint ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel :=
  (Fr.levelProjection_eq_of_mem_connectingOrbit Fr.regularInteriorLevel_lowerWorkingLevel Fr.upperSliceAxisPoint_mem_connectingOrbit Fr.lowerLevelAxisPoint_mem_connectingOrbit Fr.heightFunction_lowerLevelAxisPoint).1

lemma levelProjection_upperSliceAxisPoint : S.levelProjection Fr.lowerWorkingLevel Fr.upperSliceAxisPoint = Fr.lowerLevelAxisPoint :=
  (Fr.levelProjection_eq_of_mem_connectingOrbit Fr.regularInteriorLevel_lowerWorkingLevel Fr.upperSliceAxisPoint_mem_connectingOrbit Fr.lowerLevelAxisPoint_mem_connectingOrbit Fr.heightFunction_lowerLevelAxisPoint).2

def lowerSliceCoord (x : M) : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := Fr.lowerSliceCrossing (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x))

def upperSliceCoord (x : M) : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := Fr.upperSliceCrossing (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))

lemma lowerSliceCoord_eq (x : M) : Fr.lowerSliceCoord x = Fr.lowerSliceCrossing (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x)) := rfl
lemma upperSliceCoord_eq (x : M) : Fr.upperSliceCoord x = Fr.upperSliceCrossing (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x)) := rfl

lemma lowerSliceCoord_flow {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel) (s : ℝ) : Fr.lowerSliceCoord (S.cutoffFlow s x) = Fr.lowerSliceCoord x := by
  rw [lowerSliceCoord_eq, lowerSliceCoord_eq, Fr.regularInteriorLevel_lowerWorkingLevel.levelProjection_flow hx]

lemma upperSliceCoord_flow {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) (s : ℝ) : Fr.upperSliceCoord (S.cutoffFlow s x) = Fr.upperSliceCoord x := by
  rw [upperSliceCoord_eq, upperSliceCoord_eq, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_flow hx]

lemma upperSliceCoord_lowerSliceAxisPoint : Fr.upperSliceCoord Fr.lowerSliceAxisPoint = 0 := by rw [upperSliceCoord_eq, Fr.levelProjection_lowerSliceAxisPoint, Fr.upperChart_upperLevelAxisPoint, upperSliceCrossing_axis_eq_zero]

lemma lowerSliceCoord_upperSliceAxisPoint : Fr.lowerSliceCoord Fr.upperSliceAxisPoint = 0 := by rw [lowerSliceCoord_eq, Fr.levelProjection_upperSliceAxisPoint, Fr.lowerChart_lowerLevelAxisPoint, lowerSliceCrossing_axis_eq_zero]

theorem contMDiffAt_lowerSliceCoord {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel) (hsrc : S.levelProjection Fr.lowerWorkingLevel x ∈ Fr.lowerChart.chart.source)
    (hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x))).2.1 ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ∞ Fr.lowerSliceCoord x :=
  ((Fr.contDiffAt_lowerSliceCrossing hu).contMDiffAt.comp _ (Fr.lowerChart.contMDiffAt hsrc)).comp x
    (Fr.regularInteriorLevel_lowerWorkingLevel.contMDiffAt_levelProjection hx)

theorem contMDiffAt_upperSliceCoord {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) (hsrc : S.levelProjection Fr.upperWorkingLevel x ∈ Fr.upperChart.chart.source)
    (hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))).2.1 ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ∞ Fr.upperSliceCoord x :=
  ((Fr.contDiffAt_upperSliceCrossing hu).contMDiffAt.comp _ (Fr.upperChart.contMDiffAt hsrc)).comp x
    (Fr.regularInteriorLevel_upperWorkingLevel.contMDiffAt_levelProjection hx)

theorem lowerSliceCoord_eq_lowerSliceCrossing {x : M} (hx : x ∈ Fr.lowerChart.chart.source) {t₁ t₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo t₁ t₂)
    (hin : ∀ s ∈ Ioo t₁ t₂, normalFormFlow lam s (Fr.lowerChart.chart x) ∈ Fr.lowerChart.chart.target) {sa sb : ℝ} (hsa : sa ∈ Ioo t₁ t₂)
    (hsb : sb ∈ Ioo t₁ t₂) (hab : sa ≤ sb) (ha : S.heightFunction (Fr.lowerChart.chart.symm (normalFormFlow lam sa (Fr.lowerChart.chart x))) ≤ Fr.lowerWorkingLevel)
    (hb : Fr.lowerWorkingLevel ≤ S.heightFunction (Fr.lowerChart.chart.symm (normalFormFlow lam sb (Fr.lowerChart.chart x)))) (hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart x)).2.1 ≠ 0) :
    x ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel ∧ S.levelProjection Fr.lowerWorkingLevel x ∈ Fr.lowerChart.chart.source ∧
      Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x) = normalFormFlow lam (S.crossingTime Fr.lowerWorkingLevel x) (Fr.lowerChart.chart x) ∧ Fr.lowerSliceCoord x = Fr.lowerSliceCrossing (Fr.lowerChart.chart x) := by
  obtain ⟨hSat, hτ, hproj⟩ := Fr.lowerChart.levelProjection_eq_chart_symm_normalFormFlow Fr.regularInteriorLevel_lowerWorkingLevel hx h0 hin hsa hsb hab ha hb
  have hmem : normalFormFlow lam (S.crossingTime Fr.lowerWorkingLevel x) (Fr.lowerChart.chart x) ∈ Fr.lowerChart.chart.target :=
    hin _ ⟨hsa.1.trans_le hτ.1, hτ.2.trans_lt hsb.2⟩
  have hΨ : Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x) = normalFormFlow lam (S.crossingTime Fr.lowerWorkingLevel x) (Fr.lowerChart.chart x) := by
    rw [hproj, Fr.lowerChart.chart.right_inv hmem]
  refine ⟨hSat, by rw [hproj]; exact Fr.lowerChart.chart.map_target hmem, hΨ, ?_⟩
  rw [lowerSliceCoord_eq, hΨ, lowerSliceCrossing_normalFormFlow _ _ hu]

theorem upperSliceCoord_eq_upperSliceCrossing {x : M} (hx : x ∈ Fr.upperChart.chart.source) {t₁ t₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo t₁ t₂)
    (hin : ∀ s ∈ Ioo t₁ t₂, normalFormFlow (lam + 1) s (Fr.upperChart.chart x) ∈ Fr.upperChart.chart.target) {sa sb : ℝ} (hsa : sa ∈ Ioo t₁ t₂)
    (hsb : sb ∈ Ioo t₁ t₂) (hab : sa ≤ sb) (ha : S.heightFunction (Fr.upperChart.chart.symm (normalFormFlow (lam + 1) sa (Fr.upperChart.chart x))) ≤ Fr.upperWorkingLevel)
    (hb : Fr.upperWorkingLevel ≤ S.heightFunction (Fr.upperChart.chart.symm (normalFormFlow (lam + 1) sb (Fr.upperChart.chart x))))
    (hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart x)).2.1 ≠ 0) :
    x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel ∧ S.levelProjection Fr.upperWorkingLevel x ∈ Fr.upperChart.chart.source ∧
      Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x) = normalFormFlow (lam + 1) (S.crossingTime Fr.upperWorkingLevel x) (Fr.upperChart.chart x) ∧ Fr.upperSliceCoord x = Fr.upperSliceCrossing (Fr.upperChart.chart x) := by
  obtain ⟨hSat, hτ, hproj⟩ := Fr.upperChart.levelProjection_eq_chart_symm_normalFormFlow Fr.regularInteriorLevel_upperWorkingLevel hx h0 hin hsa hsb hab ha hb
  have hmem : normalFormFlow (lam + 1) (S.crossingTime Fr.upperWorkingLevel x) (Fr.upperChart.chart x) ∈ Fr.upperChart.chart.target :=
    hin _ ⟨hsa.1.trans_le hτ.1, hτ.2.trans_lt hsb.2⟩
  have hΨ : Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x) = normalFormFlow (lam + 1) (S.crossingTime Fr.upperWorkingLevel x) (Fr.upperChart.chart x) := by
    rw [hproj, Fr.upperChart.chart.right_inv hmem]
  refine ⟨hSat, by rw [hproj]; exact Fr.upperChart.chart.map_target hmem, hΨ, ?_⟩
  rw [upperSliceCoord_eq, hΨ, upperSliceCrossing_normalFormFlow _ _ hu]

private lemma log_five_div_four_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
private lemma log_four_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
private lemma log_eight_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
private lemma log_four_lt_log_eight : Real.log 4 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
private lemma exp_log_four : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
private lemma exp_neg_log_four : Real.exp (-Real.log 4) = 1 / 4 := by
  rw [Real.exp_neg, exp_log_four]; norm_num

private lemma exp_lt_of_lt_log {s c : ℝ} (hc : 0 < c) (h : s < Real.log c) : Real.exp s < c := by
  calc Real.exp s < Real.exp (Real.log c) := Real.exp_lt_exp.2 h
    _ = c := Real.exp_log hc

private lemma zero_mem_Ioo_neg_log_eight_log_five_div_four : (0 : ℝ) ∈ Ioo (-Real.log 8) (Real.log (5 / 4)) :=
  ⟨by linarith [log_eight_pos], log_five_div_four_pos⟩

private lemma neg_log_four_mem_Ioo_neg_log_eight_log_five_div_four : -Real.log 4 ∈ Ioo (-Real.log 8) (Real.log (5 / 4)) :=
  ⟨by linarith [log_four_lt_log_eight], by linarith [log_four_pos, log_five_div_four_pos]⟩

private lemma zero_mem_Ioo_neg_log_five_div_four_log_eight : (0 : ℝ) ∈ Ioo (-Real.log (5 / 4)) (Real.log 8) :=
  ⟨by linarith [log_five_div_four_pos], log_eight_pos⟩

private lemma log_four_mem_Ioo_neg_log_five_div_four_log_eight : Real.log 4 ∈ Ioo (-Real.log (5 / 4)) (Real.log 8) :=
  ⟨by linarith [log_four_pos, log_five_div_four_pos], log_four_lt_log_eight⟩

lemma sliceParameter_div_three_le_radius : Fr.sliceParameter / 3 ≤ Fr.radius := by linarith [Fr.sliceParameter_pos, Fr.three_mul_sliceParameter_le_radius]

lemma normalFormFlow_lowerChart_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) (s : ℝ) :
    normalFormFlow lam s (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)) =
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp (Real.exp (-s) • v.1), Real.exp s * (2 * Fr.sliceParameter), WithLp.ofLp (Real.exp s • v.2)) := by
  rw [Fr.lowerChart_lowerSliceEmbedding hv, normalFormFlow_tripleConcatEquiv, WithLp.ofLp_smul, WithLp.ofLp_smul]

lemma normalFormFlow_upperChart_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) (s : ℝ) :
    normalFormFlow (lam + 1) s (Fr.upperChart.chart (Fr.upperSliceEmbedding v)) =
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp (Real.exp (-s) • v.1), Real.exp (-s) * (-(2 * Fr.sliceParameter)),
        WithLp.ofLp (Real.exp s • v.2)) := by
  rw [Fr.upperChart_upperSliceEmbedding hv, normalFormFlow_succ_tripleConcatEquiv, WithLp.ofLp_smul, WithLp.ofLp_smul]

lemma normalFormFlow_lowerSliceEmbedding_mem_target {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) {s : ℝ}
    (hs : s ∈ Ioo (-Real.log 8) (Real.log (5 / 4))) :
    normalFormFlow lam s (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)) ∈ Fr.lowerChart.chart.target := by
  have hε := Fr.sliceParameter_pos
  have h3 := Fr.three_mul_sliceParameter_le_radius
  have h1 : Real.exp (-s) < 8 := exp_lt_of_lt_log (by norm_num) (by linarith [hs.1])
  have h2 : Real.exp s < 5 / 4 := exp_lt_of_lt_log (by norm_num) hs.2
  have hy : ‖(WithLp.ofLp v.1 : Fin lam → ℝ)‖ ≤ Fr.sliceParameter / 3 := (norm_ofLp_fst_le v).trans hv
  have hz : ‖(WithLp.ofLp v.2 : Fin k → ℝ)‖ ≤ Fr.sliceParameter / 3 := (norm_ofLp_snd_le v).trans hv
  rw [Fr.normalFormFlow_lowerChart_lowerSliceEmbedding (hv.trans Fr.sliceParameter_div_three_le_radius)]
  refine Fr.tripleConcatEquiv_mem_lowerChart_target ?_ ?_ ?_
  · rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul h1.le hy (norm_nonneg _) (by norm_num)
    linarith
  · rw [abs_of_pos (mul_pos (Real.exp_pos _) Fr.two_mul_sliceParameter_pos)]
    have := mul_le_mul_of_nonneg_right h2.le Fr.two_mul_sliceParameter_pos.le
    linarith
  · rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul h2.le hz (norm_nonneg _) (by norm_num)
    linarith

lemma normalFormFlow_upperSliceEmbedding_mem_target {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) {s : ℝ}
    (hs : s ∈ Ioo (-Real.log (5 / 4)) (Real.log 8)) :
    normalFormFlow (lam + 1) s (Fr.upperChart.chart (Fr.upperSliceEmbedding v)) ∈ Fr.upperChart.chart.target := by
  have hε := Fr.sliceParameter_pos
  have h3 := Fr.three_mul_sliceParameter_le_radius
  have h1 : Real.exp (-s) < 5 / 4 := exp_lt_of_lt_log (by norm_num) (by linarith [hs.1])
  have h2 : Real.exp s < 8 := exp_lt_of_lt_log (by norm_num) hs.2
  have hy : ‖(WithLp.ofLp v.1 : Fin lam → ℝ)‖ ≤ Fr.sliceParameter / 3 := (norm_ofLp_fst_le v).trans hv
  have hz : ‖(WithLp.ofLp v.2 : Fin k → ℝ)‖ ≤ Fr.sliceParameter / 3 := (norm_ofLp_snd_le v).trans hv
  rw [Fr.normalFormFlow_upperChart_upperSliceEmbedding (hv.trans Fr.sliceParameter_div_three_le_radius)]
  refine Fr.tripleConcatEquiv_mem_upperChart_target ?_ ?_ ?_
  · rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul h1.le hy (norm_nonneg _) (by norm_num)
    linarith
  · rw [mul_neg, abs_neg, abs_of_pos (mul_pos (Real.exp_pos _) Fr.two_mul_sliceParameter_pos)]
    have := mul_le_mul_of_nonneg_right h1.le Fr.two_mul_sliceParameter_pos.le
    linarith
  · rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := mul_le_mul h2.le hz (norm_nonneg _) (by norm_num)
    linarith

lemma heightFunction_normalFormFlow_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) {s : ℝ}
    (hs : normalFormFlow lam s (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)) ∈ Fr.lowerChart.chart.target) :
    S.heightFunction (Fr.lowerChart.chart.symm (normalFormFlow lam s (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)))) =
      S.heightFunction p - Real.exp (-s) ^ 2 * ‖v.1‖ ^ 2 + Real.exp s ^ 2 * (4 * Fr.sliceParameter ^ 2 + ‖v.2‖ ^ 2) := by
  rw [Fr.normalFormFlow_lowerChart_lowerSliceEmbedding hv] at hs ⊢
  rw [Fr.heightFunction_lowerChart_symm_tripleConcatEquiv _ _ _ hs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  ring

lemma heightFunction_normalFormFlow_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.radius) {s : ℝ}
    (hs : normalFormFlow (lam + 1) s (Fr.upperChart.chart (Fr.upperSliceEmbedding v)) ∈ Fr.upperChart.chart.target) :
    S.heightFunction (Fr.upperChart.chart.symm (normalFormFlow (lam + 1) s (Fr.upperChart.chart (Fr.upperSliceEmbedding v)))) =
      S.heightFunction q - Real.exp (-s) ^ 2 * (‖v.1‖ ^ 2 + 4 * Fr.sliceParameter ^ 2) + Real.exp s ^ 2 * ‖v.2‖ ^ 2 := by
  rw [Fr.normalFormFlow_upperChart_upperSliceEmbedding hv] at hs ⊢
  rw [Fr.heightFunction_upperChart_symm_tripleConcatEquiv _ _ _ hs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  ring

theorem lowerSliceCoord_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    Fr.lowerSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel ∧ S.levelProjection Fr.lowerWorkingLevel (Fr.lowerSliceEmbedding v) ∈ Fr.lowerChart.chart.source ∧ Fr.lowerSliceCoord (Fr.lowerSliceEmbedding v) = v := by
  have hε := Fr.sliceParameter_pos
  have hvR : ‖v‖ ≤ Fr.radius := hv.trans Fr.sliceParameter_div_three_le_radius
  have hy : ‖v.1‖ ≤ Fr.sliceParameter / 3 := (norm_fst_le v).trans hv
  have hz : ‖v.2‖ ≤ Fr.sliceParameter / 3 := (norm_snd_le v).trans hv
  have hy0 := norm_nonneg v.1
  have hz0 := norm_nonneg v.2
  have hin : ∀ s ∈ Ioo (-Real.log 8) (Real.log (5 / 4)), normalFormFlow lam s (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)) ∈ Fr.lowerChart.chart.target :=
    fun s hs => Fr.normalFormFlow_lowerSliceEmbedding_mem_target hv hs
  have ha : S.heightFunction (Fr.lowerChart.chart.symm (normalFormFlow lam (-Real.log 4) (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)))) ≤ Fr.lowerWorkingLevel := by
    rw [Fr.heightFunction_normalFormFlow_lowerSliceEmbedding hvR (hin _ neg_log_four_mem_Ioo_neg_log_eight_log_five_div_four), neg_neg, exp_log_four, exp_neg_log_four, lowerWorkingLevel_eq]
    nlinarith
  have hb : Fr.lowerWorkingLevel ≤ S.heightFunction (Fr.lowerChart.chart.symm (normalFormFlow lam 0 (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v)))) := by
    rw [Fr.heightFunction_normalFormFlow_lowerSliceEmbedding hvR (hin _ zero_mem_Ioo_neg_log_eight_log_five_div_four), neg_zero, Real.exp_zero, lowerWorkingLevel_eq]
    nlinarith
  have hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (Fr.lowerSliceEmbedding v))).2.1 ≠ 0 := by
    rw [Fr.lowerChart_lowerSliceEmbedding hvR, ContinuousLinearEquiv.symm_apply_apply]; exact Fr.two_mul_sliceParameter_ne_zero
  obtain ⟨hSat, hsrc, -, hπ⟩ := Fr.lowerSliceCoord_eq_lowerSliceCrossing (Fr.lowerSliceEmbedding_mem_lowerChart_source hvR) zero_mem_Ioo_neg_log_eight_log_five_div_four hin neg_log_four_mem_Ioo_neg_log_eight_log_five_div_four
    zero_mem_Ioo_neg_log_eight_log_five_div_four (by linarith [log_four_pos]) ha hb hu
  exact ⟨hSat, hsrc, by rw [hπ, Fr.lowerChart_lowerSliceEmbedding hvR, lowerSliceCrossing_tripleConcatEquiv_slice]⟩

theorem upperSliceCoord_upperSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    Fr.upperSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel ∧ S.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding v) ∈ Fr.upperChart.chart.source ∧ Fr.upperSliceCoord (Fr.upperSliceEmbedding v) = v := by
  have hε := Fr.sliceParameter_pos
  have hvR : ‖v‖ ≤ Fr.radius := hv.trans Fr.sliceParameter_div_three_le_radius
  have hy : ‖v.1‖ ≤ Fr.sliceParameter / 3 := (norm_fst_le v).trans hv
  have hz : ‖v.2‖ ≤ Fr.sliceParameter / 3 := (norm_snd_le v).trans hv
  have hy0 := norm_nonneg v.1
  have hz0 := norm_nonneg v.2
  have hin : ∀ s ∈ Ioo (-Real.log (5 / 4)) (Real.log 8),
      normalFormFlow (lam + 1) s (Fr.upperChart.chart (Fr.upperSliceEmbedding v)) ∈ Fr.upperChart.chart.target := fun s hs => Fr.normalFormFlow_upperSliceEmbedding_mem_target hv hs
  have ha : S.heightFunction (Fr.upperChart.chart.symm (normalFormFlow (lam + 1) 0 (Fr.upperChart.chart (Fr.upperSliceEmbedding v)))) ≤ Fr.upperWorkingLevel := by
    rw [Fr.heightFunction_normalFormFlow_upperSliceEmbedding hvR (hin _ zero_mem_Ioo_neg_log_five_div_four_log_eight), neg_zero, Real.exp_zero, upperWorkingLevel_eq]
    nlinarith
  have hb : Fr.upperWorkingLevel ≤ S.heightFunction (Fr.upperChart.chart.symm (normalFormFlow (lam + 1) (Real.log 4) (Fr.upperChart.chart (Fr.upperSliceEmbedding v)))) := by
    rw [Fr.heightFunction_normalFormFlow_upperSliceEmbedding hvR (hin _ log_four_mem_Ioo_neg_log_five_div_four_log_eight), exp_log_four, exp_neg_log_four, upperWorkingLevel_eq]
    nlinarith
  have hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (Fr.upperSliceEmbedding v))).2.1 ≠ 0 := by
    rw [Fr.upperChart_upperSliceEmbedding hvR, ContinuousLinearEquiv.symm_apply_apply]; exact neg_ne_zero.2 Fr.two_mul_sliceParameter_ne_zero
  obtain ⟨hSat, hsrc, -, hπ⟩ := Fr.upperSliceCoord_eq_upperSliceCrossing (Fr.upperSliceEmbedding_mem_upperChart_source hvR) zero_mem_Ioo_neg_log_five_div_four_log_eight hin zero_mem_Ioo_neg_log_five_div_four_log_eight
    log_four_mem_Ioo_neg_log_five_div_four_log_eight log_four_pos.le ha hb hu
  exact ⟨hSat, hsrc, by rw [hπ, Fr.upperChart_upperSliceEmbedding hvR, upperSliceCrossing_tripleConcatEquiv_slice]⟩

lemma lowerSliceEmbedding_mem_orbitsMeetingFirstLevel {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    Fr.lowerSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel := (Fr.lowerSliceCoord_lowerSliceEmbedding hv).1
lemma upperSliceEmbedding_mem_orbitsMeetingLevel {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    Fr.upperSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel := (Fr.upperSliceCoord_upperSliceEmbedding hv).1

theorem exists_upperSliceEmbedding_upperSliceCoord_eq_flow {x : M} (hsrc : S.levelProjection Fr.upperWorkingLevel x ∈ Fr.upperChart.chart.source)
    (hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))).2.1 ∈ Icc (-(2 * Fr.sliceParameter)) (-(Fr.sliceParameter / 2)))
    (hy : ‖((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))).1‖ ≤ Fr.sliceParameter / 2)
    (hz : ‖((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))).2.2‖ ≤ Fr.sliceParameter / 2) :
    ∃ s, Fr.upperSliceEmbedding (Fr.upperSliceCoord x) = S.cutoffFlow s x := by
  have hε := Fr.sliceParameter_pos
  have h3 := Fr.three_mul_sliceParameter_le_radius
  obtain ⟨⟨y₂, u₂, z₂⟩, hw⟩ := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).surjective (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))
  rw [← hw, ContinuousLinearEquiv.symm_apply_apply] at hu hy hz
  change u₂ ∈ Icc (-(2 * Fr.sliceParameter)) (-(Fr.sliceParameter / 2)) at hu
  change ‖y₂‖ ≤ Fr.sliceParameter / 2 at hy
  change ‖z₂‖ ≤ Fr.sliceParameter / 2 at hz
  have hu₂ : 0 < -u₂ := by linarith [hu.2]
  have hu₂' : u₂ ≠ 0 := by linarith
  set ρ : ℝ := -u₂ / (2 * Fr.sliceParameter) with hρ
  have hρpos : 0 < ρ := div_pos hu₂ Fr.two_mul_sliceParameter_pos
  have hρle : ρ ≤ 1 := (div_le_one Fr.two_mul_sliceParameter_pos).2 (by linarith [hu.1])
  set s₀ : ℝ := Real.log ρ with hs₀
  have hes₀ : Real.exp s₀ = ρ := Real.exp_log hρpos
  have hens₀ : Real.exp (-s₀) = 2 * Fr.sliceParameter / (-u₂) := by
    rw [Real.exp_neg, hes₀, hρ, inv_div]
  have hs₀le : s₀ ≤ 0 := Real.log_nonpos hρpos.le hρle
  have hinv : 2 * Fr.sliceParameter / (-u₂) ≤ 4 := by rw [div_le_iff₀ hu₂]; linarith [hu.2]
  have hinv0 : 0 < 2 * Fr.sliceParameter / (-u₂) := div_pos Fr.two_mul_sliceParameter_pos hu₂
  have hin : ∀ s ∈ Ioo (s₀ - Real.log (5 / 4)) (Real.log (5 / 4)),
      normalFormFlow (lam + 1) s (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x)) ∈ Fr.upperChart.chart.target := by
    intro s hs
    have h1 : Real.exp (-s) < 2 * Fr.sliceParameter / (-u₂) * (5 / 4) := by
      calc Real.exp (-s) < Real.exp (-s₀ + Real.log (5 / 4)) := Real.exp_lt_exp.2 (by linarith [hs.1])
        _ = 2 * Fr.sliceParameter / (-u₂) * (5 / 4) := by rw [Real.exp_add, hens₀, Real.exp_log (by norm_num)]
    have h2 : Real.exp s < 5 / 4 := exp_lt_of_lt_log (by norm_num) hs.2
    rw [← hw, normalFormFlow_succ_tripleConcatEquiv]
    refine Fr.tripleConcatEquiv_mem_upperChart_target ?_ ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-s) * ‖y₂‖ ≤ (4 * (5 / 4)) * (Fr.sliceParameter / 2) :=
        mul_le_mul (h1.le.trans (by nlinarith)) hy (norm_nonneg _) (by norm_num)
      linarith
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_neg (by linarith [hu.2])]
      have : Real.exp (-s) * (-u₂) ≤ 2 * Fr.sliceParameter / (-u₂) * (5 / 4) * (-u₂) :=
        mul_le_mul_of_nonneg_right h1.le hu₂.le
      have h' : 2 * Fr.sliceParameter / (-u₂) * (5 / 4) * (-u₂) = (5 / 4) * (2 * Fr.sliceParameter) := by
        field_simp
      linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := mul_le_mul h2.le hz (norm_nonneg _) (by norm_num)
      linarith
  have hθ := Fr.upperChart.flow_eq_symm_normalFormFlow hsrc (t₁ := s₀ - Real.log (5 / 4)) (t₂ := Real.log (5 / 4))
    ⟨by linarith [log_five_div_four_pos], log_five_div_four_pos⟩ hin (s := s₀) ⟨by linarith [log_five_div_four_pos], by linarith [log_five_div_four_pos]⟩
  refine ⟨s₀ + S.crossingTime Fr.upperWorkingLevel x, ?_⟩
  rw [S.cutoffFlow_add]
  change Fr.upperSliceEmbedding (Fr.upperSliceCoord x) = S.cutoffFlow s₀ (S.levelProjection Fr.upperWorkingLevel x)
  rw [hθ, upperSliceCoord_eq, ← hw, upperSliceCrossing_tripleConcatEquiv, upperSliceEmbedding_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp, normalFormFlow_succ_tripleConcatEquiv, hens₀, hes₀, hρ]
  have e1 : -(2 * Fr.sliceParameter / u₂) = 2 * Fr.sliceParameter / (-u₂) := by rw [div_neg]
  have e2 : -(u₂ / (2 * Fr.sliceParameter)) = -u₂ / (2 * Fr.sliceParameter) := by rw [neg_div]
  have e3 : 2 * Fr.sliceParameter / (-u₂) * u₂ = -(2 * Fr.sliceParameter) := by field_simp
  rw [e1, e2, e3]

theorem exists_lowerSliceEmbedding_lowerSliceCoord_eq_flow {x : M} (hsrc : S.levelProjection Fr.lowerWorkingLevel x ∈ Fr.lowerChart.chart.source)
    (hu : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x))).2.1 ∈ Icc (Fr.sliceParameter / 2) (2 * Fr.sliceParameter))
    (hy : ‖((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x))).1‖ ≤ Fr.sliceParameter / 2)
    (hz : ‖((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x))).2.2‖ ≤ Fr.sliceParameter / 2) :
    ∃ s, Fr.lowerSliceEmbedding (Fr.lowerSliceCoord x) = S.cutoffFlow s x := by
  have hε := Fr.sliceParameter_pos
  have h3 := Fr.three_mul_sliceParameter_le_radius
  obtain ⟨⟨y₁, u₁, z₁⟩, hw⟩ := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).surjective (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x))
  rw [← hw, ContinuousLinearEquiv.symm_apply_apply] at hu hy hz
  change u₁ ∈ Icc (Fr.sliceParameter / 2) (2 * Fr.sliceParameter) at hu
  change ‖y₁‖ ≤ Fr.sliceParameter / 2 at hy
  change ‖z₁‖ ≤ Fr.sliceParameter / 2 at hz
  have hu₁ : 0 < u₁ := by linarith [hu.1]
  set ρ : ℝ := 2 * Fr.sliceParameter / u₁ with hρ
  have hρpos : 0 < ρ := div_pos Fr.two_mul_sliceParameter_pos hu₁
  have hρle : ρ ≤ 4 := by rw [hρ, div_le_iff₀ hu₁]; linarith [hu.1]
  set s₀ : ℝ := Real.log ρ with hs₀
  have hes₀ : Real.exp s₀ = ρ := Real.exp_log hρpos
  have hens₀ : Real.exp (-s₀) = u₁ / (2 * Fr.sliceParameter) := by rw [Real.exp_neg, hes₀, hρ, inv_div]
  have hin : ∀ s ∈ Ioo (-Real.log (5 / 4)) (s₀ + Real.log (5 / 4)),
      normalFormFlow lam s (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel x)) ∈ Fr.lowerChart.chart.target := by
    intro s hs
    have h1 : Real.exp s < ρ * (5 / 4) := by
      calc Real.exp s < Real.exp (s₀ + Real.log (5 / 4)) := Real.exp_lt_exp.2 hs.2
        _ = ρ * (5 / 4) := by rw [Real.exp_add, hes₀, Real.exp_log (by norm_num)]
    have h2 : Real.exp (-s) < 5 / 4 := exp_lt_of_lt_log (by norm_num) (by linarith [hs.1])
    rw [← hw, normalFormFlow_tripleConcatEquiv]
    refine Fr.tripleConcatEquiv_mem_lowerChart_target ?_ ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := mul_le_mul h2.le hy (norm_nonneg _) (by norm_num)
      linarith
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hu₁]
      have : Real.exp s * u₁ ≤ ρ * (5 / 4) * u₁ := mul_le_mul_of_nonneg_right h1.le hu₁.le
      have h' : ρ * (5 / 4) * u₁ = (5 / 4) * (2 * Fr.sliceParameter) := by rw [hρ]; field_simp
      linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : Real.exp s * ‖z₁‖ ≤ (4 * (5 / 4)) * (Fr.sliceParameter / 2) :=
        mul_le_mul (h1.le.trans (by nlinarith)) hz (norm_nonneg _) (by norm_num)
      linarith
  have hρ1 : (1 : ℝ) ≤ ρ := (one_le_div hu₁).2 (by linarith [hu.2])
  have hθ := Fr.lowerChart.flow_eq_symm_normalFormFlow hsrc (t₁ := -Real.log (5 / 4)) (t₂ := s₀ + Real.log (5 / 4))
    ⟨by linarith [log_five_div_four_pos], by linarith [log_five_div_four_pos, Real.log_nonneg hρ1]⟩
    hin (s := s₀) ⟨by linarith [log_five_div_four_pos, Real.log_nonneg hρ1], by linarith [log_five_div_four_pos]⟩
  refine ⟨s₀ + S.crossingTime Fr.lowerWorkingLevel x, ?_⟩
  rw [S.cutoffFlow_add]
  change Fr.lowerSliceEmbedding (Fr.lowerSliceCoord x) = S.cutoffFlow s₀ (S.levelProjection Fr.lowerWorkingLevel x)
  rw [hθ, lowerSliceCoord_eq, ← hw, lowerSliceCrossing_tripleConcatEquiv, lowerSliceEmbedding_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp, normalFormFlow_tripleConcatEquiv, hens₀, hes₀, hρ]
  have e3 : 2 * Fr.sliceParameter / u₁ * u₁ = 2 * Fr.sliceParameter := by field_simp
  rw [e3]

def lowerToUpperTransition (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := Fr.upperSliceCoord (Fr.lowerSliceEmbedding v)

def upperToLowerTransition (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := Fr.lowerSliceCoord (Fr.upperSliceEmbedding v)

lemma lowerToUpperTransition_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : Fr.lowerToUpperTransition v = Fr.upperSliceCoord (Fr.lowerSliceEmbedding v) := rfl
lemma upperToLowerTransition_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : Fr.upperToLowerTransition v = Fr.lowerSliceCoord (Fr.upperSliceEmbedding v) := rfl

@[simp] lemma lowerToUpperTransition_zero : Fr.lowerToUpperTransition 0 = 0 := by rw [lowerToUpperTransition_def, lowerSliceEmbedding_zero, upperSliceCoord_lowerSliceAxisPoint]
@[simp] lemma upperToLowerTransition_zero : Fr.upperToLowerTransition 0 = 0 := by rw [upperToLowerTransition_def, upperSliceEmbedding_zero, lowerSliceCoord_upperSliceAxisPoint]

def upperChartCoordsOfLowerSlice (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : (Fin lam → ℝ) × ℝ × (Fin k → ℝ) :=
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v)))

def lowerChartCoordsOfUpperSlice (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : (Fin lam → ℝ) × ℝ × (Fin k → ℝ) :=
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v)))

lemma upperChartCoordsOfLowerSlice_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.upperChartCoordsOfLowerSlice v = (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v))) := rfl
lemma lowerChartCoordsOfUpperSlice_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.lowerChartCoordsOfUpperSlice v = (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v))) := rfl

lemma upperChartCoordsOfLowerSlice_zero : Fr.upperChartCoordsOfLowerSlice 0 = (0, -Fr.sliceParameter, 0) := by
  rw [upperChartCoordsOfLowerSlice_def, lowerSliceEmbedding_zero, Fr.levelProjection_lowerSliceAxisPoint, Fr.upperChart_upperLevelAxisPoint, ContinuousLinearEquiv.symm_apply_apply]

lemma lowerChartCoordsOfUpperSlice_zero : Fr.lowerChartCoordsOfUpperSlice 0 = (0, Fr.sliceParameter, 0) := by
  rw [lowerChartCoordsOfUpperSlice_def, upperSliceEmbedding_zero, Fr.levelProjection_upperSliceAxisPoint, Fr.lowerChart_lowerLevelAxisPoint, ContinuousLinearEquiv.symm_apply_apply]

lemma sliceParameter_div_three_lt_radius : Fr.sliceParameter / 3 < Fr.radius := by linarith [Fr.sliceParameter_pos, Fr.three_mul_sliceParameter_le_radius]

lemma norm_zero_lt_radius : ‖(0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))‖ < Fr.radius := by
  rw [norm_zero]; exact Fr.radius_pos

lemma continuousAt_levelProjection_lowerSliceEmbedding :
    ContinuousAt (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) => S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v)) 0 :=
  ContinuousAt.comp_of_eq (Fr.regularInteriorLevel_upperWorkingLevel.contMDiffAt_levelProjection Fr.lowerSliceAxisPoint_mem_orbitsMeetingLevel).continuousAt
    (Fr.continuousAt_lowerSliceEmbedding Fr.norm_zero_lt_radius) Fr.lowerSliceEmbedding_zero

lemma continuousAt_levelProjection_upperSliceEmbedding :
    ContinuousAt (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) => S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v)) 0 :=
  ContinuousAt.comp_of_eq (Fr.regularInteriorLevel_lowerWorkingLevel.contMDiffAt_levelProjection Fr.upperSliceAxisPoint_mem_orbitsMeetingLevel).continuousAt
    (Fr.continuousAt_upperSliceEmbedding Fr.norm_zero_lt_radius) Fr.upperSliceEmbedding_zero

lemma levelProjection_lowerSliceEmbedding_zero : S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding 0) = Fr.upperLevelAxisPoint := by rw [lowerSliceEmbedding_zero, Fr.levelProjection_lowerSliceAxisPoint]
lemma levelProjection_upperSliceEmbedding_zero : S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding 0) = Fr.lowerLevelAxisPoint := by rw [upperSliceEmbedding_zero, Fr.levelProjection_upperSliceAxisPoint]

lemma continuousAt_upperChartCoordsOfLowerSlice : ContinuousAt Fr.upperChartCoordsOfLowerSlice 0 :=
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm.continuous.continuousAt.comp
    (ContinuousAt.comp_of_eq (Fr.upperChart.contMDiffAt Fr.upperLevelAxisPoint_mem_upperChart_source).continuousAt Fr.continuousAt_levelProjection_lowerSliceEmbedding
      Fr.levelProjection_lowerSliceEmbedding_zero)

lemma continuousAt_lowerChartCoordsOfUpperSlice : ContinuousAt Fr.lowerChartCoordsOfUpperSlice 0 :=
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm.continuous.continuousAt.comp
    (ContinuousAt.comp_of_eq (Fr.lowerChart.contMDiffAt Fr.lowerLevelAxisPoint_mem_lowerChart_source).continuousAt Fr.continuousAt_levelProjection_upperSliceEmbedding
      Fr.levelProjection_upperSliceEmbedding_zero)

theorem eventually_lowerSlice_mem_upperChart_source : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
    ‖v‖ < Fr.sliceParameter / 3 ∧ Fr.lowerSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel ∧
    S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) ∈ Fr.upperChart.chart.source ∧ (Fr.upperChartCoordsOfLowerSlice v).2.1 ∈ Ioo (-(3 * Fr.sliceParameter / 2)) (-(Fr.sliceParameter / 2)) ∧
    ‖(Fr.upperChartCoordsOfLowerSlice v).1‖ < Fr.sliceParameter / 2 ∧ ‖(Fr.upperChartCoordsOfLowerSlice v).2.2‖ < Fr.sliceParameter / 2 := by
  have hε := Fr.sliceParameter_pos
  have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), ‖v‖ < Fr.sliceParameter / 3 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))
      (show 0 < Fr.sliceParameter / 3 by positivity)] with v hv
    rwa [mem_ball_zero_iff] at hv
  have h2 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), Fr.lowerSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel :=
    (Fr.continuousAt_lowerSliceEmbedding Fr.norm_zero_lt_radius).preimage_mem_nhds
      (by rw [lowerSliceEmbedding_zero]; exact Fr.regularInteriorLevel_upperWorkingLevel.isOpen_orbitsMeetingLevel.mem_nhds Fr.lowerSliceAxisPoint_mem_orbitsMeetingLevel)
  have h3 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
      S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v) ∈ Fr.upperChart.chart.source :=
    Fr.continuousAt_levelProjection_lowerSliceEmbedding.preimage_mem_nhds
      (by rw [levelProjection_lowerSliceEmbedding_zero]; exact Fr.upperChart.chart.open_source.mem_nhds Fr.upperLevelAxisPoint_mem_upperChart_source)
  have hO : IsOpen {w : (Fin lam → ℝ) × ℝ × (Fin k → ℝ) | w.2.1 ∈ Ioo (-(3 * Fr.sliceParameter / 2)) (-(Fr.sliceParameter / 2)) ∧
      ‖w.1‖ < Fr.sliceParameter / 2 ∧ ‖w.2.2‖ < Fr.sliceParameter / 2} :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_Iio.preimage (continuous_norm.comp continuous_fst)).inter
        (isOpen_Iio.preimage (continuous_norm.comp (continuous_snd.comp continuous_snd))))
  have h4 := Fr.continuousAt_upperChartCoordsOfLowerSlice.preimage_mem_nhds (hO.mem_nhds (by
    rw [Fr.upperChartCoordsOfLowerSlice_zero]
    exact ⟨⟨by linarith, by linarith⟩, by simp [hε], by simp [hε]⟩))
  filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
  exact ⟨hv1, hv2, hv3, hv4.1, hv4.2.1, hv4.2.2⟩

theorem eventually_upperSlice_mem_lowerChart_source : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
    ‖v‖ < Fr.sliceParameter / 3 ∧ Fr.upperSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel ∧
    S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v) ∈ Fr.lowerChart.chart.source ∧ (Fr.lowerChartCoordsOfUpperSlice v).2.1 ∈ Ioo (Fr.sliceParameter / 2) (3 * Fr.sliceParameter / 2) ∧
    ‖(Fr.lowerChartCoordsOfUpperSlice v).1‖ < Fr.sliceParameter / 2 ∧ ‖(Fr.lowerChartCoordsOfUpperSlice v).2.2‖ < Fr.sliceParameter / 2 := by
  have hε := Fr.sliceParameter_pos
  have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), ‖v‖ < Fr.sliceParameter / 3 := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))
      (show 0 < Fr.sliceParameter / 3 by positivity)] with v hv
    rwa [mem_ball_zero_iff] at hv
  have h2 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), Fr.upperSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel :=
    (Fr.continuousAt_upperSliceEmbedding Fr.norm_zero_lt_radius).preimage_mem_nhds
      (by rw [upperSliceEmbedding_zero]; exact Fr.regularInteriorLevel_lowerWorkingLevel.isOpen_orbitsMeetingLevel.mem_nhds Fr.upperSliceAxisPoint_mem_orbitsMeetingLevel)
  have h3 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
      S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v) ∈ Fr.lowerChart.chart.source :=
    Fr.continuousAt_levelProjection_upperSliceEmbedding.preimage_mem_nhds
      (by rw [levelProjection_upperSliceEmbedding_zero]; exact Fr.lowerChart.chart.open_source.mem_nhds Fr.lowerLevelAxisPoint_mem_lowerChart_source)
  have hO : IsOpen {w : (Fin lam → ℝ) × ℝ × (Fin k → ℝ) | w.2.1 ∈ Ioo (Fr.sliceParameter / 2) (3 * Fr.sliceParameter / 2) ∧
      ‖w.1‖ < Fr.sliceParameter / 2 ∧ ‖w.2.2‖ < Fr.sliceParameter / 2} :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_Iio.preimage (continuous_norm.comp continuous_fst)).inter
        (isOpen_Iio.preimage (continuous_norm.comp (continuous_snd.comp continuous_snd))))
  have h4 := Fr.continuousAt_lowerChartCoordsOfUpperSlice.preimage_mem_nhds (hO.mem_nhds (by
    rw [Fr.lowerChartCoordsOfUpperSlice_zero]
    exact ⟨⟨by linarith, by linarith⟩, by simp [hε], by simp [hε]⟩))
  filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
  exact ⟨hv1, hv2, hv3, hv4.1, hv4.2.1, hv4.2.2⟩

theorem eventually_upperToLowerTransition_lowerToUpperTransition :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), Fr.upperToLowerTransition (Fr.lowerToUpperTransition v) = v := by
  filter_upwards [Fr.eventually_lowerSlice_mem_upperChart_source] with v ⟨hv, _hSat, hsrc, hu, hy, hz⟩
  rw [upperChartCoordsOfLowerSlice_def] at hu hy hz
  obtain ⟨s, hs⟩ := Fr.exists_upperSliceEmbedding_upperSliceCoord_eq_flow hsrc ⟨by linarith [hu.1, Fr.sliceParameter_pos], hu.2.le⟩ hy.le hz.le
  rw [upperToLowerTransition_def, lowerToUpperTransition_def, hs, Fr.lowerSliceCoord_flow (Fr.lowerSliceEmbedding_mem_orbitsMeetingFirstLevel hv.le), (Fr.lowerSliceCoord_lowerSliceEmbedding hv.le).2.2]

theorem eventually_lowerToUpperTransition_upperToLowerTransition :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), Fr.lowerToUpperTransition (Fr.upperToLowerTransition v) = v := by
  filter_upwards [Fr.eventually_upperSlice_mem_lowerChart_source] with v ⟨hv, _hSat, hsrc, hu, hy, hz⟩
  rw [lowerChartCoordsOfUpperSlice_def] at hu hy hz
  obtain ⟨s, hs⟩ := Fr.exists_lowerSliceEmbedding_lowerSliceCoord_eq_flow hsrc ⟨hu.1.le, by linarith [hu.2, Fr.sliceParameter_pos]⟩ hy.le hz.le
  rw [lowerToUpperTransition_def, upperToLowerTransition_def, hs, Fr.upperSliceCoord_flow (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hv.le), (Fr.upperSliceCoord_upperSliceEmbedding hv.le).2.2]

theorem eventually_contDiffAt_lowerToUpperTransition :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), ContDiffAt ℝ ∞ Fr.lowerToUpperTransition v := by
  filter_upwards [Fr.eventually_lowerSlice_mem_upperChart_source] with v ⟨hv, hSat, hsrc, hu, _hy, _hz⟩
  have hu' : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel (Fr.lowerSliceEmbedding v)))).2.1 ≠ 0 := by
    change (Fr.upperChartCoordsOfLowerSlice v).2.1 ≠ 0; linarith [hu.2, Fr.sliceParameter_pos]
  exact ((Fr.contMDiffAt_upperSliceCoord hSat hsrc hu').comp v (Fr.contMDiffAt_lowerSliceEmbedding (hv.trans Fr.sliceParameter_div_three_lt_radius))).contDiffAt

theorem eventually_contDiffAt_upperToLowerTransition :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)), ContDiffAt ℝ ∞ Fr.upperToLowerTransition v := by
  filter_upwards [Fr.eventually_upperSlice_mem_lowerChart_source] with v ⟨hv, hSat, hsrc, hu, _hy, _hz⟩
  have hu' : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.lowerChart.chart (S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v)))).2.1 ≠ 0 := by
    change (Fr.lowerChartCoordsOfUpperSlice v).2.1 ≠ 0; linarith [hu.1, Fr.sliceParameter_pos]
  exact ((Fr.contMDiffAt_lowerSliceCoord hSat hsrc hu').comp v (Fr.contMDiffAt_upperSliceEmbedding (hv.trans Fr.sliceParameter_div_three_lt_radius))).contDiffAt

lemma contDiffAt_lowerToUpperTransition_zero : ContDiffAt ℝ ∞ Fr.lowerToUpperTransition 0 := Fr.eventually_contDiffAt_lowerToUpperTransition.self_of_nhds
lemma contDiffAt_upperToLowerTransition_zero : ContDiffAt ℝ ∞ Fr.upperToLowerTransition 0 := Fr.eventually_contDiffAt_upperToLowerTransition.self_of_nhds

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
