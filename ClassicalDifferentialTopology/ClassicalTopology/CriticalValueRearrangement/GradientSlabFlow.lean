import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormGradientField
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.FlowDiffeomorphism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.MonotoneConvergence

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure GradientSlabData where
  heightFunction : M → ℝ
  vectorField : (x : M) → TangentSpace I x
  lower : ℝ
  upper : ℝ
  margin : ℝ
  contMDiff_heightFunction : ContMDiff I 𝓘(ℝ, ℝ) ∞ heightFunction
  contMDiff_vectorField : ContMDiff I I.tangent ∞ (fun x => (⟨x, vectorField x⟩ : TangentBundle I M))
  isGradientLike : IsGradientAdaptedField I heightFunction vectorField
  margin_pos : 0 < margin
  lower_add_two_mul_margin_lt_upper_sub : lower + 2 * margin < upper - 2 * margin
  isCompact_preimage_Icc : IsCompact (heightFunction ⁻¹' Icc lower upper)

namespace GradientSlabData

variable {I M} (S : GradientSlabData I M)

lemma mdifferentiable_heightFunction : MDifferentiable I 𝓘(ℝ, ℝ) S.heightFunction := S.contMDiff_heightFunction.mdifferentiable (by simp)

def cutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (S.lower + S.margin)) / S.margin) * Real.smoothTransition ((S.upper - S.margin - t) / S.margin)

lemma cutoff_nonneg (t : ℝ) : 0 ≤ S.cutoff t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cutoff_eq_zero_of_le {t : ℝ} (ht : t ≤ S.lower + S.margin) : S.cutoff t = 0 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) S.margin_pos.le

lemma cutoff_eq_zero_of_ge {t : ℝ} (ht : S.upper - S.margin ≤ t) : S.cutoff t = 0 := by
  rw [cutoff, mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) S.margin_pos.le

lemma cutoff_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Ioo (S.lower + S.margin) (S.upper - S.margin)) : S.cutoff t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h
  · exact S.cutoff_eq_zero_of_le h
  · exact S.cutoff_eq_zero_of_ge h

lemma cutoff_pos {t : ℝ} (ht : t ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) : 0 < S.cutoff t :=
  mul_pos (Real.smoothTransition.pos_of_pos (div_pos (by linarith [ht.1]) S.margin_pos))
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith [ht.2]) S.margin_pos))

lemma cutoff_eq_one {t : ℝ} (ht : t ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) : S.cutoff t = 1 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ S.margin_pos]; linarith [ht.2]
  · rw [le_div_iff₀ S.margin_pos]; linarith [ht.1]

lemma contDiff_cutoff : ContDiff ℝ ∞ S.cutoff :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

def cutoffField : (x : M) → TangentSpace I x := fun x => S.cutoff (S.heightFunction x) • S.vectorField x

lemma cutoffField_apply (x : M) : S.cutoffField x = S.cutoff (S.heightFunction x) • S.vectorField x := rfl

lemma contMDiff_cutoffField : ContMDiff I I.tangent ∞ (fun x => (⟨x, S.cutoffField x⟩ : TangentBundle I M)) :=
  (S.contDiff_cutoff.comp_contMDiff S.contMDiff_heightFunction).smul_section S.contMDiff_vectorField

lemma contMDiff_cutoffField_one : ContMDiff I I.tangent 1 (fun x => (⟨x, S.cutoffField x⟩ : TangentBundle I M)) :=
  S.contMDiff_cutoffField.of_le (by norm_cast)

lemma cutoffField_eq_zero_of_not_mem_window {x : M} (hx : S.heightFunction x ∉ Ioo (S.lower + S.margin) (S.upper - S.margin)) : S.cutoffField x = 0 := by
  rw [cutoffField_apply, S.cutoff_eq_zero_of_not_mem hx, zero_smul]

lemma cutoffField_eq_zero_of_isCriticalPoint {x : M} (hx : IsCriticalPoint I S.heightFunction x) : S.cutoffField x = 0 := by
  rw [cutoffField_apply, S.isGradientLike.eq_zero_of_isCriticalPoint hx, smul_zero]

lemma cutoffField_eq_zero_of_not_mem_slab {x : M} (hx : x ∉ S.heightFunction ⁻¹' Icc S.lower S.upper) : S.cutoffField x = 0 := by
  refine S.cutoffField_eq_zero_of_not_mem_window fun h => hx ?_
  exact ⟨by linarith [h.1, S.margin_pos], by linarith [h.2, S.margin_pos]⟩

def derivAlongCutoffField (x : M) : ℝ := tangentDeriv I S.heightFunction x (S.cutoffField x)

lemma derivAlongCutoffField_eq (x : M) : S.derivAlongCutoffField x = S.cutoff (S.heightFunction x) * tangentDeriv I S.heightFunction x (S.vectorField x) := by
  rw [derivAlongCutoffField, cutoffField_apply, directionalDeriv_smul]

lemma derivAlongCutoffField_nonneg (x : M) : 0 ≤ S.derivAlongCutoffField x := by
  rw [derivAlongCutoffField_eq]; exact mul_nonneg (S.cutoff_nonneg _) (S.isGradientLike.directionalDeriv_nonneg x)

lemma derivAlongCutoffField_pos {x : M} (hx : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) (hreg : ¬ IsCriticalPoint I S.heightFunction x) :
    0 < S.derivAlongCutoffField x := by
  rw [derivAlongCutoffField_eq]; exact mul_pos (S.cutoff_pos hx) (S.isGradientLike.directionalDeriv_pos x hreg)

lemma contMDiff_derivAlongCutoffField : ContMDiff I 𝓘(ℝ, ℝ) ∞ S.derivAlongCutoffField := by
  have h := ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    (S.contMDiff_heightFunction.contMDiff_tangentMap le_rfl)).comp S.contMDiff_cutoffField
  exact h

lemma continuous_derivAlongCutoffField : Continuous S.derivAlongCutoffField := S.contMDiff_derivAlongCutoffField.continuous

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

lemma exists_isMIntegralCurve_cutoffField : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ S.cutoffField :=
  exists_isMIntegralCurve_of_isCompact_support S.contMDiff_cutoffField_one S.isCompact_preimage_Icc
    fun _ hx => S.cutoffField_eq_zero_of_not_mem_slab hx

def cutoffFlow (t : ℝ) (x : M) : M := flow S.exists_isMIntegralCurve_cutoffField t x

@[simp] lemma cutoffFlow_zero (x : M) : S.cutoffFlow 0 x = x := flow_zero x

lemma cutoffFlow_add (s t : ℝ) (x : M) : S.cutoffFlow (s + t) x = S.cutoffFlow s (S.cutoffFlow t x) := flow_add S.contMDiff_cutoffField_one s t x

lemma flow_neg_flow (t : ℝ) (x : M) : S.cutoffFlow (-t) (S.cutoffFlow t x) = x := by rw [← cutoffFlow_add, neg_add_cancel, cutoffFlow_zero]

lemma isMIntegralCurve_cutoffFlow (x : M) : IsMIntegralCurve (fun t => S.cutoffFlow t x) S.cutoffField := isMIntegralCurve_flow x

lemma contMDiff_uncurry_flow : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => S.cutoffFlow p.1 p.2) :=
  contMDiff_flow_uncurry S.contMDiff_cutoffField (by norm_cast)

lemma contMDiff_cutoffFlow (t : ℝ) : ContMDiff I I ∞ (S.cutoffFlow t) :=
  contMDiff_flow S.contMDiff_cutoffField (by norm_cast) t

lemma continuous_uncurry_flow : Continuous (fun p : ℝ × M => S.cutoffFlow p.1 p.2) := S.contMDiff_uncurry_flow.continuous

lemma continuous_flow (t : ℝ) : Continuous (S.cutoffFlow t) := (S.contMDiff_cutoffFlow t).continuous

lemma continuous_flow_apply (x : M) : Continuous (fun t => S.cutoffFlow t x) := (S.isMIntegralCurve_cutoffFlow x).continuous

lemma flow_eq_self_of_cutoffField_eq_zero {x : M} (hx : S.cutoffField x = 0) (t : ℝ) : S.cutoffFlow t x = x :=
  flow_eq_self_of_eq_zero S.contMDiff_cutoffField_one hx t

lemma flow_eq_self_of_isCriticalPoint {x : M} (hx : IsCriticalPoint I S.heightFunction x) (t : ℝ) : S.cutoffFlow t x = x :=
  S.flow_eq_self_of_cutoffField_eq_zero (S.cutoffField_eq_zero_of_isCriticalPoint hx) t

lemma flow_eq_self_of_not_mem_window {x : M} (hx : S.heightFunction x ∉ Ioo (S.lower + S.margin) (S.upper - S.margin)) (t : ℝ) :
    S.cutoffFlow t x = x :=
  S.flow_eq_self_of_cutoffField_eq_zero (S.cutoffField_eq_zero_of_not_mem_window hx) t

lemma hasDerivAt_heightFunction_flow (x : M) (t : ℝ) :
    HasDerivAt (fun t => S.heightFunction (S.cutoffFlow t x)) (S.derivAlongCutoffField (S.cutoffFlow t x)) t :=
  hasDerivAt_flow S.mdifferentiable_heightFunction x t

lemma continuous_heightFunction_flow (x : M) : Continuous (fun t => S.heightFunction (S.cutoffFlow t x)) :=
  S.contMDiff_heightFunction.continuous.comp (S.continuous_flow_apply x)

lemma monotone_heightFunction_flow (x : M) : Monotone (fun t => S.heightFunction (S.cutoffFlow t x)) :=
  monotone_of_deriv_nonneg (fun t => (S.hasDerivAt_heightFunction_flow x t).differentiableAt) fun t => by
    rw [(S.hasDerivAt_heightFunction_flow x t).deriv]; exact S.derivAlongCutoffField_nonneg _

lemma heightFunction_le_heightFunction_flow {x : M} {t : ℝ} (ht : 0 ≤ t) : S.heightFunction x ≤ S.heightFunction (S.cutoffFlow t x) := by
  simpa using S.monotone_heightFunction_flow x ht

lemma heightFunction_flow_le_heightFunction {x : M} {t : ℝ} (ht : t ≤ 0) : S.heightFunction (S.cutoffFlow t x) ≤ S.heightFunction x := by
  simpa using S.monotone_heightFunction_flow x ht

lemma heightFunction_flow_lt_upper_sub_margin {x : M} (hx : S.heightFunction x < S.upper - S.margin) (t : ℝ) : S.heightFunction (S.cutoffFlow t x) < S.upper - S.margin := by
  by_contra h
  rw [not_lt] at h
  have hmem : S.upper - S.margin ∈ uIcc (S.heightFunction (S.cutoffFlow 0 x)) (S.heightFunction (S.cutoffFlow t x)) := by
    rw [cutoffFlow_zero]; exact Icc_subset_uIcc ⟨hx.le, h⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (S.continuous_heightFunction_flow x).continuousOn hmem
  simp only at hs
  have hfix : ∀ r, S.cutoffFlow r (S.cutoffFlow s x) = S.cutoffFlow s x :=
    S.flow_eq_self_of_not_mem_window (by rw [hs]; exact fun h' => lt_irrefl _ h'.2)
  have : x = S.cutoffFlow s x := calc
    x = S.cutoffFlow (-s) (S.cutoffFlow s x) := (S.flow_neg_flow s x).symm
    _ = S.cutoffFlow s x := hfix (-s)
  rw [← this] at hs
  linarith

lemma lower_add_margin_lt_heightFunction_flow {x : M} (hx : S.lower + S.margin < S.heightFunction x) (t : ℝ) : S.lower + S.margin < S.heightFunction (S.cutoffFlow t x) := by
  by_contra h
  rw [not_lt] at h
  have hmem : S.lower + S.margin ∈ uIcc (S.heightFunction (S.cutoffFlow 0 x)) (S.heightFunction (S.cutoffFlow t x)) := by
    rw [cutoffFlow_zero]; exact Icc_subset_uIcc' ⟨h, hx.le⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (S.continuous_heightFunction_flow x).continuousOn hmem
  simp only at hs
  have hfix : ∀ r, S.cutoffFlow r (S.cutoffFlow s x) = S.cutoffFlow s x :=
    S.flow_eq_self_of_not_mem_window (by rw [hs]; exact fun h' => lt_irrefl _ h'.1)
  have : x = S.cutoffFlow s x := calc
    x = S.cutoffFlow (-s) (S.cutoffFlow s x) := (S.flow_neg_flow s x).symm
    _ = S.cutoffFlow s x := hfix (-s)
  rw [← this] at hs
  linarith

lemma heightFunction_flow_mem_window {x : M} (hx : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) (t : ℝ) :
    S.heightFunction (S.cutoffFlow t x) ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨S.lower_add_margin_lt_heightFunction_flow hx.1 t, S.heightFunction_flow_lt_upper_sub_margin hx.2 t⟩

lemma bddAbove_range_heightFunction_flow (x : M) : BddAbove (range fun t => S.heightFunction (S.cutoffFlow t x)) := by
  by_cases hx : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
  · exact ⟨S.upper - S.margin, by rintro _ ⟨t, rfl⟩; exact (S.heightFunction_flow_lt_upper_sub_margin hx.2 t).le⟩
  · exact ⟨S.heightFunction x, by rintro _ ⟨t, rfl⟩; simp only [S.flow_eq_self_of_not_mem_window hx]; exact le_rfl⟩

lemma bddBelow_range_heightFunction_flow (x : M) : BddBelow (range fun t => S.heightFunction (S.cutoffFlow t x)) := by
  by_cases hx : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
  · exact ⟨S.lower + S.margin, by rintro _ ⟨t, rfl⟩; exact (S.lower_add_margin_lt_heightFunction_flow hx.1 t).le⟩
  · exact ⟨S.heightFunction x, by rintro _ ⟨t, rfl⟩; simp only [S.flow_eq_self_of_not_mem_window hx]; exact le_rfl⟩

def forwardLimit (x : M) : ℝ := ⨆ t : ℝ, S.heightFunction (S.cutoffFlow t x)

def backwardLimit (x : M) : ℝ := ⨅ t : ℝ, S.heightFunction (S.cutoffFlow t x)

lemma tendsto_heightFunction_flow_atTop (x : M) : Tendsto (fun t => S.heightFunction (S.cutoffFlow t x)) atTop (𝓝 (S.forwardLimit x)) :=
  tendsto_atTop_ciSup (S.monotone_heightFunction_flow x) (S.bddAbove_range_heightFunction_flow x)

lemma tendsto_heightFunction_flow_backwardLimit (x : M) : Tendsto (fun t => S.heightFunction (S.cutoffFlow t x)) atBot (𝓝 (S.backwardLimit x)) :=
  tendsto_atBot_ciInf (S.monotone_heightFunction_flow x) (S.bddBelow_range_heightFunction_flow x)

lemma heightFunction_flow_le_forwardLimit (x : M) (t : ℝ) : S.heightFunction (S.cutoffFlow t x) ≤ S.forwardLimit x := le_ciSup (S.bddAbove_range_heightFunction_flow x) t

lemma backwardLimit_le_heightFunction_flow (x : M) (t : ℝ) : S.backwardLimit x ≤ S.heightFunction (S.cutoffFlow t x) := ciInf_le (S.bddBelow_range_heightFunction_flow x) t

lemma heightFunction_le_forwardLimit (x : M) : S.heightFunction x ≤ S.forwardLimit x := by simpa using S.heightFunction_flow_le_forwardLimit x 0

lemma backwardLimit_le_heightFunction (x : M) : S.backwardLimit x ≤ S.heightFunction x := by simpa using S.backwardLimit_le_heightFunction_flow x 0

lemma forwardLimit_le_of_forall_le {x : M} {b : ℝ} (h : ∀ t, S.heightFunction (S.cutoffFlow t x) ≤ b) : S.forwardLimit x ≤ b := ciSup_le h

lemma le_backwardLimit_of_forall_le {x : M} {b : ℝ} (h : ∀ t, b ≤ S.heightFunction (S.cutoffFlow t x)) : b ≤ S.backwardLimit x := le_ciInf h

lemma forwardLimit_le_upper_sub_margin {x : M} (hx : S.heightFunction x < S.upper - S.margin) : S.forwardLimit x ≤ S.upper - S.margin :=
  S.forwardLimit_le_of_forall_le fun t => (S.heightFunction_flow_lt_upper_sub_margin hx t).le

lemma lower_add_margin_le_backwardLimit_of_lt {x : M} (hx : S.lower + S.margin < S.heightFunction x) : S.lower + S.margin ≤ S.backwardLimit x :=
  S.le_backwardLimit_of_forall_le fun t => (S.lower_add_margin_lt_heightFunction_flow hx t).le

lemma backwardLimit_flow (s : ℝ) (x : M) : S.backwardLimit (S.cutoffFlow s x) = S.backwardLimit x := by
  refine tendsto_nhds_unique ?_ (S.tendsto_heightFunction_flow_backwardLimit x)
  have h := (S.tendsto_heightFunction_flow_backwardLimit (S.cutoffFlow s x)).comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)
  refine h.congr fun t => ?_
  simp only [comp_apply, id_eq, ← cutoffFlow_add]; congr 2; ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma exists_pos_le_derivAlongCutoffField {ℓ : ℝ} (hℓ : ℓ ∈ Ioo (S.lower + S.margin) (S.upper - S.margin))
    (hreg : ∀ z, S.heightFunction z = ℓ → ¬ IsCriticalPoint I S.heightFunction z) :
    ∃ ε > 0, ∃ m > 0, ∀ z, S.heightFunction z ∈ Icc (ℓ - ε) (ℓ + ε) → m ≤ S.derivAlongCutoffField z := by
  set K : Set M := S.heightFunction ⁻¹' Icc S.lower S.upper
  have hℓab : Icc (ℓ - S.margin) (ℓ + S.margin) ⊆ Icc S.lower S.upper := Icc_subset_Icc (by linarith [hℓ.1]) (by linarith [hℓ.2])
  have hLc : IsCompact (S.heightFunction ⁻¹' {ℓ}) :=
    S.isCompact_preimage_Icc.of_isClosed_subset (isClosed_singleton.preimage S.contMDiff_heightFunction.continuous)
      (preimage_mono (by rw [singleton_subset_iff]; exact hℓab ⟨by linarith [S.margin_pos], by linarith [S.margin_pos]⟩))
  have hpos : ∀ z ∈ S.heightFunction ⁻¹' {ℓ}, 0 < S.derivAlongCutoffField z := fun z hz => S.derivAlongCutoffField_pos (by rw [show S.heightFunction z = ℓ from hz]; exact hℓ) (hreg z hz)
  obtain ⟨m, hm, hmL⟩ : ∃ m > 0, ∀ z ∈ S.heightFunction ⁻¹' {ℓ}, 2 * m ≤ S.derivAlongCutoffField z := by
    rcases (S.heightFunction ⁻¹' {ℓ}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hLc.exists_isMinOn h S.continuous_derivAlongCutoffField.continuousOn
      exact ⟨S.derivAlongCutoffField z₀ / 2, by linarith [hpos z₀ hz₀], fun z hz => by linarith [(isMinOn_iff.1 hmin) z hz]⟩
  set U : Set M := {z | m < S.derivAlongCutoffField z}
  have hU : IsOpen U := isOpen_lt continuous_const S.continuous_derivAlongCutoffField
  have hLU : S.heightFunction ⁻¹' {ℓ} ⊆ U := fun z hz => lt_of_lt_of_le (by linarith) (hmL z hz)
  have hKU : IsCompact (K \ U) := S.isCompact_preimage_Icc.diff hU
  obtain ⟨ε₀, hε₀, hfar⟩ : ∃ ε₀ > 0, ∀ z ∈ K \ U, ε₀ ≤ |S.heightFunction z - ℓ| := by
    rcases (K \ U).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hc : ContinuousOn (fun z => |S.heightFunction z - ℓ|) (K \ U) :=
        ((S.contMDiff_heightFunction.continuous.sub continuous_const).abs).continuousOn
      obtain ⟨z₀, hz₀, hmin⟩ := hKU.exists_isMinOn h hc
      have hz₀pos : 0 < |S.heightFunction z₀ - ℓ| := by
        rw [abs_pos, sub_ne_zero]
        exact fun e => hz₀.2 (hLU e)
      exact ⟨|S.heightFunction z₀ - ℓ|, hz₀pos, fun z hz => (isMinOn_iff.1 hmin) z hz⟩
  refine ⟨min (ε₀ / 2) S.margin, lt_min (by linarith) S.margin_pos, m, hm, fun z hz => ?_⟩
  have hzK : z ∈ K := hℓab ⟨hz.1.trans' (by linarith [min_le_right (ε₀ / 2) S.margin]),
    hz.2.trans (by linarith [min_le_right (ε₀ / 2) S.margin])⟩
  by_contra hzm
  have hzU : z ∉ U := fun h => hzm h.le
  have := hfar z ⟨hzK, hzU⟩
  have h1 : |S.heightFunction z - ℓ| ≤ ε₀ / 2 := by
    rw [abs_le]; constructor <;> linarith [hz.1, hz.2, min_le_left (ε₀ / 2) S.margin]
  linarith

theorem exists_isCriticalPoint_of_forwardLimit_mem {x : M} (hω : S.forwardLimit x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    ∃ z, IsCriticalPoint I S.heightFunction z ∧ S.heightFunction z = S.forwardLimit x := by
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, m, hm, hspeed⟩ := S.exists_pos_le_derivAlongCutoffField hω fun z hz hc => hne z hc hz
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, S.forwardLimit x - ε < S.heightFunction (S.cutoffFlow t₀ x) := by
    have := (S.tendsto_heightFunction_flow_atTop x).eventually (Ioi_mem_nhds (show S.forwardLimit x - ε < S.forwardLimit x by linarith))
    exact this.exists
  have hderiv : ∀ t, t₀ ≤ t → m ≤ S.derivAlongCutoffField (S.cutoffFlow t x) := fun t ht =>
    hspeed _ ⟨by linarith [S.monotone_heightFunction_flow x ht], by linarith [S.heightFunction_flow_le_forwardLimit x t]⟩
  have hgrow : ∀ t, t₀ ≤ t → S.heightFunction (S.cutoffFlow t₀ x) + m * (t - t₀) ≤ S.heightFunction (S.cutoffFlow t x) := by
    intro t ht
    have hd : ∀ s, HasDerivAt (fun s => S.heightFunction (S.cutoffFlow s x) - m * s) (S.derivAlongCutoffField (S.cutoffFlow s x) - m * 1) s :=
      fun s => (S.hasDerivAt_heightFunction_flow x s).sub ((hasDerivAt_id' s).const_mul m)
    have hmono : MonotoneOn (fun s => S.heightFunction (S.cutoffFlow s x) - m * s) (Ici t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Ici t₀)
        (((S.continuous_heightFunction_flow x).sub (continuous_const.mul continuous_id)).continuousOn)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        fun s hs => by
          rw [(hd s).deriv]
          have := hderiv s (le_of_lt (by simpa using hs))
          linarith
    have := hmono (self_mem_Ici) (show t ∈ Ici t₀ from ht) ht
    simp only at this; linarith
  have := hgrow (t₀ + (ε + 1) / m) (by have := div_pos (by linarith : (0:ℝ) < ε + 1) hm; linarith)
  have h2 := S.heightFunction_flow_le_forwardLimit x (t₀ + (ε + 1) / m)
  have h3 : m * (t₀ + (ε + 1) / m - t₀) = ε + 1 := by field_simp; ring
  linarith [S.heightFunction_flow_le_forwardLimit x t₀]

theorem exists_isCriticalPoint_of_backwardLimit_mem {x : M} (hα : S.backwardLimit x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    ∃ z, IsCriticalPoint I S.heightFunction z ∧ S.heightFunction z = S.backwardLimit x := by
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, m, hm, hspeed⟩ := S.exists_pos_le_derivAlongCutoffField hα fun z hz hc => hne z hc hz
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, S.heightFunction (S.cutoffFlow t₀ x) < S.backwardLimit x + ε := by
    have := (S.tendsto_heightFunction_flow_backwardLimit x).eventually (Iio_mem_nhds (show S.backwardLimit x < S.backwardLimit x + ε by linarith))
    exact this.exists
  have hderiv : ∀ t, t ≤ t₀ → m ≤ S.derivAlongCutoffField (S.cutoffFlow t x) := fun t ht =>
    hspeed _ ⟨by linarith [S.backwardLimit_le_heightFunction_flow x t], by linarith [S.monotone_heightFunction_flow x ht]⟩
  have hgrow : ∀ t, t ≤ t₀ → S.heightFunction (S.cutoffFlow t x) ≤ S.heightFunction (S.cutoffFlow t₀ x) - m * (t₀ - t) := by
    intro t ht
    have hd : ∀ s, HasDerivAt (fun s => S.heightFunction (S.cutoffFlow s x) - m * s) (S.derivAlongCutoffField (S.cutoffFlow s x) - m * 1) s :=
      fun s => (S.hasDerivAt_heightFunction_flow x s).sub ((hasDerivAt_id' s).const_mul m)
    have hmono : MonotoneOn (fun s => S.heightFunction (S.cutoffFlow s x) - m * s) (Iic t₀) :=
      monotoneOn_of_deriv_nonneg (convex_Iic t₀)
        (((S.continuous_heightFunction_flow x).sub (continuous_const.mul continuous_id)).continuousOn)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        fun s hs => by
          rw [(hd s).deriv]
          have := hderiv s (le_of_lt (by simpa using hs))
          linarith
    have := hmono (show t ∈ Iic t₀ from ht) (self_mem_Iic) ht
    simp only at this; linarith
  have := hgrow (t₀ - (ε + 1) / m) (by have := div_pos (by linarith : (0:ℝ) < ε + 1) hm; linarith)
  have h2 := S.backwardLimit_le_heightFunction_flow x (t₀ - (ε + 1) / m)
  have h3 : m * (t₀ - (t₀ - (ε + 1) / m)) = ε + 1 := by field_simp; ring
  linarith [S.backwardLimit_le_heightFunction_flow x t₀]

theorem exists_isCriticalPoint_or_forwardLimit_eq {x : M} (hx : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    (∃ z, IsCriticalPoint I S.heightFunction z ∧ S.heightFunction z = S.forwardLimit x ∧ S.forwardLimit x < S.upper - S.margin) ∨ S.forwardLimit x = S.upper - S.margin := by
  rcases (S.forwardLimit_le_upper_sub_margin hx.2).lt_or_eq with h | h
  · left
    obtain ⟨z, hz, hzω⟩ := S.exists_isCriticalPoint_of_forwardLimit_mem ⟨hx.1.trans_le (S.heightFunction_le_forwardLimit x), h⟩
    exact ⟨z, hz, hzω, h⟩
  · right; exact h

theorem exists_isCriticalPoint_or_backwardLimit_eq {x : M} (hx : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    (∃ z, IsCriticalPoint I S.heightFunction z ∧ S.heightFunction z = S.backwardLimit x ∧ S.lower + S.margin < S.backwardLimit x) ∨ S.backwardLimit x = S.lower + S.margin := by
  rcases (S.lower_add_margin_le_backwardLimit_of_lt hx.1).lt_or_eq with h | h
  · left
    obtain ⟨z, hz, hzα⟩ := S.exists_isCriticalPoint_of_backwardLimit_mem ⟨h, (S.backwardLimit_le_heightFunction x).trans_lt hx.2⟩
    exact ⟨z, hz, hzα, h⟩
  · right; exact h.symm

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
