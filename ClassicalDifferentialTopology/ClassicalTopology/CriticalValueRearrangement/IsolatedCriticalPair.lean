import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularLevelSets
import Mathlib.Geometry.Manifold.Metrizable

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def NoConnectingTrajectory (ξ : (x : M) → TangentSpace I x) (p q : M) : Prop :=
  ¬ ∃ γ : ℝ → M, IsMIntegralCurve γ ξ ∧ Tendsto γ atBot (𝓝 p) ∧ Tendsto γ atTop (𝓝 q)

namespace GradientSlabData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M}

def levelSetFlowAbove (S : GradientSlabData I M) (b c : ℝ) : Set M := {z | S.heightFunction z = b ∧ ∀ t, c ≤ S.heightFunction (S.cutoffFlow t z)}

def levelSetFlowBelow (S : GradientSlabData I M) (b c : ℝ) : Set M := {z | S.heightFunction z = b ∧ ∀ t, S.heightFunction (S.cutoffFlow t z) ≤ c}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma isClosed_levelSet (S : GradientSlabData I M) (b : ℝ) : IsClosed (S.heightFunction ⁻¹' {b}) :=
  isClosed_singleton.preimage S.contMDiff_heightFunction.continuous

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma isCompact_levelSet (hb : b ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) : IsCompact (S.heightFunction ⁻¹' {b}) :=
  S.isCompact_preimage_Icc.of_isClosed_subset (S.isClosed_levelSet b) (preimage_mono (by
    rw [singleton_subset_iff]; exact ⟨by linarith [hb.1, S.margin_pos], by linarith [hb.2, S.margin_pos]⟩))

lemma isClosed_levelSetFlowAbove (S : GradientSlabData I M) (b c : ℝ) : IsClosed (S.levelSetFlowAbove b c) := by
  have : S.levelSetFlowAbove b c = S.heightFunction ⁻¹' {b} ∩ ⋂ t : ℝ, {z | c ≤ S.heightFunction (S.cutoffFlow t z)} := by
    ext z; simp [levelSetFlowAbove, mem_iInter]
  rw [this]
  exact (S.isClosed_levelSet b).inter (isClosed_iInter fun t =>
    isClosed_le continuous_const (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow t)))

lemma isClosed_levelSetFlowBelow (S : GradientSlabData I M) (b c : ℝ) : IsClosed (S.levelSetFlowBelow b c) := by
  have : S.levelSetFlowBelow b c = S.heightFunction ⁻¹' {b} ∩ ⋂ t : ℝ, {z | S.heightFunction (S.cutoffFlow t z) ≤ c} := by
    ext z; simp [levelSetFlowBelow, mem_iInter]
  rw [this]
  exact (S.isClosed_levelSet b).inter (isClosed_iInter fun t =>
    isClosed_le (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow t)) continuous_const)

lemma le_backwardLimit_of_mem_levelSetFlowAbove {c : ℝ} {z : M} (hz : z ∈ S.levelSetFlowAbove b c) : c ≤ S.backwardLimit z := S.le_backwardLimit_of_forall_le hz.2
lemma forwardLimit_le_of_mem_levelSetFlowBelow {c : ℝ} {z : M} (hz : z ∈ S.levelSetFlowBelow b c) : S.forwardLimit z ≤ c := S.forwardLimit_le_of_forall_le hz.2

lemma derivAlongCutoffField_flow_eq_zero_of_eq {x : M} {t₁ t₂ : ℝ} (h : S.heightFunction (S.cutoffFlow t₁ x) = S.heightFunction (S.cutoffFlow t₂ x))
    {r : ℝ} (hr : r ∈ Ioo t₁ t₂) : S.derivAlongCutoffField (S.cutoffFlow r x) = 0 := by
  have hconst : ∀ t ∈ Icc t₁ t₂, S.heightFunction (S.cutoffFlow t x) = S.heightFunction (S.cutoffFlow t₁ x) := fun t ht =>
    le_antisymm (h ▸ S.monotone_heightFunction_flow x ht.2) (S.monotone_heightFunction_flow x ht.1)
  have hev : (fun t => S.heightFunction (S.cutoffFlow t x)) =ᶠ[𝓝 r] fun _ => S.heightFunction (S.cutoffFlow t₁ x) :=
    eventuallyEq_of_mem (Icc_mem_nhds hr.1 hr.2) hconst
  exact (S.hasDerivAt_heightFunction_flow x r).unique (hev.hasDerivAt_iff.2 (hasDerivAt_const r _))

lemma heightFunction_flow_lt_of_derivAlongCutoffField_pos {y : M} (hy : 0 < S.derivAlongCutoffField y) {s : ℝ} (hs : s < 0) : S.heightFunction (S.cutoffFlow s y) < S.heightFunction y := by
  have hc : ContinuousAt (fun r => S.derivAlongCutoffField (S.cutoffFlow r y)) 0 :=
    (S.continuous_derivAlongCutoffField.comp (S.continuous_flow_apply y)).continuousAt
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < S.derivAlongCutoffField (S.cutoffFlow r y) := hc.eventually (Ioi_mem_nhds (by simpa using hy))
  obtain ⟨r, hr, hr0⟩ : ∃ r, 0 < S.derivAlongCutoffField (S.cutoffFlow r y) ∧ r ∈ Ioo s 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨max (s / 2) (-(ε / 2)), hball ?_, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_lt]
      constructor
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      · exact max_lt (by linarith) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact max_lt (by linarith) (by linarith)
  refine lt_of_le_of_ne (by simpa using S.monotone_heightFunction_flow y hs.le) fun heq => ?_
  have := S.derivAlongCutoffField_flow_eq_zero_of_eq (by simpa using heq) hr0
  exact hr.ne' this

lemma lt_heightFunction_flow_of_derivAlongCutoffField_pos {y : M} (hy : 0 < S.derivAlongCutoffField y) {s : ℝ} (hs : 0 < s) : S.heightFunction y < S.heightFunction (S.cutoffFlow s y) := by
  have hc : ContinuousAt (fun r => S.derivAlongCutoffField (S.cutoffFlow r y)) 0 :=
    (S.continuous_derivAlongCutoffField.comp (S.continuous_flow_apply y)).continuousAt
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < S.derivAlongCutoffField (S.cutoffFlow r y) := hc.eventually (Ioi_mem_nhds (by simpa using hy))
  obtain ⟨r, hr, hr0⟩ : ∃ r, 0 < S.derivAlongCutoffField (S.cutoffFlow r y) ∧ r ∈ Ioo 0 s := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (s / 2) (ε / 2), hball ?_, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_lt]
      constructor
      · exact lt_min (by linarith) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_min (by linarith) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine lt_of_le_of_ne (by simpa using S.monotone_heightFunction_flow y hs.le) fun heq => ?_
  have := S.derivAlongCutoffField_flow_eq_zero_of_eq (by simpa using heq) hr0
  exact hr.ne' this

variable (S) in
structure IsolatedCriticalPair (p q : M) (b : ℝ) : Prop where
  isCriticalPoint_lower : IsCriticalPoint I S.heightFunction p
  isCriticalPoint_upper : IsCriticalPoint I S.heightFunction q
  lower_mem_innerWindow : S.heightFunction p ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)
  upper_mem_innerWindow : S.heightFunction q ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)
  lower_lt_level : S.heightFunction p < b
  level_lt_upper : b < S.heightFunction q
  eq_or_eq_of_isCriticalPoint : ∀ z, IsCriticalPoint I S.heightFunction z → S.heightFunction z ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) → z = p ∨ z = q

namespace IsolatedCriticalPair

variable (T : S.IsolatedCriticalPair p q b)
include T

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma heightFunction_lowerCriticalPoint_mem_Ioo : S.heightFunction p ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨by linarith [T.lower_mem_innerWindow.1, S.margin_pos], by linarith [T.lower_mem_innerWindow.2, S.margin_pos]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma heightFunction_upperCriticalPoint_mem_Ioo : S.heightFunction q ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) :=
  ⟨by linarith [T.upper_mem_innerWindow.1, S.margin_pos], by linarith [T.upper_mem_innerWindow.2, S.margin_pos]⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma level_mem_Ioo : b ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨T.heightFunction_lowerCriticalPoint_mem_Ioo.1.trans T.lower_lt_level, T.level_lt_upper.trans T.heightFunction_upperCriticalPoint_mem_Ioo.2⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma lowerCriticalPoint_ne_upperCriticalPoint : p ≠ q := fun h => by have := T.lower_lt_level; rw [h] at this; exact lt_asymm this T.level_lt_upper

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma heightFunction_lowerCriticalPoint_ne_upper : S.heightFunction p ≠ S.heightFunction q := ne_of_lt (T.lower_lt_level.trans T.level_lt_upper)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma regularInteriorLevel_level : S.RegularInteriorLevel b where
  level_mem_Ioo := T.level_mem_Ioo
  not_isCriticalPoint z hz hc := by
    rcases T.eq_or_eq_of_isCriticalPoint z hc (hz ▸ T.level_mem_Ioo) with rfl | rfl
    · exact T.lower_lt_level.ne hz
    · exact T.level_lt_upper.ne' hz

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma criticalValue_eq_lower_of_lt_upper {z : M} (hz : IsCriticalPoint I S.heightFunction z) (hw : S.heightFunction z ∈ Ioo (S.lower + S.margin) (S.upper - S.margin))
    (hlt : S.heightFunction z < S.heightFunction q) : S.heightFunction z = S.heightFunction p := by
  rcases T.eq_or_eq_of_isCriticalPoint z hz hw with rfl | rfl
  · rfl
  · exact absurd hlt (lt_irrefl _)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma criticalValue_eq_upper_of_lower_lt {z : M} (hz : IsCriticalPoint I S.heightFunction z) (hw : S.heightFunction z ∈ Ioo (S.lower + S.margin) (S.upper - S.margin))
    (hlt : S.heightFunction p < S.heightFunction z) : S.heightFunction z = S.heightFunction q := by
  rcases T.eq_or_eq_of_isCriticalPoint z hz hw with rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · rfl

lemma lowerCriticalPoint_mem_orbitsBelowLevel : p ∈ S.orbitsBelowLevel b := fun t => by rw [S.flow_eq_self_of_isCriticalPoint T.isCriticalPoint_lower]; exact T.lower_lt_level
lemma upperCriticalPoint_mem_orbitsAboveLevel : q ∈ S.orbitsAboveLevel b := fun t => by rw [S.flow_eq_self_of_isCriticalPoint T.isCriticalPoint_upper]; exact T.level_lt_upper

lemma forwardLimit_eq_of_mem_orbitsBelowLevel {x : M} (hx : x ∈ S.orbitsBelowLevel b) (hxw : S.lower + S.margin < S.heightFunction x) : S.forwardLimit x = S.heightFunction p := by
  have hhi_le : S.forwardLimit x ≤ b := S.forwardLimit_le_of_forall_le fun t => (hx t).le
  have hxw' : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨hxw, (heightFunction_lt_of_mem_orbitsBelowLevel hx).trans T.level_mem_Ioo.2⟩
  rcases S.exists_isCriticalPoint_or_forwardLimit_eq hxw' with ⟨z, hz, hzF, hlt⟩ | h
  · rw [← hzF]
    exact T.criticalValue_eq_lower_of_lt_upper hz ⟨hxw.trans_le (hzF ▸ S.heightFunction_le_forwardLimit x), hzF ▸ hlt⟩ (by rw [hzF]; exact hhi_le.trans_lt T.level_lt_upper)
  · exact absurd (h ▸ hhi_le) (not_le.2 T.level_mem_Ioo.2)

lemma backwardLimit_eq_of_mem_orbitsAboveLevel {x : M} (hx : x ∈ S.orbitsAboveLevel b) (hxw : S.heightFunction x < S.upper - S.margin) : S.backwardLimit x = S.heightFunction q := by
  have hle_lo : b ≤ S.backwardLimit x := S.le_backwardLimit_of_forall_le fun t => (hx t).le
  have hxw' : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨T.level_mem_Ioo.1.trans (lt_heightFunction_of_mem_orbitsAboveLevel hx), hxw⟩
  rcases S.exists_isCriticalPoint_or_backwardLimit_eq hxw' with ⟨z, hz, hzF, hlt⟩ | h
  · rw [← hzF]
    exact T.criticalValue_eq_upper_of_lower_lt hz ⟨hzF ▸ hlt, (hzF ▸ S.backwardLimit_le_heightFunction x).trans_lt hxw⟩ (by rw [hzF]; exact T.lower_lt_level.trans_le hle_lo)
  · exact absurd (h ▸ hle_lo) (not_le.2 T.level_mem_Ioo.1)

lemma backwardLimit_eq_lower_add_margin {z : M} (hz : S.heightFunction z = b) (hzL : z ∉ S.levelSetFlowAbove b (S.heightFunction p)) : S.backwardLimit z = S.lower + S.margin := by
  rcases S.exists_isCriticalPoint_or_backwardLimit_eq (hz ▸ T.level_mem_Ioo) with ⟨z', hz', hz'F, hlt⟩ | h
  · exfalso
    have h1 : S.heightFunction z' = S.heightFunction p :=
      T.criticalValue_eq_lower_of_lt_upper hz' ⟨hz'F ▸ hlt, (hz'F ▸ S.backwardLimit_le_heightFunction z).trans_lt (hz ▸ T.level_mem_Ioo.2)⟩
        (by rw [hz'F]; exact (S.backwardLimit_le_heightFunction z).trans_lt (hz ▸ T.level_lt_upper))
    exact hzL ⟨hz, fun t => by rw [← h1, hz'F]; exact S.backwardLimit_le_heightFunction_flow z t⟩
  · exact h

lemma forwardLimit_eq_upper_sub_margin {z : M} (hz : S.heightFunction z = b) (hzL : z ∉ S.levelSetFlowBelow b (S.heightFunction q)) : S.forwardLimit z = S.upper - S.margin := by
  rcases S.exists_isCriticalPoint_or_forwardLimit_eq (hz ▸ T.level_mem_Ioo) with ⟨z', hz', hz'F, hlt⟩ | h
  · exfalso
    have h1 : S.heightFunction z' = S.heightFunction q :=
      T.criticalValue_eq_upper_of_lower_lt hz' ⟨(hz ▸ T.level_mem_Ioo.1).trans_le (hz'F ▸ S.heightFunction_le_forwardLimit z), hz'F ▸ hlt⟩
        (by rw [hz'F]; exact (hz ▸ T.lower_lt_level).trans_le (S.heightFunction_le_forwardLimit z))
    exact hzL ⟨hz, fun t => by rw [← h1, hz'F]; exact S.heightFunction_flow_le_forwardLimit z t⟩
  · exact h

lemma backwardLimit_eq_of_mem_levelSetFlowAbove {z : M} (hz : z ∈ S.levelSetFlowAbove b (S.heightFunction p)) : S.backwardLimit z = S.heightFunction p := by
  refine le_antisymm ?_ (le_backwardLimit_of_mem_levelSetFlowAbove hz)
  rcases S.exists_isCriticalPoint_or_backwardLimit_eq (hz.1 ▸ T.level_mem_Ioo) with ⟨z', hz', hz'F, hlt⟩ | h
  · rw [← hz'F]
    exact (T.criticalValue_eq_lower_of_lt_upper hz' ⟨hz'F ▸ hlt, (hz'F ▸ S.backwardLimit_le_heightFunction z).trans_lt (hz.1 ▸ T.level_mem_Ioo.2)⟩
      (by rw [hz'F]; exact (S.backwardLimit_le_heightFunction z).trans_lt (hz.1 ▸ T.level_lt_upper))).le
  · rw [h]; exact T.heightFunction_lowerCriticalPoint_mem_Ioo.1.le

lemma forwardLimit_eq_of_mem_levelSetFlowBelow {z : M} (hz : z ∈ S.levelSetFlowBelow b (S.heightFunction q)) : S.forwardLimit z = S.heightFunction q := by
  refine le_antisymm (forwardLimit_le_of_mem_levelSetFlowBelow hz) ?_
  rcases S.exists_isCriticalPoint_or_forwardLimit_eq (hz.1 ▸ T.level_mem_Ioo) with ⟨z', hz', hz'F, hlt⟩ | h
  · rw [← hz'F]
    exact (T.criticalValue_eq_upper_of_lower_lt hz' ⟨(hz.1 ▸ T.level_mem_Ioo.1).trans_le (hz'F ▸ S.heightFunction_le_forwardLimit z), hz'F ▸ hlt⟩
      (by rw [hz'F]; exact (hz.1 ▸ T.lower_lt_level).trans_le (S.heightFunction_le_forwardLimit z))).ge
  · rw [h]; exact T.heightFunction_upperCriticalPoint_mem_Ioo.2.le

lemma isMIntegralCurve_flow_vectorField {z : M} (hz₁ : z ∈ S.levelSetFlowAbove b (S.heightFunction p)) (hz₂ : z ∈ S.levelSetFlowBelow b (S.heightFunction q)) :
    IsMIntegralCurve (fun t => S.cutoffFlow t z) S.vectorField := by
  intro t
  have h := S.isMIntegralCurve_cutoffFlow z t
  have hcut : S.cutoff (S.heightFunction (S.cutoffFlow t z)) = 1 :=
    S.cutoff_eq_one ⟨T.lower_mem_innerWindow.1.le.trans (hz₁.2 t), (hz₂.2 t).trans T.upper_mem_innerWindow.2.le⟩
  have hY : S.cutoffField (S.cutoffFlow t z) = S.vectorField (S.cutoffFlow t z) := by rw [S.cutoffField_apply, hcut, one_smul]
  rwa [hY] at h

section

variable [SigmaCompactSpace M]

theorem tendsto_flow_backward_of_mem_levelSetFlowAbove {z : M} (hz : z ∈ S.levelSetFlowAbove b (S.heightFunction p)) :
    Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p) := by
  letI := Manifold.metrizableSpace I M
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨U', hU'U, hU'o, hpU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨ts, hts, hout⟩ := exists_seq_forall_of_frequently hfreq
  set K : Set M := S.heightFunction ⁻¹' Icc S.lower S.upper \ U'
  have hK : IsCompact K := S.isCompact_preimage_Icc.diff hU'o
  have hb := T.level_mem_Ioo
  have hmemK : ∀ n, S.cutoffFlow (ts n) z ∈ K := fun n =>
    ⟨⟨by linarith [(S.heightFunction_flow_mem_window (hz.1 ▸ hb) (ts n)).1, S.margin_pos],
      by linarith [(S.heightFunction_flow_mem_window (hz.1 ▸ hb) (ts n)).2, S.margin_pos]⟩, fun h => hout n (hU'U h)⟩
  obtain ⟨y, hyK, φ, hφ, hy⟩ := hK.tendsto_subseq hmemK
  have hFy : S.heightFunction y = S.heightFunction p := by
    have h1 : Tendsto (fun n => S.heightFunction (S.cutoffFlow (ts (φ n)) z)) atTop (𝓝 (S.heightFunction y)) :=
      (S.contMDiff_heightFunction.continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n => S.heightFunction (S.cutoffFlow (ts (φ n)) z)) atTop (𝓝 (S.heightFunction p)) := by
      rw [← T.backwardLimit_eq_of_mem_levelSetFlowAbove hz]
      exact (S.tendsto_heightFunction_flow_backwardLimit z).comp (hts.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hyp : y ≠ p := fun h => hyK.2 (h ▸ hpU')
  have hyw : S.heightFunction y ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := hFy ▸ T.heightFunction_lowerCriticalPoint_mem_Ioo
  have hyreg : ¬ IsCriticalPoint I S.heightFunction y := by
    intro hc
    rcases T.eq_or_eq_of_isCriticalPoint y hc hyw with h | h
    · exact hyp h
    · exact T.heightFunction_lowerCriticalPoint_ne_upper (hFy ▸ congrArg S.heightFunction h)
  have hspeed : 0 < S.derivAlongCutoffField y := S.derivAlongCutoffField_pos hyw hyreg
  have hlt : S.heightFunction (S.cutoffFlow (-1) y) < S.heightFunction p := hFy ▸ S.heightFunction_flow_lt_of_derivAlongCutoffField_pos hspeed (by norm_num)
  have hev : ∀ᶠ n in atTop, S.heightFunction (S.cutoffFlow (-1) (S.cutoffFlow (ts (φ n)) z)) < S.heightFunction p :=
    ((S.contMDiff_heightFunction.continuous.comp (S.continuous_flow (-1))).continuousAt.tendsto.comp hy).eventually
      (Iio_mem_nhds hlt)
  obtain ⟨n, hn⟩ := hev.exists
  rw [← S.cutoffFlow_add] at hn
  exact absurd hn (not_lt.2 (hz.2 _))

theorem tendsto_flow_atTop_of_mem_levelSetFlowBelow {z : M} (hz : z ∈ S.levelSetFlowBelow b (S.heightFunction q)) :
    Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q) := by
  letI := Manifold.metrizableSpace I M
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨U', hU'U, hU'o, hqU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨ts, hts, hout⟩ := exists_seq_forall_of_frequently hfreq
  set K : Set M := S.heightFunction ⁻¹' Icc S.lower S.upper \ U'
  have hK : IsCompact K := S.isCompact_preimage_Icc.diff hU'o
  have hb := T.level_mem_Ioo
  have hmemK : ∀ n, S.cutoffFlow (ts n) z ∈ K := fun n =>
    ⟨⟨by linarith [(S.heightFunction_flow_mem_window (hz.1 ▸ hb) (ts n)).1, S.margin_pos],
      by linarith [(S.heightFunction_flow_mem_window (hz.1 ▸ hb) (ts n)).2, S.margin_pos]⟩, fun h => hout n (hU'U h)⟩
  obtain ⟨y, hyK, φ, hφ, hy⟩ := hK.tendsto_subseq hmemK
  have hFy : S.heightFunction y = S.heightFunction q := by
    have h1 : Tendsto (fun n => S.heightFunction (S.cutoffFlow (ts (φ n)) z)) atTop (𝓝 (S.heightFunction y)) :=
      (S.contMDiff_heightFunction.continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n => S.heightFunction (S.cutoffFlow (ts (φ n)) z)) atTop (𝓝 (S.heightFunction q)) := by
      rw [← T.forwardLimit_eq_of_mem_levelSetFlowBelow hz]
      exact (S.tendsto_heightFunction_flow_atTop z).comp (hts.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hyq : y ≠ q := fun h => hyK.2 (h ▸ hqU')
  have hyw : S.heightFunction y ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := hFy ▸ T.heightFunction_upperCriticalPoint_mem_Ioo
  have hyreg : ¬ IsCriticalPoint I S.heightFunction y := by
    intro hc
    rcases T.eq_or_eq_of_isCriticalPoint y hc hyw with h | h
    · exact T.heightFunction_lowerCriticalPoint_ne_upper (hFy ▸ congrArg S.heightFunction h).symm
    · exact hyq h
  have hspeed : 0 < S.derivAlongCutoffField y := S.derivAlongCutoffField_pos hyw hyreg
  have hlt : S.heightFunction q < S.heightFunction (S.cutoffFlow 1 y) := hFy ▸ S.lt_heightFunction_flow_of_derivAlongCutoffField_pos hspeed (by norm_num)
  have hev : ∀ᶠ n in atTop, S.heightFunction q < S.heightFunction (S.cutoffFlow 1 (S.cutoffFlow (ts (φ n)) z)) :=
    ((S.contMDiff_heightFunction.continuous.comp (S.continuous_flow 1)).continuousAt.tendsto.comp hy).eventually
      (Ioi_mem_nhds hlt)
  obtain ⟨n, hn⟩ := hev.exists
  rw [← S.cutoffFlow_add] at hn
  exact absurd hn (not_lt.2 (hz.2 _))

theorem disjoint_levelSetFlowAbove_levelSetFlowBelow (hK : NoConnectingTrajectory S.vectorField p q) :
    Disjoint (S.levelSetFlowAbove b (S.heightFunction p)) (S.levelSetFlowBelow b (S.heightFunction q)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  exact hK ⟨fun t => S.cutoffFlow t z, T.isMIntegralCurve_flow_vectorField hz₁ hz₂, T.tendsto_flow_backward_of_mem_levelSetFlowAbove hz₁,
    T.tendsto_flow_atTop_of_mem_levelSetFlowBelow hz₂⟩

end

theorem eventually_mem_orbitsBelowLevel_or_levelProjection_mem {N : Set M} (hN : IsOpen N) (hLN : S.levelSetFlowAbove b (S.heightFunction p) ⊆ N)
    {x : M} (hx : x ∈ S.orbitsBelowLevel b) (hxw : S.lower + S.margin < S.heightFunction x) :
    ∀ᶠ y in 𝓝 x, y ∈ S.orbitsBelowLevel b ∨ (y ∈ S.orbitsMeetingLevel b ∧ S.levelProjection b y ∈ N) := by
  have hb := T.regularInteriorLevel_level
  set c := S.heightFunction p with hc
  set ε₀ := (c - (S.lower + S.margin)) / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; linarith [T.heightFunction_lowerCriticalPoint_mem_Ioo.1]
  set C : Set M := S.heightFunction ⁻¹' {b} \ N
  have hC : IsCompact C := (isCompact_levelSet T.level_mem_Ioo).diff hN
  have hCt : ∀ z ∈ C, ∃ Tz : ℝ, S.heightFunction (S.cutoffFlow (-Tz) z) < c - ε₀ := by
    intro z hz
    have hlo : S.backwardLimit z = S.lower + S.margin := T.backwardLimit_eq_lower_add_margin hz.1 (fun h => hz.2 (hLN h))
    have := (S.tendsto_heightFunction_flow_backwardLimit z).eventually (Iio_mem_nhds (show S.backwardLimit z < c - ε₀ by rw [hlo, hε₀]; linarith))
    obtain ⟨t, ht⟩ := this.exists
    exact ⟨-t, by simpa using ht⟩
  choose! Tz hTz using hCt
  obtain ⟨Tu, hTu⟩ : ∃ Tu : ℝ, ∀ z ∈ C, S.heightFunction (S.cutoffFlow (-Tu) z) < c - ε₀ := by
    let O : M → Set M := fun z => {w | S.heightFunction (S.cutoffFlow (-Tz z) w) < c - ε₀}
    have hO : ∀ z, IsOpen (O z) := fun z =>
      isOpen_lt (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow _)) continuous_const
    obtain ⟨fin, hfinC, hfin, hcover⟩ := hC.elim_finite_subcover_image (fun z _ => hO z)
      (fun z hz => mem_biUnion hz (hTz z hz))
    obtain ⟨Tu, hTu⟩ := (hfin.image Tz).bddAbove
    refine ⟨Tu, fun z hz => ?_⟩
    obtain ⟨z', hz', hzz'⟩ := mem_iUnion₂.1 (hcover hz)
    have hle : -Tu ≤ -Tz z' := neg_le_neg (hTu (mem_image_of_mem Tz hz'))
    exact (S.monotone_heightFunction_flow z hle).trans_lt hzz'
  have hhi : S.forwardLimit x = c := T.forwardLimit_eq_of_mem_orbitsBelowLevel hx hxw
  obtain ⟨ts, hts⟩ : ∃ ts, c - ε₀ < S.heightFunction (S.cutoffFlow ts x) := by
    have := (S.tendsto_heightFunction_flow_atTop x).eventually (Ioi_mem_nhds (show c - ε₀ < S.forwardLimit x by rw [hhi]; linarith))
    exact this.exists
  have hU : ∀ᶠ y in 𝓝 x, c - ε₀ < S.heightFunction (S.cutoffFlow ts y) ∧ S.heightFunction (S.cutoffFlow (ts + Tu) y) < b := by
    refine Filter.Eventually.and ?_ ?_
    · exact (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow ts)).continuousAt.eventually
        (Ioi_mem_nhds hts)
    · exact (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow (ts + Tu))).continuousAt.eventually
        (Iio_mem_nhds (hx (ts + Tu)))
  filter_upwards [hU] with y hy
  rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) y with hS | hB | hA
  · refine Or.inr ⟨hS, ?_⟩
    by_contra hprojN
    have hzC : S.levelProjection b y ∈ C := ⟨heightFunction_levelProjection hS, hprojN⟩
    have hsT : ts + Tu < S.crossingTime b y := by
      by_contra hle
      rw [not_lt] at hle
      have := S.monotone_heightFunction_flow y hle
      simp only at this
      rw [heightFunction_flow_crossingTime hS] at this
      exact absurd hy.2 (not_lt.2 this)
    have h1 : S.heightFunction (S.cutoffFlow (-Tu) (S.levelProjection b y)) < c - ε₀ := hTu _ hzC
    rw [GradientSlabData.levelProjection, ← S.cutoffFlow_add] at h1
    have h2 : S.heightFunction (S.cutoffFlow ts y) ≤ S.heightFunction (S.cutoffFlow (-Tu + S.crossingTime b y) y) := S.monotone_heightFunction_flow y (by linarith)
    linarith [hy.1]
  · exact Or.inl hB
  · exact absurd hy.2 (not_lt.2 (hA (ts + Tu)).le)

theorem eventually_mem_orbitsAboveLevel_or_levelProjection_mem {N : Set M} (hN : IsOpen N) (hLN : S.levelSetFlowBelow b (S.heightFunction q) ⊆ N)
    {x : M} (hx : x ∈ S.orbitsAboveLevel b) (hxw : S.heightFunction x < S.upper - S.margin) :
    ∀ᶠ y in 𝓝 x, y ∈ S.orbitsAboveLevel b ∨ (y ∈ S.orbitsMeetingLevel b ∧ S.levelProjection b y ∈ N) := by
  have hb := T.regularInteriorLevel_level
  set c := S.heightFunction q with hc
  set ε₀ := (S.upper - S.margin - c) / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by rw [hε₀]; linarith [T.heightFunction_upperCriticalPoint_mem_Ioo.2]
  set C : Set M := S.heightFunction ⁻¹' {b} \ N
  have hC : IsCompact C := (isCompact_levelSet T.level_mem_Ioo).diff hN
  have hCt : ∀ z ∈ C, ∃ Tz : ℝ, c + ε₀ < S.heightFunction (S.cutoffFlow Tz z) := by
    intro z hz
    have hhi : S.forwardLimit z = S.upper - S.margin := T.forwardLimit_eq_upper_sub_margin hz.1 (fun h => hz.2 (hLN h))
    have := (S.tendsto_heightFunction_flow_atTop z).eventually (Ioi_mem_nhds (show c + ε₀ < S.forwardLimit z by rw [hhi, hε₀]; linarith))
    exact this.exists
  choose! Tz hTz using hCt
  obtain ⟨Tu, hTu⟩ : ∃ Tu : ℝ, ∀ z ∈ C, c + ε₀ < S.heightFunction (S.cutoffFlow Tu z) := by
    let O : M → Set M := fun z => {w | c + ε₀ < S.heightFunction (S.cutoffFlow (Tz z) w)}
    have hO : ∀ z, IsOpen (O z) := fun z =>
      isOpen_lt continuous_const (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow _))
    obtain ⟨fin, hfinC, hfin, hcover⟩ := hC.elim_finite_subcover_image (fun z _ => hO z)
      (fun z hz => mem_biUnion hz (hTz z hz))
    obtain ⟨Tu, hTu⟩ := (hfin.image Tz).bddAbove
    refine ⟨Tu, fun z hz => ?_⟩
    obtain ⟨z', hz', hzz'⟩ := mem_iUnion₂.1 (hcover hz)
    have hle : Tz z' ≤ Tu := hTu (mem_image_of_mem Tz hz')
    exact hzz'.trans_le (S.monotone_heightFunction_flow z hle)
  have hlo : S.backwardLimit x = c := T.backwardLimit_eq_of_mem_orbitsAboveLevel hx hxw
  obtain ⟨ts, hts⟩ : ∃ ts, S.heightFunction (S.cutoffFlow ts x) < c + ε₀ := by
    have := (S.tendsto_heightFunction_flow_backwardLimit x).eventually (Iio_mem_nhds (show S.backwardLimit x < c + ε₀ by rw [hlo]; linarith))
    exact this.exists
  have hU : ∀ᶠ y in 𝓝 x, S.heightFunction (S.cutoffFlow ts y) < c + ε₀ ∧ b < S.heightFunction (S.cutoffFlow (ts - Tu) y) := by
    refine Filter.Eventually.and ?_ ?_
    · exact (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow ts)).continuousAt.eventually
        (Iio_mem_nhds hts)
    · exact (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow (ts - Tu))).continuousAt.eventually
        (Ioi_mem_nhds (hx (ts - Tu)))
  filter_upwards [hU] with y hy
  rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := b) y with hS | hB | hA
  · refine Or.inr ⟨hS, ?_⟩
    by_contra hprojN
    have hzC : S.levelProjection b y ∈ C := ⟨heightFunction_levelProjection hS, hprojN⟩
    have hsT : S.crossingTime b y < ts - Tu := by
      by_contra hle
      rw [not_lt] at hle
      have := S.monotone_heightFunction_flow y hle
      simp only at this
      rw [heightFunction_flow_crossingTime hS] at this
      exact absurd hy.2 (not_lt.2 this)
    have h1 : c + ε₀ < S.heightFunction (S.cutoffFlow Tu (S.levelProjection b y)) := hTu _ hzC
    rw [GradientSlabData.levelProjection, ← S.cutoffFlow_add] at h1
    have h2 : S.heightFunction (S.cutoffFlow (Tu + S.crossingTime b y) y) ≤ S.heightFunction (S.cutoffFlow ts y) := S.monotone_heightFunction_flow y (by linarith)
    linarith [hy.1]
  · exact absurd hy.2 (not_lt.2 (hB (ts - Tu)).le)
  · exact Or.inl hA

end IsolatedCriticalPair

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
