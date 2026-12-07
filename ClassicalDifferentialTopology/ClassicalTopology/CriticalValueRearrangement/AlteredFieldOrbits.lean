import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientAlteration
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter VectorField

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

theorem flow_eq_of_cutoffField_eq (S₁ S₂ : GradientSlabData I M) {O : Set M} (hY : ∀ y ∈ O, S₂.cutoffField y = S₁.cutoffField y)
    {x : M} {t₁ t₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo t₁ t₂) (hin : ∀ t ∈ Ioo t₁ t₂, S₁.cutoffFlow t x ∈ O) {t : ℝ}
    (ht : t ∈ Ioo t₁ t₂) : S₂.cutoffFlow t x = S₁.cutoffFlow t x := by
  have h1 : IsMIntegralCurveOn (fun t => S₁.cutoffFlow t x) S₂.cutoffField (Ioo t₁ t₂) := by
    intro s hs
    have h := S₁.isMIntegralCurve_cutoffFlow x s
    rw [← hY _ (hin s hs)] at h
    exact h.hasMFDerivWithinAt
  exact (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 S₂.contMDiff_cutoffField_one
    ((S₂.isMIntegralCurve_cutoffFlow x).isMIntegralCurveOn _) h1 (by simp [S₁.cutoffFlow_zero, S₂.cutoffFlow_zero]) ht)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem eq_of_hasMFDerivAt_zero {f : ℝ → M} {a₁ a₂ : ℝ}
    (hf : ∀ s ∈ Ioo a₁ a₂, HasMFDerivAt 𝓘(ℝ, ℝ) I f s (0 : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (f s)))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo a₁ a₂) (hs₂ : s₂ ∈ Ioo a₁ a₂) : f s₁ = f s₂ := by
  have hcont : ∀ s ∈ Ioo a₁ a₂, ContinuousAt f s := fun s hs => (hf s hs).continuousAt
  have hloc : ∀ s₀ ∈ Ioo a₁ a₂, ∀ᶠ s in 𝓝 s₀, f s = f s₀ := by
    intro s₀ hs₀
    set φ := extChartAt I (f s₀) with hφ
    have hsrc : ∀ᶠ s in 𝓝 s₀, f s ∈ (chartAt H (f s₀)).source :=
      hcont s₀ hs₀ |>.eventually ((chartAt H (f s₀)).open_source.mem_nhds (mem_chart_source H (f s₀)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hsrc.and (Ioo_mem_nhds hs₀.1 hs₀.2 : Ioo a₁ a₂ ∈ 𝓝 s₀))
    have hg : ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (φ ∘ f) (0 : E) s := by
      intro s hs
      obtain ⟨hsrc', hsI⟩ := hball hs
      have h1 := (hasMFDerivAt_extChartAt (I := I) hsrc').comp s (hf s hsI)
      rw [ContinuousLinearMap.comp_zero] at h1
      have h2 := h1.hasFDerivAt
      exact h2.hasDerivAt.congr_deriv (by simp)
    have hconst : ∀ s ∈ Metric.ball s₀ δ, (φ ∘ f) s = (φ ∘ f) s₀ := by
      intro s hs
      exact (convex_ball s₀ δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (hg t ht).hasFDerivAt.fderiv]; simp)
        hs (Metric.mem_ball_self hδ)
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
    have h1 : f s ∈ (chartAt H (f s₀)).source := (hball hs).1
    have h2 : f s₀ ∈ (chartAt H (f s₀)).source := mem_chart_source H (f s₀)
    have h1' : f s ∈ φ.source := by rwa [hφ, extChartAt_source]
    have h2' : f s₀ ∈ φ.source := by rwa [hφ, extChartAt_source]
    calc f s = φ.symm (φ (f s)) := (φ.left_inv h1').symm
      _ = φ.symm (φ (f s₀)) := by rw [show φ (f s) = φ (f s₀) from hconst s hs]
      _ = f s₀ := φ.left_inv h2'
  set u : Set ℝ := {s | s ∈ Ioo a₁ a₂ ∧ f s = f s₁} with hu
  have huo : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hs, hfs⟩
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, hloc s hs] with t ht hft
    exact ⟨ht, hft.trans hfs⟩
  have hsub : Ioo a₁ a₂ ⊆ u := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset huo ⟨s₁, hs₁, hs₁, rfl⟩ ?_
    rintro t ⟨htc, ht⟩
    refine ⟨ht, ?_⟩
    have hmem : f t ∈ closure (f '' u) :=
      (hcont t ht).continuousWithinAt.mem_closure_image htc
    have himg : f '' u ⊆ {f s₁} := by rintro _ ⟨s, ⟨-, hs⟩, rfl⟩; exact hs
    have := closure_mono himg hmem
    rwa [closure_singleton, mem_singleton_iff] at this
  exact ((hsub hs₂).2).symm

lemma IsolatedCriticalPair.mem_levelSetFlowAbove_iff_backwardLimit_eq {S : GradientSlabData I M} {b : ℝ} {p q : M} (T : S.IsolatedCriticalPair p q b) {z : M}
    (hz : S.heightFunction z = b) : z ∈ S.levelSetFlowAbove b (S.heightFunction p) ↔ S.backwardLimit z = S.heightFunction p :=
  ⟨fun h => T.backwardLimit_eq_of_mem_levelSetFlowAbove h, fun h => ⟨hz, fun t => h ▸ S.backwardLimit_le_heightFunction_flow z t⟩⟩

lemma backwardLimit_eq_of_flow_eq (S₁ S₂ : GradientSlabData I M) (hF : S₂.heightFunction = S₁.heightFunction) {y : M} (h : ∀ t ≤ 0, S₂.cutoffFlow t y = S₁.cutoffFlow t y) :
    S₂.backwardLimit y = S₁.backwardLimit y := by
  have h1 := S₁.tendsto_heightFunction_flow_backwardLimit y
  have h2 := S₂.tendsto_heightFunction_flow_backwardLimit y
  have h2' : Tendsto (fun t => S₁.heightFunction (S₁.cutoffFlow t y)) atBot (𝓝 (S₂.backwardLimit y)) := by
    refine h2.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [hF, h t ht]
  exact tendsto_nhds_unique h2' h1

lemma mfderiv_levelProjection_cutoffField (S : GradientSlabData I M) {b : ℝ} (hb : S.RegularInteriorLevel b) {y : M} (hy : y ∈ S.orbitsMeetingLevel b) :
    (mfderiv I I (S.levelProjection b) y (S.cutoffField y) : E) = 0 := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => S.cutoffFlow t y) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (S.cutoffField (S.cutoffFlow 0 y))) :=
    S.isMIntegralCurve_cutoffFlow y 0
  have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun _ : ℝ => S.levelProjection b y) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace I (S.levelProjection b y))) := by
    have h0 : (1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace I (S.levelProjection b y)) = 0 := by
      ext; simp
    rw [h0]; exact hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (S.levelProjection b y) (0 : ℝ)
  have hg : MDifferentiableAt I I (S.levelProjection b) (S.cutoffFlow 0 y) := by
    rw [S.cutoffFlow_zero]; exact (hb.contMDiffAt_levelProjection hy).mdifferentiableAt (by simp)
  have hcomm : (S.levelProjection b ∘ fun t => S.cutoffFlow t y) =ᶠ[𝓝 (0 : ℝ)] fun _ => S.levelProjection b y :=
    Filter.Eventually.of_forall fun t => hb.levelProjection_flow hy t
  have := GradientAlterationData.mfderiv_apply_velocity_eq h₁ h₂ hg hcomm
  rw [S.cutoffFlow_zero] at this
  exact this

namespace GradientAlterationData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M} (A : S.GradientAlterationData p q b)

lemma cutoffField_alteredGradientSlabData_eq_of_gt {y : M} (hy : b - A.margin < S.heightFunction y) : A.alteredGradientSlabData.cutoffField y = S.cutoffField y := by
  show A.alteredGradientSlabData.cutoff (A.alteredGradientSlabData.heightFunction y) • A.alteredGradientSlabData.vectorField y = S.cutoff (S.heightFunction y) • S.vectorField y
  simp only [alteredGradientSlabData_heightFunction, alteredGradientSlabData_vectorField, A.alteredField_eq_of_gt hy]; rfl

lemma cutoffField_alteredGradientSlabData_eq_of_lt {y : M} (hy : S.heightFunction y < A.cutLevel + A.margin) : A.alteredGradientSlabData.cutoffField y = S.cutoffField y := by
  show A.alteredGradientSlabData.cutoff (A.alteredGradientSlabData.heightFunction y) • A.alteredGradientSlabData.vectorField y = S.cutoff (S.heightFunction y) • S.vectorField y
  simp only [alteredGradientSlabData_heightFunction, alteredGradientSlabData_vectorField, A.alteredField_eq_of_lt hy]; rfl

theorem flow_alteredGradientSlabData_eq_of_gt {x : M} (hx : b - A.margin < S.heightFunction x) {t : ℝ} (ht : 0 ≤ t) : A.alteredGradientSlabData.cutoffFlow t x = S.cutoffFlow t x := by
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ s, |s| < η → b - A.margin < S.heightFunction (S.cutoffFlow s x) := by
    have := ((S.continuous_heightFunction_flow x).continuousAt (x := 0)).eventually (Ioi_mem_nhds (show b - A.margin < S.heightFunction (S.cutoffFlow 0 x) by rwa [S.cutoffFlow_zero]))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  refine flow_eq_of_cutoffField_eq S A.alteredGradientSlabData (O := S.heightFunction ⁻¹' Ioi (b - A.margin)) (fun y hy => A.cutoffField_alteredGradientSlabData_eq_of_gt hy)
    (t₁ := -η) (t₂ := t + 1) ⟨by linarith, by linarith⟩ (fun s hs => ?_) ⟨by linarith, by linarith⟩
  show b - A.margin < S.heightFunction (S.cutoffFlow s x)
  rcases le_or_gt 0 s with h | h
  · exact hx.trans_le (by simpa [S.cutoffFlow_zero] using S.monotone_heightFunction_flow x h)
  · exact hball s (by rw [abs_of_neg h]; linarith [hs.1])

theorem flow_alteredGradientSlabData_eq_of_lt {x : M} (hx : S.heightFunction x < A.cutLevel + A.margin) {t : ℝ} (ht : t ≤ 0) : A.alteredGradientSlabData.cutoffFlow t x = S.cutoffFlow t x := by
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ s, |s| < η → S.heightFunction (S.cutoffFlow s x) < A.cutLevel + A.margin := by
    have := ((S.continuous_heightFunction_flow x).continuousAt (x := 0)).eventually (Iio_mem_nhds (show S.heightFunction (S.cutoffFlow 0 x) < A.cutLevel + A.margin by rwa [S.cutoffFlow_zero]))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  refine flow_eq_of_cutoffField_eq S A.alteredGradientSlabData (O := S.heightFunction ⁻¹' Iio (A.cutLevel + A.margin)) (fun y hy => A.cutoffField_alteredGradientSlabData_eq_of_lt hy)
    (t₁ := t - 1) (t₂ := η) ⟨by linarith, hη⟩ (fun s hs => ?_) ⟨by linarith, by linarith⟩
  show S.heightFunction (S.cutoffFlow s x) < A.cutLevel + A.margin
  rcases le_or_gt s 0 with h | h
  · exact (by simpa [S.cutoffFlow_zero] using S.monotone_heightFunction_flow x h : S.heightFunction (S.cutoffFlow s x) ≤ S.heightFunction x).trans_lt hx
  · exact hball s (by rw [abs_of_pos h]; exact hs.2)

theorem levelSetFlowBelow_alteredGradientSlabData : A.alteredGradientSlabData.levelSetFlowBelow b (S.heightFunction q) = S.levelSetFlowBelow b (S.heightFunction q) := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    simp only [alteredGradientSlabData_heightFunction] at hz h
    refine ⟨hz, fun t => ?_⟩
    rcases le_or_gt 0 t with ht | ht
    · rw [← A.flow_alteredGradientSlabData_eq_of_gt (by rw [hz]; linarith [A.margin_pos]) ht]; exact h t
    · have : S.heightFunction (S.cutoffFlow t z) ≤ S.heightFunction z := by simpa [S.cutoffFlow_zero] using S.monotone_heightFunction_flow z ht.le
      rw [hz] at this; exact this.trans A.level_lt_upper.le
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun t => ?_⟩
    rcases le_or_gt 0 t with ht | ht
    · show S.heightFunction (A.alteredGradientSlabData.cutoffFlow t z) ≤ S.heightFunction q
      rw [A.flow_alteredGradientSlabData_eq_of_gt (by rw [hz]; linarith [A.margin_pos]) ht]; exact h t
    · show S.heightFunction (A.alteredGradientSlabData.cutoffFlow t z) ≤ S.heightFunction q
      have : A.alteredGradientSlabData.heightFunction (A.alteredGradientSlabData.cutoffFlow t z) ≤ A.alteredGradientSlabData.heightFunction z := by
        simpa [A.alteredGradientSlabData.cutoffFlow_zero] using A.alteredGradientSlabData.monotone_heightFunction_flow z ht.le
      simp only [alteredGradientSlabData_heightFunction] at this
      rw [hz] at this; exact this.trans A.level_lt_upper.le

lemma pushforwardUnitSpeedField_eq_smul_cutoffField {y : M} (hy : y ∈ A.openSlab) : A.pushforwardUnitSpeedField y = (S.derivAlongCutoffField y)⁻¹ • A.alteredGradientSlabData.cutoffField y := by
  have hsp := (A.derivAlongCutoffField_pos_of_mem_openSlab hy).ne'
  have : A.alteredGradientSlabData.cutoffField y = S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y := by
    show A.alteredGradientSlabData.cutoff (A.alteredGradientSlabData.heightFunction y) • A.alteredGradientSlabData.vectorField y = S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y
    simp only [alteredGradientSlabData_heightFunction, alteredGradientSlabData_vectorField, A.alteredField_of_mem_openSlab hy]
    show S.cutoff (S.heightFunction y) • S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y = S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y
    rw [S.cutoff_eq_one (A.heightFunction_mem_Icc_of_mem_Ioo (A.heightFunction_mem_Ioo_of_mem_openSlab hy)), one_smul]
  rw [this, smul_smul, inv_mul_cancel₀ hsp, one_smul]

lemma regularInteriorLevel_alteredGradientSlabData : A.alteredGradientSlabData.RegularInteriorLevel b := A.isolatedCriticalPair_alteredGradientSlabData.regularInteriorLevel_level

lemma mem_alteredOrbitsMeetingLevel_of_mem_openSlab {y : M} (hy : y ∈ A.openSlab) : y ∈ A.alteredGradientSlabData.orbitsMeetingLevel b :=
  A.isolatedCriticalPair_alteredGradientSlabData.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (A.lower_lt_cutLevel.trans hy.1) hy.2

theorem levelProjection_levelwiseIsotopy_levelProjection_eq {w : M} (hw : S.heightFunction w = b) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo A.cutLevel b) (hs₂ : s₂ ∈ Ioo A.cutLevel b) :
    A.alteredGradientSlabData.levelProjection b (A.levelwiseIsotopy (S.levelProjection s₁ w)) = A.alteredGradientSlabData.levelProjection b (A.levelwiseIsotopy (S.levelProjection s₂ w)) := by
  refine eq_of_hasMFDerivAt_zero (I := I) (f := fun s => A.alteredGradientSlabData.levelProjection b (A.levelwiseIsotopy (S.levelProjection s w))) (a₁ := A.cutLevel) (a₂ := b)
    (fun s hs => ?_) hs₁ hs₂
  have hsI : s ∈ Ioo (S.heightFunction p) (S.heightFunction q) := ⟨A.lower_lt_cutLevel.trans hs.1, hs.2.trans A.level_lt_upper⟩
  have hwS : w ∈ S.orbitsMeetingLevel s := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hsI.1 hsI.2
  have hyU : S.levelProjection s w ∈ A.openSlab := by rw [mem_openSlab_iff, heightFunction_levelProjection hwS]; exact hs
  have hcU : A.levelwiseIsotopy (S.levelProjection s w) ∈ A.openSlab := A.levelwiseIsotopy_mem_openSlab hyU
  have h1 := hasMFDerivAt_levelProjection_level A.forall_mem_Ioo_regularInteriorLevel hsI hwS
  have hH : MDifferentiableAt I I A.levelwiseIsotopy (S.levelProjection s w) := (A.contMDiffAt_levelwiseIsotopy hyU).mdifferentiableAt (by simp)
  have h2 := hH.hasMFDerivAt.comp s h1
  have hP : MDifferentiableAt I I (A.alteredGradientSlabData.levelProjection b) (A.levelwiseIsotopy (S.levelProjection s w)) :=
    (A.regularInteriorLevel_alteredGradientSlabData.contMDiffAt_levelProjection (A.mem_alteredOrbitsMeetingLevel_of_mem_openSlab hcU)).mdifferentiableAt (by simp)
  have h3 := hP.hasMFDerivAt.comp s h2
  have hvel : (mfderiv I I A.levelwiseIsotopy (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w)) : E) = (A.pushforwardUnitSpeedField (A.levelwiseIsotopy (S.levelProjection s w)) : E) := by
    have e := A.pushforwardUnitSpeedField_apply hcU
    have e' : (A.pushforwardUnitSpeedField (A.levelwiseIsotopy (S.levelProjection s w)) : E) =
        (mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv (A.levelwiseIsotopy (S.levelProjection s w))) (S.unitSpeedField (A.levelwiseIsotopyInv (A.levelwiseIsotopy (S.levelProjection s w)))) : E) :=
      congrArg (fun v => (v : E)) e
    rw [A.levelwiseIsotopyInv_levelwiseIsotopy hyU] at e'
    exact e'.symm
  have hzero : (mfderiv I I (A.alteredGradientSlabData.levelProjection b) (A.levelwiseIsotopy (S.levelProjection s w))) (mfderiv I I A.levelwiseIsotopy (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w))) = 0 := by
    have h0 := mfderiv_levelProjection_cutoffField A.alteredGradientSlabData A.regularInteriorLevel_alteredGradientSlabData (A.mem_alteredOrbitsMeetingLevel_of_mem_openSlab hcU)
    have : (mfderiv I I A.levelwiseIsotopy (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w)) : E) =
        ((S.derivAlongCutoffField (A.levelwiseIsotopy (S.levelProjection s w)))⁻¹ • A.alteredGradientSlabData.cutoffField (A.levelwiseIsotopy (S.levelProjection s w)) : E) := by
      rw [hvel, A.pushforwardUnitSpeedField_eq_smul_cutoffField hcU]
    rw [show mfderiv I I A.levelwiseIsotopy (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w)) =
        (S.derivAlongCutoffField (A.levelwiseIsotopy (S.levelProjection s w)))⁻¹ • A.alteredGradientSlabData.cutoffField (A.levelwiseIsotopy (S.levelProjection s w)) from this, map_smul, h0, smul_zero]
  have heq : (mfderiv I I (A.alteredGradientSlabData.levelProjection b) (A.levelwiseIsotopy (S.levelProjection s w))).comp
      ((mfderiv I I A.levelwiseIsotopy (S.levelProjection s w)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (S.unitSpeedField (S.levelProjection s w)))) = 0 := by
    apply ContinuousLinearMap.ext_ring
    change (mfderiv I I (A.alteredGradientSlabData.levelProjection b) (A.levelwiseIsotopy (S.levelProjection s w)))
      ((mfderiv I I A.levelwiseIsotopy (S.levelProjection s w)) (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • S.unitSpeedField (S.levelProjection s w))) = (0 : ℝ →L[ℝ] _) 1
    simp [hzero]
  exact h3.congr_mfderiv heq

theorem levelSetFlowAbove_alteredGradientSlabData [SigmaCompactSpace M] : A.alteredGradientSlabData.levelSetFlowAbove b (S.heightFunction p) = A.levelIsotopy.map 1 '' S.levelSetFlowAbove b (S.heightFunction p) := by
  set s₀ := b - A.margin / 2 with hs₀
  set s₁ := A.cutLevel + A.margin / 2 with hs₁
  have hε := A.margin_pos
  have hab := A.add_margin_lt_sub_margin
  have hs₀I : s₀ ∈ Ioo A.cutLevel b := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩
  have hs₁I : s₁ ∈ Ioo A.cutLevel b := ⟨by rw [hs₁]; linarith, by rw [hs₁]; linarith⟩
  have hs₀pq : s₀ ∈ Ioo (S.heightFunction p) (S.heightFunction q) := ⟨A.lower_lt_cutLevel.trans hs₀I.1, hs₀I.2.trans A.level_lt_upper⟩
  have hs₁pq : s₁ ∈ Ioo (S.heightFunction p) (S.heightFunction q) := ⟨A.lower_lt_cutLevel.trans hs₁I.1, hs₁I.2.trans A.level_lt_upper⟩
  have key : ∀ w, S.heightFunction w = b → A.alteredGradientSlabData.backwardLimit (A.levelIsotopy.map 1 w) = S.backwardLimit w := by
    intro w hw
    set zbar := A.levelIsotopy.map 1 w with hz
    have hzb : S.heightFunction zbar = b := A.levelIsotopy.map_mem_level 1 w hw
    have hw₀ : w ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₀pq.1 hs₀pq.2
    have hw₁ : w ∈ S.orbitsMeetingLevel s₁ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₁pq.1 hs₁pq.2
    have hz₀ : zbar ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hzb hs₀pq.1 hs₀pq.2
    have hy₀ : A.levelwiseIsotopy (S.levelProjection s₀ w) = S.levelProjection s₀ zbar := by
      have hU : S.levelProjection s₀ w ∈ A.openSlab := by rw [mem_openSlab_iff, heightFunction_levelProjection hw₀]; exact hs₀I
      rw [levelwiseIsotopy, heightFunction_levelProjection hw₀, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩,
        A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hw, A.levelCutoff_eq_one_of_ge (by rw [hs₀]; linarith)]
    have hy₁ : A.levelwiseIsotopy (S.levelProjection s₁ w) = S.levelProjection s₁ w := by
      rw [levelwiseIsotopy, heightFunction_levelProjection hw₁, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩,
        A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hw, A.levelCutoff_eq_zero_of_le (by rw [hs₁]; linarith), A.levelIsotopy.map_zero w hw]
    have hproj := A.levelProjection_levelwiseIsotopy_levelProjection_eq hw hs₀I hs₁I
    rw [hy₀, hy₁] at hproj
    set t₀ := S.crossingTime s₀ zbar with ht₀
    have ht₀le : t₀ ≤ 0 := by
      by_contra h
      push Not at h
      have := S.monotone_heightFunction_flow zbar h.le
      simp only [S.cutoffFlow_zero] at this
      rw [hzb] at this
      have h2 : S.heightFunction (S.cutoffFlow t₀ zbar) = s₀ := heightFunction_flow_crossingTime hz₀
      linarith [hs₀I.2]
    have hzy₀ : A.alteredGradientSlabData.cutoffFlow (-t₀) (S.levelProjection s₀ zbar) = zbar := by
      rw [A.flow_alteredGradientSlabData_eq_of_gt (by rw [heightFunction_levelProjection hz₀, hs₀]; linarith) (by linarith), GradientSlabData.levelProjection, S.flow_neg_flow]
    have hlo₀ : A.alteredGradientSlabData.backwardLimit zbar = A.alteredGradientSlabData.backwardLimit (S.levelProjection s₀ zbar) := by
      have := A.alteredGradientSlabData.backwardLimit_flow (-t₀) (S.levelProjection s₀ zbar); rw [hzy₀] at this; exact this
    have hy₀Sat : S.levelProjection s₀ zbar ∈ A.alteredGradientSlabData.orbitsMeetingLevel b :=
      A.isolatedCriticalPair_alteredGradientSlabData.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (by show S.heightFunction p < S.heightFunction (S.levelProjection s₀ zbar); rw [heightFunction_levelProjection hz₀]; exact hs₀pq.1)
        (by show S.heightFunction (S.levelProjection s₀ zbar) < b; rw [heightFunction_levelProjection hz₀]; exact hs₀I.2)
    have hy₁Sat : S.levelProjection s₁ w ∈ A.alteredGradientSlabData.orbitsMeetingLevel b :=
      A.isolatedCriticalPair_alteredGradientSlabData.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (by show S.heightFunction p < S.heightFunction (S.levelProjection s₁ w); rw [heightFunction_levelProjection hw₁]; exact hs₁pq.1)
        (by show S.heightFunction (S.levelProjection s₁ w) < b; rw [heightFunction_levelProjection hw₁]; exact hs₁I.2)
    have hpz : A.alteredGradientSlabData.levelProjection b (S.levelProjection s₀ zbar) = zbar := by
      rw [← A.regularInteriorLevel_alteredGradientSlabData.levelProjection_flow hy₀Sat (-t₀), hzy₀]
      exact A.regularInteriorLevel_alteredGradientSlabData.levelProjection_eq_self hzb
    have hlo₁ : A.alteredGradientSlabData.backwardLimit zbar = A.alteredGradientSlabData.backwardLimit (S.levelProjection s₁ w) := by
      have h1 : A.alteredGradientSlabData.levelProjection b (S.levelProjection s₁ w) = zbar := by rw [← hproj, hpz]
      rw [← h1, GradientSlabData.levelProjection, A.alteredGradientSlabData.backwardLimit_flow]
    have hlo₂ : A.alteredGradientSlabData.backwardLimit (S.levelProjection s₁ w) = S.backwardLimit (S.levelProjection s₁ w) :=
      backwardLimit_eq_of_flow_eq S A.alteredGradientSlabData rfl fun t ht => A.flow_alteredGradientSlabData_eq_of_lt (by rw [heightFunction_levelProjection hw₁, hs₁]; linarith) ht
    have hlo₃ : S.backwardLimit (S.levelProjection s₁ w) = S.backwardLimit w := by rw [GradientSlabData.levelProjection, S.backwardLimit_flow]
    rw [hlo₁, hlo₂, hlo₃]
  ext zbar
  constructor
  · intro hz
    have hzb : S.heightFunction zbar = b := hz.1
    refine ⟨A.levelIsotopy.invMap 1 zbar, ?_, A.levelIsotopy.right_inv 1 zbar hzb⟩
    have hwb : S.heightFunction (A.levelIsotopy.invMap 1 zbar) = b := A.levelIsotopy.invMap_mem_level 1 zbar hzb
    rw [A.toIsolatedCriticalPair.mem_levelSetFlowAbove_iff_backwardLimit_eq hwb, ← key _ hwb, A.levelIsotopy.right_inv 1 zbar hzb]
    exact (A.isolatedCriticalPair_alteredGradientSlabData.mem_levelSetFlowAbove_iff_backwardLimit_eq hzb).1 hz
  · rintro ⟨w, hw, rfl⟩
    have hwb : S.heightFunction w = b := hw.1
    have hzb : S.heightFunction (A.levelIsotopy.map 1 w) = b := A.levelIsotopy.map_mem_level 1 w hwb
    show A.levelIsotopy.map 1 w ∈ A.alteredGradientSlabData.levelSetFlowAbove b (A.alteredGradientSlabData.heightFunction p)
    rw [A.isolatedCriticalPair_alteredGradientSlabData.mem_levelSetFlowAbove_iff_backwardLimit_eq (show A.alteredGradientSlabData.heightFunction (A.levelIsotopy.map 1 w) = b from hzb)]
    show A.alteredGradientSlabData.backwardLimit (A.levelIsotopy.map 1 w) = S.heightFunction p
    rw [key w hwb]
    exact (A.toIsolatedCriticalPair.mem_levelSetFlowAbove_iff_backwardLimit_eq hwb).1 hw

end GradientAlterationData

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
