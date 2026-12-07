import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CrossingTimeLevelDependence
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M)

def unitSpeedField (x : M) : TangentSpace I x := (S.derivAlongCutoffField x)⁻¹ • S.cutoffField x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma unitSpeedField_apply (x : M) : S.unitSpeedField x = (S.derivAlongCutoffField x)⁻¹ • S.cutoffField x := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma directionalDeriv_unitSpeedField_eq_one {x : M} (hx : S.derivAlongCutoffField x ≠ 0) : tangentDeriv I S.heightFunction x (S.unitSpeedField x) = 1 := by
  rw [unitSpeedField_apply, directionalDeriv_smul]; exact inv_mul_cancel₀ hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma contMDiffAt_unitSpeedField {x : M} (hx : S.derivAlongCutoffField x ≠ 0) :
    ContMDiffAt I I.tangent ∞ (fun y => (⟨y, S.unitSpeedField y⟩ : TangentBundle I M)) x := by
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (S.derivAlongCutoffField y)⁻¹) x := (S.contMDiff_derivAlongCutoffField x).inv₀ hx
  exact h1.smul_section (S.contMDiff_cutoffField x)

variable {S} {a b : ℝ}

lemma RegularInteriorLevel.eventually_mem_orbitsMeetingLevel {c : ℝ} (hc : S.RegularInteriorLevel c) {z : M} (hz : z ∈ S.orbitsMeetingLevel c) :
    ∀ᶠ s in 𝓝 c, z ∈ S.orbitsMeetingLevel s := by
  obtain ⟨t₀, ht₀⟩ := hz
  obtain ⟨t₁, ht₁⟩ := hc.exists_heightFunction_flow_lt ht₀
  obtain ⟨t₂, ht₂⟩ := hc.exists_lt_heightFunction_flow ht₀
  filter_upwards [Ioo_mem_nhds ht₁ ht₂] with s hs
  have hmem : s ∈ uIcc (S.heightFunction (S.cutoffFlow t₁ z)) (S.heightFunction (S.cutoffFlow t₂ z)) := Icc_subset_uIcc ⟨hs.1.le, hs.2.le⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (S.continuous_heightFunction_flow z).continuousOn hmem
  exact ⟨t, ht⟩

theorem hasDerivAt_crossingTime_level (hreg : ∀ c ∈ Ioo a b, S.RegularInteriorLevel c) {c : ℝ} (hc : c ∈ Ioo a b) {z : M}
    (hz : z ∈ S.orbitsMeetingLevel c) : HasDerivAt (fun s => S.crossingTime s z) (S.derivAlongCutoffField (S.levelProjection c z))⁻¹ c := by
  set T : ℝ → ℝ := fun s => S.crossingTime s z with hT
  have hTd : DifferentiableAt ℝ T c := by
    have h := (contMDiffAt_uncurry_crossingTime hreg hc hz).comp c (contMDiffAt_const.prodMk contMDiffAt_id)
    exact mdifferentiableAt_iff_differentiableAt.1 (h.mdifferentiableAt (by simp))
  have hT' : HasDerivAt T (deriv T c) c := hTd.hasDerivAt
  have hchain : HasDerivAt (fun s => S.heightFunction (S.cutoffFlow (T s) z)) (S.derivAlongCutoffField (S.cutoffFlow (T c) z) * deriv T c) c :=
    (S.hasDerivAt_heightFunction_flow z (T c)).comp c hT'
  have hid : HasDerivAt (fun s => S.heightFunction (S.cutoffFlow (T s) z)) 1 c := by
    have hev : (fun s => S.heightFunction (S.cutoffFlow (T s) z)) =ᶠ[𝓝 c] id := by
      filter_upwards [(hreg c hc).eventually_mem_orbitsMeetingLevel hz] with s hs
      exact heightFunction_flow_crossingTime hs
    exact hev.hasDerivAt_iff.2 (hasDerivAt_id c)
  have hmul : S.derivAlongCutoffField (S.cutoffFlow (T c) z) * deriv T c = 1 := hchain.unique hid
  have hsp : S.derivAlongCutoffField (S.levelProjection c z) ≠ 0 := ((hreg c hc).derivAlongCutoffField_pos (heightFunction_levelProjection hz)).ne'
  have : deriv T c = (S.derivAlongCutoffField (S.levelProjection c z))⁻¹ := by
    rw [GradientSlabData.levelProjection] at hsp ⊢
    field_simp at hmul ⊢
    linarith [hmul]
  rw [← this]; exact hT'

theorem hasMFDerivAt_levelProjection_level (hreg : ∀ c ∈ Ioo a b, S.RegularInteriorLevel c) {c : ℝ} (hc : c ∈ Ioo a b) {z : M}
    (hz : z ∈ S.orbitsMeetingLevel c) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => S.levelProjection s z) c ((1 : ℝ →L[ℝ] ℝ).smulRight (S.unitSpeedField (S.levelProjection c z))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => S.cutoffFlow t z) (S.crossingTime c z)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (S.cutoffField (S.cutoffFlow (S.crossingTime c z) z))) := S.isMIntegralCurve_cutoffFlow z _
  have h2 := (hasDerivAt_crossingTime_level hreg hc hz).hasFDerivAt.hasMFDerivAt
  have h := h1.comp c h2
  refine h.congr_mfderiv ?_
  apply ContinuousLinearMap.ext_ring
  change ((1 : ℝ →L[ℝ] ℝ) ((ContinuousLinearMap.toSpanSingleton ℝ (S.derivAlongCutoffField (S.levelProjection c z))⁻¹) (1 : ℝ))) •
      S.cutoffField (S.cutoffFlow (S.crossingTime c z) z) = ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • S.unitSpeedField (S.levelProjection c z)
  simp [unitSpeedField_apply, GradientSlabData.levelProjection, ContinuousLinearMap.toSpanSingleton_apply]

lemma RegularInteriorLevel.levelProjection_levelProjection (hb : S.RegularInteriorLevel b) {s : ℝ} {z : M} (hz : z ∈ S.orbitsMeetingLevel b) :
    S.levelProjection b (S.levelProjection s z) = S.levelProjection b z := hb.levelProjection_flow hz _

lemma RegularInteriorLevel.levelProjection_levelProjection_eq_self {s : ℝ} (hs : S.RegularInteriorLevel s) {x : M} (hx : S.heightFunction x = s) (b : ℝ) :
    S.levelProjection s (S.levelProjection b x) = x := by
  rw [GradientSlabData.levelProjection, GradientSlabData.levelProjection, ← S.cutoffFlow_add]
  have h1 : S.heightFunction (S.cutoffFlow (S.crossingTime s (S.cutoffFlow (S.crossingTime b x) x) + S.crossingTime b x) x) = s := by
    rw [S.cutoffFlow_add]; exact heightFunction_flow_crossingTime ((flow_mem_orbitsMeetingLevel_iff _).2 ⟨0, by rw [S.cutoffFlow_zero]; exact hx⟩)
  have h2 : S.heightFunction (S.cutoffFlow 0 x) = s := by rw [S.cutoffFlow_zero]; exact hx
  rw [hs.time_eq_of_heightFunction_flow_eq h1 h2, S.cutoffFlow_zero]

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
