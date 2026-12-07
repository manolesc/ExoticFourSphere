import MonopoleEquations.ThinTubeGluing.SliceUnitariser
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffGaugeExtension
open PlanarFieldEquations DeckPeriodicTubeSolutions

def smoothDiskCutoff (ρ : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (ρ ^ 2 + 1 - ‖z‖ ^ 2)

def cutoffGaugeTransformation (Z : MatterSpace → GaugeAlgebra) (ρ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAmbientAlgebra 2 2 :=
  normalizedOneAdd ((1 - smoothDiskCutoff ρ z) • Z ((c z).snd - basePointSpinor))

theorem contDiff_smoothDiskCutoff (ρ : ℝ) : ContDiff ℝ ∞ (smoothDiskCutoff ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem smoothDiskCutoff_eq_zero_of_le_norm {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ρ + 1 ≤ ‖z‖) : smoothDiskCutoff ρ z = 0 := by
  unfold smoothDiskCutoff
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

theorem smoothDiskCutoff_eq_one_of_norm_le {ρ : ℝ} {z : ℂ} (h : ‖z‖ ≤ ρ) : smoothDiskCutoff ρ z = 1 := by
  unfold smoothDiskCutoff
  apply Real.smoothTransition.one_of_one_le
  have := norm_nonneg z
  nlinarith

theorem smoothDiskCutoff_neg (ρ : ℝ) (z : ℂ) : smoothDiskCutoff ρ (-z) = smoothDiskCutoff ρ z := by simp [smoothDiskCutoff]

theorem hasCompactSupport_smoothDiskCutoff {ρ : ℝ} (hρ : 0 ≤ ρ) : HasCompactSupport (smoothDiskCutoff ρ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (ρ + 1)) fun z hz => ?_
  apply smoothDiskCutoff_eq_zero_of_le_norm hρ
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  exact hz.le

theorem contDiffOn_snd_sub_basePointSpinor {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiffOn ℝ ∞ (fun z => (c z).snd - basePointSpinor) puncturedPlane :=
  ((orthogonalSumSnd _ _ : FieldSpace →L[ℝ] MatterSpace).contDiff.comp_contDiffOn hc).sub contDiffOn_const

theorem contDiffOn_one_sub_smoothDiskCutoff_smul {Z : MatterSpace → GaugeAlgebra} (hZ : ContDiff ℝ ∞ Z) (ρ : ℝ) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (fun z => (1 - smoothDiskCutoff ρ z) • Z ((c z).snd - basePointSpinor)) puncturedPlane :=
  ((contDiff_const.sub (contDiff_smoothDiskCutoff ρ)).contDiffOn).smul (hZ.comp_contDiffOn (contDiffOn_snd_sub_basePointSpinor hc))

section
variable [Fact NormalizedOneAddIsGaugeChart] {Z : MatterSpace → GaugeAlgebra} {δ K : ℝ}

theorem contDiff_normalizedOneAdd : ContDiff ℝ ∞ normalizedOneAdd := (Fact.out : NormalizedOneAddIsGaugeChart).1
theorem normalizedOneAdd_zero : normalizedOneAdd 0 = 1 := (Fact.out : NormalizedOneAddIsGaugeChart).2.1
theorem normalizedOneAdd_mem_unitary (ξ : GaugeAlgebra) : normalizedOneAdd ξ ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : NormalizedOneAddIsGaugeChart).2.2.2.1 ξ).1

theorem cutoffGaugeTransformation_isSmoothUnitaryGauge (hZ : ContDiff ℝ ∞ Z) (ρ : ℝ) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : IsSmoothUnitaryGauge puncturedPlane (cutoffGaugeTransformation Z ρ c) :=
  ⟨contDiff_normalizedOneAdd.comp_contDiffOn (contDiffOn_one_sub_smoothDiskCutoff_smul hZ ρ hc), fun z _ => normalizedOneAdd_mem_unitary _⟩

theorem cutoffGaugeTransformation_eq_one_of_norm_le (ρ : ℝ) (c : ℂ → FieldSpace) {z : ℂ} (h : ‖z‖ ≤ ρ) : cutoffGaugeTransformation Z ρ c z = 1 := by
  simp [cutoffGaugeTransformation, smoothDiskCutoff_eq_one_of_norm_le h, normalizedOneAdd_zero]

theorem cutoffGaugeTransformation_eq_of_le_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (c : ℂ → FieldSpace) {z : ℂ} (h : ρ + 1 ≤ ‖z‖) :
    cutoffGaugeTransformation Z ρ c z = normalizedOneAdd (Z ((c z).snd - basePointSpinor)) := by
  simp [cutoffGaugeTransformation, smoothDiskCutoff_eq_zero_of_le_norm hρ h]

theorem cutoffGaugeTransformation_isNegationEquivariant [Fact FrameChangeActionProperties] (hZ : SliceUnitariserData Z δ K) (ρ : ℝ) {c : ℂ → FieldSpace} (hceq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) :
    IsNegationEquivariant (cutoffGaugeTransformation Z ρ c) := by
  intro z hz
  have hn := MomentMapSlice.imaginaryUnitGauge_mem_unitary (Fact.out : FrameChangeActionProperties)
  have hs : (c z).snd - basePointSpinor = bifundamentalDoubletFirstRep.positiveAction negationLift ((c (-z)).snd - basePointSpinor) := by
    rw [hceq z hz, fieldSymmetryAction_snd, map_sub, ← firstRepBasePointAtOne_eq_basePointSpinor, positiveAction_negationLift_firstRepBasePointAtOne]
  simp only [cutoffGaugeTransformation, hs, hZ.map_act_eq_ad, smoothDiskCutoff_neg, ← map_smul, (Fact.out : NormalizedOneAddIsGaugeChart).2.2.2.2 imaginaryUnitGauge hn]
  rw [mul_assoc (imaginaryUnitGauge * _), Unitary.star_mul_self_of_mem hn, mul_one]

end
end CutoffGaugeExtension

namespace CutoffGaugeExtension
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [Fact NormalizedOneAddIsGaugeChart] [Fact AwayFromOriginCalculus] {Z : MatterSpace → GaugeAlgebra} {δ K : ℝ}

theorem allDerivsWeightedL2_snd_sub_basePointSpinor [Fact SeedReferenceProperties] {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin (c - hyperbolicProductSeed)) :
    AllDerivsWeightedL2AwayFromOrigin fun z => (c z).snd - basePointSpinor := by
  have hs : ContDiffOn ℝ ∞ (c - hyperbolicProductSeed) puncturedPlane := hc.sub (Fact.out : SeedReferenceProperties).1.contDiffOn
  have := FieldGaugeAction.allDerivsWeightedL2AwayFromOrigin_continuousLinearMap hs hF (orthogonalSumSnd _ _ : FieldSpace →L[ℝ] MatterSpace)
  convert this using 2 with z
  rw [Pi.sub_apply, map_sub]; rfl

theorem allDerivsWeightedL2_cutoffGaugeTransformation_sub_one [Fact SeedReferenceProperties] (hZ : SliceUnitariserData Z δ K) {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin (c - hyperbolicProductSeed)) : AllDerivsWeightedL2AwayFromOrigin fun z => cutoffGaugeTransformation Z ρ c z - 1 := by
  have hZψ : AllDerivsWeightedL2AwayFromOrigin fun z => Z ((c z).snd - basePointSpinor) := allDerivsWeightedL2AwayFromOrigin_comp hZ.contDiff hZ.map_zero (contDiffOn_snd_sub_basePointSpinor hc) (allDerivsWeightedL2_snd_sub_basePointSpinor hc hF)
  have hZψs : ContDiffOn ℝ ∞ (fun z => Z ((c z).snd - basePointSpinor)) puncturedPlane := hZ.contDiff.comp_contDiffOn (contDiffOn_snd_sub_basePointSpinor hc)
  have hb := FieldGaugeAction.allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded hZψs hZψ (contDiff_smoothDiskCutoff ρ).contDiffOn (allDerivsBoundedAwayFromOrigin_of_hasCompactSupport (contDiff_smoothDiskCutoff ρ) (hasCompactSupport_smoothDiskCutoff hρ))
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).flip)
  have hξ := FieldGaugeAction.allDerivsWeightedL2AwayFromOrigin_sub hZψs hZψ (((contDiff_smoothDiskCutoff ρ).contDiffOn).smul hZψs) hb
  have hξ' : AllDerivsWeightedL2AwayFromOrigin fun z => (1 - smoothDiskCutoff ρ z) • Z ((c z).snd - basePointSpinor) := by
    convert hξ using 2 with z
    simp [sub_smul]
  have hG : ContDiff ℝ ∞ fun ξ : GaugeAlgebra => normalizedOneAdd ξ - 1 := contDiff_normalizedOneAdd.sub contDiff_const
  exact allDerivsWeightedL2AwayFromOrigin_comp hG (by simp [normalizedOneAdd_zero]) (contDiffOn_one_sub_smoothDiskCutoff_smul hZ.contDiff ρ hc) hξ'

theorem scaledDerivBigO_cutoffGaugeTransformation_sub_one {ρ : ℝ} (hρ : 1 ≤ ρ) (c : ℂ → FieldSpace) : ScaledDerivBigONearOrigin (1 / 10) (1 / 4) fun z => cutoffGaugeTransformation Z ρ c z - 1 := by
  have h0 : ∀ z : ℂ, ‖z‖ < ρ → (fun z => cutoffGaugeTransformation Z ρ c z - 1) =ᶠ[𝓝 z] fun _ => (0 : GaugeAmbientAlgebra 2 2) := by
    intro z hz
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    simp [cutoffGaugeTransformation_eq_one_of_norm_le ρ c (le_of_lt hw)]
  refine ⟨(contDiffOn_const (c := (0 : GaugeAmbientAlgebra 2 2))).congr fun z hz => ?_, fun j => ⟨0, fun z _ hz => ?_⟩⟩
  · have : ‖z‖ < ρ := by
      have := (mem_ball_zero_iff.1 hz.1); linarith
    exact (h0 z this).eq_of_nhds
  · have : ‖z‖ < ρ := by linarith
    have e := ((h0 z this).iteratedFDeriv ℝ j).eq_of_nhds
    simp only [iteratedFDerivNorm, e, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero, mul_zero, zero_mul, le_refl]

theorem weightedGauge_cutoffGaugeTransformation [Fact SeedReferenceProperties] [Fact FrameChangeActionProperties] [Fact WeightedAlgebraMapProperties] [Fact WeightedVariationCharacterization] (hZ : SliceUnitariserData Z δ K) {ρ : ℝ}
    (hρ : 1 ≤ ρ) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (hcfg : WeightedConfiguration 0 y c) : WeightedGauge y (cutoffGaugeTransformation Z ρ c) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hc, hceq, hF, -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 h0).2.2 y c hcfg
  have hG := cutoffGaugeTransformation_isSmoothUnitaryGauge hZ.contDiff ρ hc
  refine ⟨(Fact.out : WeightedAlgebraMapProperties) y |>.2.2 1 _ hG.contDiffOn (cutoffGaugeTransformation_isNegationEquivariant hZ ρ hceq) ⟨1 / 4, by norm_num, scaledDerivBigO_cutoffGaugeTransformation_sub_one hρ c⟩
    (allDerivsWeightedL2_cutoffGaugeTransformation_sub_one hZ (by linarith) hc hF), fun z hz => hG.mem_unitary z hz⟩

end
end CutoffGaugeExtension
end MonopoleEquations
