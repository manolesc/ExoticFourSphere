import MonopoleEquations.WeightedAnalysis.ParametricIntervalIntegralSmoothness
import MonopoleEquations.WeightedAnalysis.OuterWeightedRapidDecay
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeGroup
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace OuterWeightedDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

variable [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus]

theorem isScaledDerivBounded_inv_sqrt_coshWeight [Fact WeightProperties] : IsScaledDerivBounded 0 (fun z => (√(coshWeight z))⁻¹) := by
  have hW : IsWeight coshWeight := (Fact.out : WeightProperties).2.1
  have h1 : IsWeight (fun z => coshWeight z ^ (-(1 / 2) : ℝ)) := (Fact.out : WeightClassProperties).2.2.1 coshWeight _ hW
  have h2 : IsScaledDerivBounded 0 (fun z => coshWeight z ^ (-(1 / 2) : ℝ)) := (Fact.out : WeightClassProperties).2.2.2.2.1 _ 0 1 h1 (fun z _ => by
      rw [Real.rpow_zero, mul_one]; exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_coshWeight z) (by norm_num))
  exact isScaledDerivBounded_congr h2 (fun z _ => by rw [Real.sqrt_eq_rpow, Real.rpow_neg (coshWeight_pos z).le])

def modifiedNearTip (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 := 1 + (1 - diskCutoff (2 * z)) • (g z - 1)

theorem modifiedNearTip_eq_of_half_le_norm {g : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (h : 1 / 2 ≤ ‖z‖) : modifiedNearTip g z = g z := by
  have : diskCutoff (2 * z) = 0 := cutoff_eq_zero_of_one_le_norm (by rw [norm_mul]; norm_num; linarith)
  simp [modifiedNearTip, this]

theorem isScaledDerivBounded_modifiedNearTip [Fact WeightProperties] {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement) (hf : IsRapidlyDecaying (outerWeightedSubOne g)) : IsScaledDerivBounded 0 (modifiedNearTip g) := by
  have hb := isScaledDerivBounded_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] AmbientSpace →L[ℝ] AmbientSpace) isScaledDerivBounded_inv_sqrt_coshWeight (hf 0)
  rw [zero_add] at hb
  have h2 := (isScaledDerivBounded_const (1 : GaugeAmbientAlgebra 2 2)).add (isScaledDerivBounded_clm_comp ofAmbientSpace hb)
  refine isScaledDerivBounded_of_eqOn_cover (O := {z | ‖z‖ < 1 / 4}) (O' := {z | 1 < ‖z‖}) (g := fun _ => 1)
    (contDiffOn_const.add ((contDiffOn_const.sub
      (contDiff_cutoff.comp (contDiff_const.mul contDiff_id)).contDiffOn).smul (hg.sub contDiffOn_const)))
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    (exists_norm_lt_or_one_lt_of_lt_slowWeight (by norm_num)) ?_ ?_ (isScaledDerivBounded_const 1) h2
  · intro z hz
    have hz' : ‖z‖ < 1 / 4 := hz
    have : diskCutoff (2 * z) = 1 := cutoff_eq_one_of_norm_le_half (by rw [norm_mul]; norm_num; linarith)
    simp [modifiedNearTip, this]
  · intro z hz
    have hz' : 1 < ‖z‖ := hz
    rw [modifiedNearTip_eq_of_half_le_norm (by linarith)]
    have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 (coshWeight_pos z)
    show g z = 1 + ofAmbientSpace ((√(coshWeight z))⁻¹ • outerWeightedSubOne g z)
    rw [outerWeightedSubOne, outerSqrtCoshWeight_eq_sqrt_of_one_le_norm hz'.le, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, ofAmbientSpace_toAmbientSpace]; abel

theorem gaugeDecayAtInfinity_of_decayImprovement [Fact WeightProperties] [Fact GradientTypeCoercive] [Fact DecayImprovement] [Fact FrameChangeActionProperties] : GaugeDecayAtInfinity := by
  intro g hG hn hF hD p
  obtain ⟨C, hC⟩ := hF 0
  have hf : IsRapidlyDecaying (outerWeightedSubOne g) := isRapidlyDecaying_outerWeightedSubOne hG.contDiffOn hn hC hD
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := isQuaternionicUnitary_bifundamentalDoubletFirstRep
  have hWL := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep hV
  obtain ⟨L, hL⟩ := hWL.1
  have htup : ContDiff ℝ ∞ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra : GaugeAmbientAlgebra 2 2 → ModelFibreAlgebra) := hWL.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (1 : GaugeAmbientAlgebra 2 2) = fibreOne := ((Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep hV L hL).1
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_contDiff_sub_eq_apply_sub htup (1 : GaugeAmbientAlgebra 2 2)
  have h := isScaledDerivBounded_bilinear (ContinuousLinearMap.id ℝ (GaugeAmbientAlgebra 2 2 →L[ℝ] ModelFibreAlgebra)) (isScaledDerivBounded_contDiff_comp Φ hΦ (isScaledDerivBounded_modifiedNearTip hG.contDiffOn hf))
    (isScaledDerivBounded_clm_comp ofAmbientSpace (hf p))
  rw [zero_add] at h
  refine isScaledDerivBounded_congr h (fun z _ => ?_)
  show Φ (modifiedNearTip g z) (ofAmbientSpace (outerWeightedSubOne g z)) = (√(coshWeight z) * (1 - diskCutoff z)) • (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - fibreOne)
  simp only [outerWeightedSubOne, map_smul, ofAmbientSpace_toAmbientSpace]
  by_cases hc : outerSqrtCoshWeight z = 0
  · rw [show √(coshWeight z) * (1 - diskCutoff z) = outerSqrtCoshWeight z from rfl, hc, zero_smul, zero_smul]
  · have hz : 1 / 2 ≤ ‖z‖ := by
      by_contra h'
      exact hc (outerSqrtCoshWeight_eq_zero_of_norm_le (le_of_lt (not_le.1 h')))
    rw [modifiedNearTip_eq_of_half_le_norm hz, ← hΦe (g z), h1]; rfl

end OuterWeightedDecay
open OuterWeightedDecay

theorem gaugeDecayAtInfinity [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact GradientTypeCoercive] [Fact DecayImprovement]
    [Fact FrameChangeActionProperties] : GaugeDecayAtInfinity := OuterWeightedDecay.gaugeDecayAtInfinity_of_decayImprovement
instance instFactFarEndLimit [Fact ScaleFunctionsProperties] [Fact WeightClassProperties]
    [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact GradientTypeCoercive] [Fact DecayImprovement] [Fact FrameChangeActionProperties] :
    Fact GaugeDecayAtInfinity := ⟨gaugeDecayAtInfinity⟩

end MonopoleEquations
