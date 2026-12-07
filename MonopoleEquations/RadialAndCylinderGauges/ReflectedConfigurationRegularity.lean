import MonopoleEquations.RadialAndCylinderGauges.ReflectionLiftSymmetryActions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedConfigurationReflection
open PlanarFieldEquations

theorem reflectConfiguration_apply (c : ℂ → FieldSpace) (z : ℂ) : reflectConfiguration c z = fieldSymmetryAction reflectionLift (c (negConj z)) := rfl

theorem mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := Set.mem_compl_singleton_iff
theorem negConj_mem_puncturedPlane {z : ℂ} (hz : z ∈ puncturedPlane) : negConj z ∈ puncturedPlane := mem_puncturedPlane.2 (negConj_ne_zero z (mem_puncturedPlane.1 hz))

def pairAdjointInvolution [Fact FrameChangeActionProperties] : (GaugeAlgebra × GaugeAlgebra) ≃ₗᵢ[ℝ] (GaugeAlgebra × GaugeAlgebra) :=
  { toLinearEquiv := LinearEquiv.ofInvolutive ((-(InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart)).prodMap (InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart)).toLinearMap
      (fun p => by simp [adjointAction_reflectionLiftGaugePart_reflectionLiftGaugePart])
    norm_map' := fun p => by simp [Prod.norm_def, norm_adjointAction_reflectionLiftGaugePart] }
theorem pairAdjointInvolution_apply [Fact FrameChangeActionProperties] (p : GaugeAlgebra × GaugeAlgebra) : pairAdjointInvolution p = (-(InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart p.1), InfinitesimalGaugeAlgebra.adjointAction reflectionLiftGaugePart p.2) := rfl

def matterReflectionIsometry [Fact FrameChangeActionProperties] : MatterSpace ≃ₗᵢ[ℝ] MatterSpace :=
  { toLinearEquiv := LinearEquiv.ofInvolutive (bifundamentalDoubletFirstRep.positiveAction reflectionLift).toLinearMap (fun w => positiveAction_reflectionLift_reflectionLift w)
    norm_map' := norm_positiveAction_reflectionLift }
theorem matterReflectionIsometry_apply [Fact FrameChangeActionProperties] (w : MatterSpace) : matterReflectionIsometry w = bifundamentalDoubletFirstRep.positiveAction reflectionLift w := rfl

def fieldReflectionIsometry [Fact FrameChangeActionProperties] : FieldSpace ≃ₗᵢ[ℝ] FieldSpace :=
  { toLinearEquiv := LinearEquiv.ofInvolutive (fieldSymmetryAction reflectionLift).toLinearMap (fun w => fieldSymmetryAction_reflectionLift_reflectionLift w)
    norm_map' := norm_fieldSymmetryAction_reflectionLift }
theorem fieldReflectionIsometry_apply [Fact FrameChangeActionProperties] (w : FieldSpace) : fieldReflectionIsometry w = fieldSymmetryAction reflectionLift w := rfl

theorem contDiffOn_reflectConfiguration [Fact FrameChangeActionProperties] {c : ℂ → FieldSpace} (h : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (reflectConfiguration c) puncturedPlane := by
  have h1 : ContDiffOn ℝ ∞ (fun z => c (negConjIsometryEquiv z)) puncturedPlane :=
    h.comp negConjIsometryEquiv.contDiff.contDiffOn (fun z hz => negConj_mem_puncturedPlane hz)
  exact (fieldSymmetryAction reflectionLift).contDiff.comp_contDiffOn h1

set_option maxHeartbeats 800000 in
theorem weightedVariation_reflectConfiguration [Fact FrameChangeActionProperties] {τ : ℝ} {v : ℂ → FieldSpace} (h : WeightedVariation τ v) : WeightedVariation τ (reflectConfiguration v) where
  contDiffOn := contDiffOn_reflectConfiguration h.contDiffOn
  eq_act_apply_neg z hz := by
    have h1 : v (negConj z) = fieldSymmetryAction negationLift (v (-negConj z)) := h.eq_act_apply_neg _ (negConj_mem_puncturedPlane hz)
    show fieldSymmetryAction reflectionLift (v (negConj z)) = fieldSymmetryAction negationLift (fieldSymmetryAction reflectionLift (v (negConj (-z))))
    rw [h1, fieldSymmetryAction_reflectionLift_negationLift_comm, negConj_neg]
  exists_weightedBounds j := by
    obtain ⟨C, hC⟩ := h.exists_weightedBounds j
    refine ⟨C, ?_⟩
    constructor
    · have e : (fun z => ((reflectConfiguration v z).fst 0, (reflectConfiguration v z).fst 2)) =
          fun z => pairAdjointInvolution (((v (negConj z)).fst 0, (v (negConj z)).fst 2)) := by
        funext z; rw [pairAdjointInvolution_apply, reflectConfiguration_apply, fieldSymmetryAction_reflectionLift_fst_apply, fieldSymmetryAction_reflectionLift_fst_apply]; simp
      rw [e]; exact scaledDerivBoundNearOrigin_comp_negConj (f := fun z => ((v z).fst 0, (v z).fst 2)) pairAdjointInvolution hC.base_bound_near_origin
    · have e : (fun z => ((reflectConfiguration v z).fst 1, (reflectConfiguration v z).fst 3)) =
          fun z => pairAdjointInvolution (((v (negConj z)).fst 1, (v (negConj z)).fst 3)) := by
        funext z; rw [pairAdjointInvolution_apply, reflectConfiguration_apply, fieldSymmetryAction_reflectionLift_fst_apply, fieldSymmetryAction_reflectionLift_fst_apply]; simp
      rw [e]; exact scaledDerivBoundNearOrigin_comp_negConj (f := fun z => ((v z).fst 1, (v z).fst 3)) pairAdjointInvolution hC.fibre_bound_near_origin
    · exact scaledDerivBoundNearOrigin_comp_negConj (f := fun z => (v z).snd) matterReflectionIsometry hC.spinor_bound_near_origin
    · exact weightedL2BoundAwayFromOrigin_comp_negConj (f := v) fieldReflectionIsometry hC.bound_away_from_origin

theorem radialCutoff_zero [Fact InterpolatedMetricFamilyProperties] : radialCutoff 0 = 1 :=
  (((Fact.out : InterpolatedMetricFamilyProperties).2.1 0).2.2.1) (by simp)

theorem referenceConfiguration_apply_zero [Fact InterpolatedMetricFamilyProperties] (τ : ℝ) (y : Fin 4 → ℝ) : referenceConfiguration τ y 0 = 0 := by
  simp [referenceConfiguration, radialCutoff_zero]

theorem referenceConfiguration_negLastTwoCoords [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (y : Fin 4 → ℝ) : referenceConfiguration τ (negLastTwoCoords y) = reflectConfiguration (referenceConfiguration τ y) := by
  funext z
  by_cases hz : z = 0
  · subst hz
    rw [reflectConfiguration_apply, show negConj 0 = 0 by simp [negConj], referenceConfiguration_apply_zero, referenceConfiguration_apply_zero, map_zero]
  · exact (((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 τ hτ y).2.2 z (mem_puncturedPlane.2 hz)).2.1

theorem contDiffOn_referenceConfiguration [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) :
    ContDiffOn ℝ ∞ (referenceConfiguration τ y) puncturedPlane :=
  ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 τ hτ y).1

theorem contDiffOn_of_weightedConfiguration [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}
    (h : WeightedConfiguration τ y c) : ContDiffOn ℝ ∞ c puncturedPlane := by
  have := h.contDiffOn.add (contDiffOn_referenceConfiguration hτ y)
  simpa using this

theorem reflectConfiguration_sub [Fact FrameChangeActionProperties] (c c' : ℂ → FieldSpace) : reflectConfiguration (c - c') = reflectConfiguration c - reflectConfiguration c' := by
  funext z; simp [reflectConfiguration_apply, map_sub]

theorem weightedConfiguration_reflectConfiguration [Fact FrameChangeActionProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    {y : Fin 4 → ℝ} {c : ℂ → FieldSpace} (h : WeightedConfiguration τ y c) : WeightedConfiguration τ (negLastTwoCoords y) (reflectConfiguration c) := by
  unfold WeightedConfiguration at h ⊢
  rw [referenceConfiguration_negLastTwoCoords hτ, ← reflectConfiguration_sub]
  exact weightedVariation_reflectConfiguration h

end WeightedConfigurationReflection
end MonopoleEquations
