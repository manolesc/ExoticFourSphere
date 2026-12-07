import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace LinearMapCompositionInvariants

theorem normalizesComplexStructure_comp {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : NormalizesComplexStructure A) (hB : NormalizesComplexStructure B) : NormalizesComplexStructure (A ∘L B) := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · left; intro v; simp [hA, hB]
  · right; intro v; simp [hA, hB]
  · right; intro v; simp [hA, hB]
  · left; intro v; simp [hA, hB]

theorem det_comp (A B : RealFourSpace →L[ℝ] RealFourSpace) : (A ∘L B).det = A.det * B.det := by
  show LinearMap.det ((A : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (B : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  exact LinearMap.det_comp _ _

end LinearMapCompositionInvariants

open LinearMapCompositionInvariants in
theorem localIsometryChangeOfFrames : LocalIsometryChangeOfFrames := by
  intro X _ _ _ _ _ 𝒜 G G' Ω hQ W ψ e O hL
  refine ⟨fun b x => ((G'.frame b).coframe (𝒜.chart b (ψ x)) ∘L G.frame b (𝒜.chart b (ψ x))) ∘L O b x, ?_⟩
  have hy : ∀ b, ∀ x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source, 𝒜.chart b (ψ x) ∈ 𝒜.chartTarget b :=
    fun b x hx => (𝒜.chart b).map_source hx.2
  have hsy : ∀ b x, ψ x ∈ (𝒜.chart b).source → (𝒜.chart b).symm (𝒜.chart b (ψ x)) = ψ x :=
    fun b x h => (𝒜.chart b).left_inv h
  refine ⟨hL.continuousOn, hL.frame_isSmoothOn, fun b => ?_, fun b x hx => ?_, fun b x hx => ?_⟩
  · have hI := hL.isLocalIsometry_chart b
    refine ⟨hI.source_smoothOn, G'.frame_isSmoothOn b, hI.contDiffOn, hI.mapsTo, fun x hx v => ?_, fun x hx => ?_⟩
    · have hq := (hQ b _ (hy b x hx)).1
      have := hq (O b x v)
      simp only [ContinuousLinearMap.comp_apply] at this ⊢
      rw [this, hI.norm_frameChange_apply x hx]
    · rw [hI.fderiv_comp_frame_eq x hx]
      have hinv := (G'.frame_isSmoothOn b).isInvertible _ (hy b x hx)
      ext1 v
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, Frame.coframe]
      rw [hinv.self_apply_inverse]
  · have hq := (hQ b _ (hy b x hx)).2.1
    rw [det_comp]
    exact mul_pos hq (hL.det_pos b x hx)
  · have hx' : x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source := ⟨hx.1, hx.2.1⟩
    have hq := (hQ b _ (hy b x hx')).2.2 (by rw [hsy b x hx.2.1]; exact hx.2.2)
    exact normalizesComplexStructure_comp hq (hL.normalizesComplexStructure b x hx)

instance instFactLocalIsometryChangeOfFrames : Fact LocalIsometryChangeOfFrames := ⟨localIsometryChangeOfFrames⟩

end MonopoleEquations
