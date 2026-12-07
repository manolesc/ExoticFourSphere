import MonopoleEquations.QuasiCharts.HalfTubeInvolution
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HalfTubeInvolutionExtension
open TubeModelGeometry

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem frameRelatedGerms_comp_negPlaneInvolution [Fact OrthogonalComplexStructureFacts] {Ω : Set X} {ψ π' : RealFourSpace → X} {e : Frame} {e' : ℝ → Frame} {u v : RealFourSpace}
    (h : FrameRelatedGerms Ω ψ π' (fun _ => e) e' (negPlaneInvolution u) v)
    (hc : CarriesFrameFunctionAt e e 0 0 negPlaneInvolution (-1) u) (hinv : (e (negPlaneInvolution u)).IsInvertible) :
    FrameRelatedGerms Ω (ψ ∘ negPlaneInvolution) π' (fun _ => e) e' u v := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  have hT : Tendsto negPlaneInvolution (𝓝 u) (𝓝 (negPlaneInvolution u)) := by
    rw [← coe_negPlaneInvolutionCLM]; exact negPlaneInvolutionCLM.continuous.tendsto u
  have hd : DifferentiableAt ℝ φ (negPlaneInvolution u) := (h2.self_of_nhds).differentiableAt (by simp)
  refine ⟨φ ∘ negPlaneInvolution, h1, ?_, h3.comp_tendsto hT, fun s => ?_⟩
  · filter_upwards [hT.eventually h2] with y hy
    rw [← coe_negPlaneInvolutionCLM] at hy ⊢
    exact hy.comp y negPlaneInvolutionCLM.contDiff.contDiffAt
  · have hf : fderiv ℝ (φ ∘ negPlaneInvolution) u = fderiv ℝ φ (negPlaneInvolution u) ∘L negPlaneInvolutionCLM := by
      rw [← fderiv_negPlaneInvolution u]
      exact fderiv_comp u hd (by rw [← coe_negPlaneInvolutionCLM]; exact negPlaneInvolutionCLM.differentiableAt)
    have hc' := hc.2.self_of_nhds.1
    have key : frameChangeDerivative e (e' s) (φ ∘ negPlaneInvolution) u = frameChangeDerivative e (e' s) φ (negPlaneInvolution u) ∘L frameChangeDerivative e e negPlaneInvolution u := by
      ext1 w
      simp only [frameChangeDerivative, ContinuousLinearMap.comp_apply, hf, fderiv_negPlaneInvolution, Function.comp_apply]
      rw [apply_coframe_of_isInvertible hinv]
    show IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e (e' s) (φ ∘ negPlaneInvolution) u) (ψ (negPlaneInvolution u) ∈ Ω)
    rw [key]
    exact (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_comp (h4 s) ⟨hc'.1, hc'.2.1, fun _ => hc'.2.2 trivial⟩

end

end HalfTubeInvolutionExtension

namespace TubeModelGeometry
open HalfTubeInvolutionExtension

theorem halfTubeChartsExtend [Fact AdaptedChartFrameProperties] [Fact OrthogonalComplexStructureFacts] : HalfTubeChartsExtend := by
  intro X _ _ _ ι F Ω s k l ε Rm πH πC hl hε H
  have hS := ((Fact.out : AdaptedChartFrameProperties) k).2.2.2.2.2 l ε hl hε
  refine ⟨⟨?_, H.filling_isAdaptedLocalIsometry, ?_, H.filling_eq_iff, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨isOpen_puncturedTubeDomain Rm, hS.1.contDiffOn.mono fun x hx => hx.1, fun x hx => hS.1.isInvertible x hx.1⟩,
      fun u hu => ?_⟩
    by_cases h : -(invTubeRadius / 2) < u 2
    · have hu' : u ∈ halfPuncturedTubeDomain Rm := ⟨hu.1, hu.2, h⟩
      obtain ⟨i, v, hv, hL⟩ := H.adapted_isAdaptedLocalIsometry.2 u hu'
      exact ⟨i, v, hv, frameRelatedGerms_congr_of_eventuallyEq hL
        (Filter.eventually_of_mem ((isOpen_halfPuncturedTubeDomain Rm).mem_nhds hu') fun x hx => extendByInvolution_eq_of_mem_halfPuncturedTubeDomain H hx)⟩
    · have hT : u ∈ HalfTubeInvolutionExtension.belowHalfRadiusDomain Rm := ⟨hu.1, hu.2, by linarith [invTubeRadius_pos]⟩
      have ht := negPlaneInvolution_mem_halfPuncturedTubeDomain hu.1 hu.2 (by linarith [invTubeRadius_pos])
      obtain ⟨i, v, hv, hL⟩ := H.adapted_isAdaptedLocalIsometry.2 (negPlaneInvolution u) ht
      refine ⟨i, v, hv, frameRelatedGerms_congr_of_eventuallyEq (frameRelatedGerms_comp_negPlaneInvolution hL (hS.2.2.2.2 u hu.1).2.2.1 (hS.1.isInvertible _ ht.1))
        (Filter.eventually_of_mem ((isOpen_belowHalfRadiusDomain Rm).mem_nhds hT) fun x hx => extendByInvolution_eq_negPlaneInvolution_of_mem H hx)⟩
  · intro x hx x' hx'
    rw [extendByInvolution_apply, extendByInvolution_apply, H.adapted_eq_iff _ (nonnegHeightRep_mem_halfPuncturedTubeDomain hx) _ (nonnegHeightRep_mem_halfPuncturedTubeDomain hx'), branchedCoverMap_nonnegHeightRep, branchedCoverMap_nonnegHeightRep]
  · intro y hy x hx
    rw [extendByInvolution_apply, H.filling_eq_adapted_iff y hy _ (nonnegHeightRep_mem_halfPuncturedTubeDomain hx), branchedCoverMap_nonnegHeightRep]
  · intro x hx h1
    rw [extendByInvolution_apply]; exact H.adapted_mem_of_one_lt_norm _ (nonnegHeightRep_mem_halfPuncturedTubeDomain hx) (by rwa [norm_evenCoordsToComplex_nonnegHeightRep])
  · intro ρ hρ
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨nonnegHeightRep x, nonnegHeightRep_mem_halfPuncturedTubeDomain hx, (extendByInvolution_apply πH x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx.1, hx.2.1⟩, extendByInvolution_eq_of_mem_halfPuncturedTubeDomain H ⟨hx.1, lt_of_lt_of_le hx.2.1 hρ, hx.2.2⟩⟩

instance instFactHalfTubeChartsExtend [Fact AdaptedChartFrameProperties] [Fact OrthogonalComplexStructureFacts] : Fact HalfTubeChartsExtend :=
  ⟨halfTubeChartsExtend⟩

end TubeModelGeometry
end MonopoleEquations
