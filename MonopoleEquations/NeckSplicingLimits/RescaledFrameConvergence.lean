import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledFrameConvergence

theorem tendsto_frame_apply_of_tendstoSmoothLocally (hA : TendstoSmoothLocallyClosureProperties) {ι : Type} (l : Ultrafilter ι) (U : Set RealFourSpace) (e : ι → Frame)
    (e₀ : Frame) (he : TendstoSmoothLocally (l : Filter ι) U e e₀) (b : RealFourSpace) (hb : b ∈ U) (y : ι → RealFourSpace)
    (hy : Tendsto y l (𝓝 b)) : Tendsto (fun n => e n (y n)) l (𝓝 (e₀ b)) :=
  (hA ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) ℝ ℝ l U).2.2.2.2.2.2.2.2.2 e e₀ y b he hb hy

theorem tendsto_clm_apply {ι : Type} {l : Filter ι} {f : ι → RealFourSpace →L[ℝ] RealFourSpace} {f₀ : RealFourSpace →L[ℝ] RealFourSpace} {x : ι → RealFourSpace}
    {x₀ : RealFourSpace} (hf : Tendsto f l (𝓝 f₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => f n (x n)) l (𝓝 (f₀ x₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, x₀)).comp (hf.prodMk_nhds hx)

theorem tendsto_apply_rescalingMap_leftRightMulCLM (hA : TendstoSmoothLocallyClosureProperties) {ι : Type} (l : Ultrafilter ι) (U : Set RealFourSpace) (e : ι → Frame)
    (e₀ : Frame) (he : TendstoSmoothLocally (l : Filter ι) U e e₀) (b : RealFourSpace) (hb : b ∈ U) (zc : ι → RealFourSpace)
    (hz : Tendsto zc l (𝓝 b)) (lam : ι → ℝ) (hl : Tendsto lam l (𝓝 0)) (pq : ℍ × ℍ)
    (Y θ : ι → RealFourSpace) (Y₀ θ₀ : RealFourSpace) (hY : Tendsto Y l (𝓝 Y₀)) (hθ : Tendsto θ l (𝓝 θ₀)) :
    Tendsto (fun n => e n (rescalingMap (e n) (zc n) (lam n) pq (Y n)) (leftRightMulCLM (star pq.1) (star pq.2) (θ n))) l
      (𝓝 (frameLeftRightMulConj e₀ b pq θ₀)) := by
  have hO : Continuous (leftRightMulCLM (star pq.1) (star pq.2)) := ContinuousLinearMap.continuous _
  have h1 := tendsto_frame_apply_of_tendstoSmoothLocally hA l U e e₀ he b hb zc hz
  have h2 := tendsto_clm_apply h1 ((hO.tendsto Y₀).comp hY)
  have hy : Tendsto (fun n => rescalingMap (e n) (zc n) (lam n) pq (Y n)) l (𝓝 b) := by
    have := hz.add (hl.smul h2)
    simpa [rescalingMap] using this
  have h3 := tendsto_frame_apply_of_tendstoSmoothLocally hA l U e e₀ he b hb _ hy
  have h4 := tendsto_clm_apply h3 ((hO.tendsto θ₀).comp hθ)
  simpa [frameLeftRightMulConj] using h4

theorem injective_of_isInvertible_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) (h : (f.comp g).IsInvertible) : Function.Injective f := by
  obtain ⟨M, hM⟩ := h
  have hs : Function.Surjective f := by
    intro x
    refine ⟨g (M.symm x), ?_⟩
    rw [← ContinuousLinearMap.comp_apply, ← hM]
    simp
  exact (LinearMap.injective_iff_surjective (f := (f : RealFourSpace →ₗ[ℝ] RealFourSpace))).mpr hs

end RescaledFrameConvergence
