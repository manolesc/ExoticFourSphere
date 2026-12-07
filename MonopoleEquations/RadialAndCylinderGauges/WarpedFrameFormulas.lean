import MonopoleEquations.RadialAndCylinderGauges.WarpedFrameCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WarpedOrthonormalFrame

theorem warpedFrameFormulas_holds : WarpedFrameFormulas := by
  intro m U hs
  refine ⟨orthonormalFrame_isSmoothOn hs, complexCoord_complexEmbedding, contDiff_complexCoord, fun x hx => ⟨volumeDensity_orthonormalFrame hs hx, scalarCurvature_orthonormalFrame hs hx,
    fun A _ _ f hf => ?_, fun i j k => structureCoeff_orthonormalFrame hs hx i j k, fun i => selfDualConnectionForm_orthonormalFrame hs hx i⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [directionalDeriv_orthonormalFrame_comp_complexCoord m f x hf, complexCoord_single] <;> simp [WarpedMetric.frameScales, derivAlongReal, derivAlongImag]

instance instFactWarpedFrameFormulas : Fact WarpedFrameFormulas := ⟨warpedFrameFormulas_holds⟩

end MonopoleEquations
