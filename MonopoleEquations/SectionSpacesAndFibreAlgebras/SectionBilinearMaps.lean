import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointwiseBilinearOperators

noncomputable section
namespace MonopoleEquations

theorem coordinateScaleBilinearBounds [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ChartJetNormBound] : CoordinateScaleBilinearBounds := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' W'' _ _ _ κ'' hκ'' σ σ' σ'' hσ hσ' hσ'' Q hQ
    m j hm hj
  obtain ⟨B, hB, hQB⟩ := hQ
  refine ⟨BilinearOperatorBounds.isBoundedBilinear_of_isPointwiseBilinearRepresentedBy (Fact.out : LocalJetEstimates) (Fact.out : ChartJetNormBound) (Fact.out : AtlasShrinkingExists)
    hκ hκ' hσ hσ' hσ'' Q B hB hQB hm hj, ?_⟩
  obtain ⟨C, hC⟩ := BilinearOperatorBounds.isBoundedBilinear_of_isPointwiseBilinearRepresentedBy (Fact.out : LocalJetEstimates) (Fact.out : ChartJetNormBound)
    (Fact.out : AtlasShrinkingExists) hκ' hκ hσ' hσ hσ'' Q.flip _ (BilinearOperatorBounds.isSmooth_flip B hB)
    (BilinearOperatorBounds.isPointwiseBilinearRepresentedBy_flip Q B hQB) hm hj
  refine ⟨C, fun u v => ?_⟩
  have h := hC v u
  rw [LinearMap.flip_apply] at h
  exact h.trans_eq (by ring)

instance instFactSectionBilinearMaps [Fact AtlasShrinkingExists] [Fact LocalJetEstimates]
    [Fact ChartJetNormBound] : Fact CoordinateScaleBilinearBounds := ⟨coordinateScaleBilinearBounds⟩

end MonopoleEquations
