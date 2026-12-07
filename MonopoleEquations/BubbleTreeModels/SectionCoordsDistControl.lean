import MonopoleEquations.BubbleTreeModels.ChartIntegralDistBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.SectionCoordsDistControl
open MonopoleEquations.MomentDistControlledDependence

theorem sectionCoordsLocallyDistControlled [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : SectionCoordsLocallyDistControlled := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv hε hF hadm
    x₀ hx₀
  obtain ⟨χ, hχ⟩ := ((Fact.out (p := AtlasPropertiesHold)) 𝒜).exists_isPartitionOfUnity
  set S := D ∩ ball x₀ 1 with hSdef
  have hc := fun a i => exists_dist_chartIntegral_le_mul_dist hS p hF hadm hx₀ hχ a i
  choose Lc hLc using hc
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  obtain ⟨-, hγ, hγF, hχf⟩ := dist_le_mul_dist_components_of_prod hCf
  have hfin : ∀ i, IsBoundedAndNormSubLeMulDist S ({0} : Set RealFourSpace)
      (fun x (_ : RealFourSpace) => ⟪(z x).spinorParameter, (χ0 x i).2.1⟫ + ⟪(z x).curvatureParameter, (χ0 x i).2.2⟫) := fun i =>
    IsBoundedAndNormSubLeMulDist.add (IsBoundedAndNormSubLeMulDist.inner (IsBoundedAndNormSubLeMulDist.of_dist_le_mul_dist hγ hx₀) (IsBoundedAndNormSubLeMulDist.of_dist_le_mul_dist (hχf i).1 hx₀))
      (IsBoundedAndNormSubLeMulDist.inner (IsBoundedAndNormSubLeMulDist.of_dist_le_mul_dist hγF hx₀) (IsBoundedAndNormSubLeMulDist.of_dist_le_mul_dist (hχf i).2 hx₀))
  choose Mf Lf hMf hLf hbf using hfin
  have hsec : ∀ x ∈ D, ∀ i, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).stabilizedSectionCoords 𝒟.metric i =
      (∑ a, ∫ y in 𝒜.chartTarget a, χ a ((𝒜.chart a).symm y) * ⟪((z x).stabilizedSection (B₀.metric 𝒟.metric)).1 a y, (χ0 x i).1 a y⟫ *
        ((B₀.metric 𝒟.metric (z x).time).frame a).volumeDensity y) + (⟪(z x).spinorParameter, (χ0 x i).2.1⟫ + ⟪(z x).curvatureParameter, (χ0 x i).2.2⟫) := by
    intro x hx i
    have okx := hadm x hx
    have hκ : (B₀.1).negativeActionCocycle.IsOrthogonalCocycle :=
      (((Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hS.isAdmissible) : (B₀.1).HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ)).negativeActionCocycle_isOrthogonalCocycle
    have hchiral := ((Fact.out (p := HasSmoothOperations)) ((B₀.metric 𝒟.metric) (z x).time) (𝒟.coupling (z x).time) hS.isAdmissible).isSmoothSection_chiralOperator
      okx.isSolution.isSmoothConfiguration.isConnection okx.isSolution.isSmoothConfiguration.isSmoothSection
    have hcoc : TransitionCocycle.SmoothSectionCalculus ((B₀.metric 𝒟.metric (z x).time).frameGeometry) (B₀.1).negativeActionCocycle (B₀.1).negativeActionCocycle :=
      (Fact.out (p := HasSmoothSectionCalculus)) _ _ _
    have hCF := (hcoc.isSmooth_inner hκ (hcoc.isSmoothSection_indicatorTarget hchiral) (isSmoothSection_of_mem_smoothSections (okx.component_mem i).1.1)).1
    have hpu := ((Fact.out (p := IntegralPropertiesHold)) ((B₀.metric 𝒟.metric (z x).time).frameGeometry)).integral_eq_sum_partitionOfUnity hχ hCF
    have hpu' : ((B₀.metric 𝒟.metric (z x).time).frameGeometry.integral fun a y => ⟪((z x).stabilizedSection (B₀.metric 𝒟.metric)).1 a y, (χ0 x i).1 a y⟫) =
        ∑ a, ∫ y in 𝒜.chartTarget a, χ a ((𝒜.chart a).symm y) * ⟪((z x).stabilizedSection (B₀.metric 𝒟.metric)).1 a y, (χ0 x i).1 a y⟫ *
          ((B₀.metric 𝒟.metric (z x).time).frame a).volumeDensity y := hpu
    rw [show (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).stabilizedSectionCoords 𝒟.metric i =
      ThickeningChoice.spinorParameterInner ((B₀.metric 𝒟.metric) (z x).time) ((z x).stabilizedSection (B₀.metric 𝒟.metric)) (χ0 x i) from rfl, ThickeningChoice.spinorParameterInner, hpu', add_assoc]
    rfl
  have hpt : ∀ x ∈ S, ∀ x' ∈ S, ∀ i, dist ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).stabilizedSectionCoords 𝒟.metric i)
      ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').stabilizedSectionCoords 𝒟.metric i) ≤ (∑ a, Lc a i + Lf i) * dist x x' := by
    intro x hx x' hx' i
    rw [hsec x hx.1 i, hsec x' hx'.1 i, add_mul]
    refine (dist_add_add_le _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.sum_mul]
      exact dist_sum_sum_le_of_le _ fun a _ => hLc a i x hx x' hx'
    · rw [dist_eq_norm]
      exact (hbf i x hx 0 (mem_singleton _)).2 x' hx'
  obtain ⟨L', hL'⟩ := exists_nnreal_dist_controlled_of_dist_le (f := fun y => (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).stabilizedSectionCoords 𝒟.metric) (U := S)
    (L := ∑ i, (∑ a, Lc a i + Lf i)) fun x hx x' hx' => by
      rw [dist_eq_norm, Finset.sum_mul]
      refine (norm_le_sum_abs_coord _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [PiLp.sub_apply, ← Real.dist_eq]
      exact hpt x hx x' hx' i
  exact ⟨L', S, inter_mem_nhdsWithin D (ball_mem_nhds x₀ one_pos), hL'⟩

instance instFactSectionsDifferenceQuotientBounded
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : Fact SectionCoordsLocallyDistControlled :=
  ⟨sectionCoordsLocallyDistControlled⟩

end MonopoleEquations.SectionCoordsDistControl
