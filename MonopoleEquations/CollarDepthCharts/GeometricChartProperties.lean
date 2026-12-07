import MonopoleEquations.CollarDepthCharts.FoldRelatedReflection
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GeometricChartDepth
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem geometricChartProperties_of_isAdmissible (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hH : CollarHeightSpec)
    (hN : LargeParameterInequalities a.constantData.constants.lengthOffset a.constantData.kappa a.boundConstant C₁ a.constantData.gluing.depth) : DepthMapProperties a := by
  intro s
  refine ⟨fun x hx => ⟨geometricChart_mem_gluingRegion ok hS hH hN s hx, (isSmoothNear_geometricChart_and_fderiv_isInvertible ok hS hN s hx.1.1).1, (isSmoothNear_geometricChart_and_fderiv_isInvertible ok hS hN s hx.1.1).2,
    height_geometricChart_eq_of_le ok hS hN s hx.1.1, exists_deckTranslation_geometricChart_of_isDeckRelated ok hS hN s hx.1.1, fun x' hx' hF =>
      ⟨(shiftedHeight_gt_and_height_gt_of_isFoldRelated ok hS hH hN s hx hx' hF).1, (shiftedHeight_gt_and_height_gt_of_isFoldRelated ok hS hH hN s hx hx' hF).2.1,
        secondComplexCoord_ne_of_isFoldRelated ok hS hH hN hx hx' hF, schedule_eventually_eq_foldValue_of_isFoldRelated ok hS hH hN s hx hx' hF,
        geometricChart_reflection_eq_foldMap_of_isFoldRelated ok hS hH hN s hx hx' hF⟩⟩, fun x hx => height_lower_bound_and_shiftedHeight_le_of_mem_innerRegion ok hS hN s hx⟩

end MonopoleEquations.GeometricChartDepth

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GeometricChartDepth

theorem geometricChartProperties_hold [Fact SchedulePropertiesHold] [Fact CollarHeightSpec] : GeometricChartPropertiesHold := by
  have hnum := HoldsForAdmissibleData.of_eventually_large (N := fun c κ CB _ _ C₁ _ _ _ _ _ L => 0 < κ → LargeParameterInequalities c.lengthOffset κ CB C₁ L)
    (fun c κ CB _ _ C₁ _ _ _ _ => Eventually.of_forall fun _ => by
      by_cases hκ : 0 < κ
      · exact (eventually_largeParameterInequalities c.lengthOffset κ CB C₁ hκ).mono fun L hL _ => hL
      · exact Eventually.of_forall fun L h => absurd h hκ)
  have h := HoldsForAdmissibleData.and_const (Fact.out : SchedulePropertiesHold) hnum
  exact HoldsForAdmissibleData.mono h fun a _ _ _ _ hP => by
    obtain ⟨hS, C₂, hadm₂, hN⟩ := hP
    exact geometricChartProperties_of_isAdmissible a C₂ hadm₂ hS (Fact.out : CollarHeightSpec) (hN hadm₂.constant_bounds.2.2.2.2.2.2.2.2.1)

instance instFactGeometricChartPropertiesHold [Fact SchedulePropertiesHold] [Fact CollarHeightSpec] : Fact GeometricChartPropertiesHold := ⟨geometricChartProperties_hold⟩

end MonopoleEquations.BubbleGluing
