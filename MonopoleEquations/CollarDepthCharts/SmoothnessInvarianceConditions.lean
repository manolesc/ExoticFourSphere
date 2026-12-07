import MonopoleEquations.CollarDepthCharts.FoldMap
import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartDeckSymmetry
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isDeckRelated_refl {g : GluingData} (x : RealFourSpace) : IsDeckRelated g x x := ⟨0, 0, 0, by simp [GluingData.torusLattice]⟩

theorem isFoldRelated_symm {g : GluingData} {x y : RealFourSpace} (h : IsFoldRelated g x y) : IsFoldRelated g y x := by
  refine ⟨?_, isReflection_symm h.2⟩
  rw [h.1]; simp

theorem foldMap_eq_of_isFoldRelated {g : GluingData} {x x'' : RealFourSpace} {r : ℂ → ℂ} (hF : IsFoldRelated g x x'') (hr0 : r (secondComplexCoordinate x) = secondComplexCoordinate x'') :
    foldMap r x = x'' := by
  simp only [foldMap]; rw [hr0, ← hF.1]; exact complexPairToRealFourSpace_realFourSpaceToComplexPair x''

theorem isFoldRelated_foldMap {g : GluingData} {r : ℂ → ℂ} {y : RealFourSpace} (h : g.IsReflection (secondComplexCoordinate y) (r (secondComplexCoordinate y))) : IsFoldRelated g y (foldMap r y) := by
  refine ⟨by simp only [foldMap, realFourSpaceToComplexPair_complexPairToRealFourSpace], ?_⟩
  simp only [foldMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hk : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth) (hT : DepthMapProperties a)
include ok

theorem mem_domainAwayFromTube_of_isDeckRelated {x' x'' : RealFourSpace} (hx' : x' ∈ a.domainAwayFromTube) (hd : IsDeckRelated a.constantData.gluing x'' x') : x'' ∈ a.domainAwayFromTube := by
  have hx'Z := domainAwayFromTube_subset_chartCuspComplement ok hx'
  have hZ'' := (ok.relative_estimate.2.1 x' hx'Z x'' (Or.inl (isDeckRelated_symm hd))).1
  have h0 := apply_zero_eq_of_isDeckRelated hd
  obtain ⟨j, k, hz⟩ := exists_secondComplexCoord_eq_add_torusLattice hd
  have hlam : logConformalFactor a.constantData.constants a.constantData.gluing x'' = logConformalFactor a.constantData.constants a.constantData.gluing x' := by
    simp only [logConformalFactor]; rw [hz, (ok.lowest_order_estimate.2.2.2 (secondComplexCoordinate x'') hZ'').1 j k, h0]
  refine ⟨⟨hZ'', ?_, ?_⟩, ?_⟩
  · rw [← h0]; exact hx'.1.2.1
  · rw [hlam]; exact hx'.1.2.2
  · exact fun y hy hrel => hx'.2 y hy (isDeckOrFoldRelated_trans_isDeckRelated hrel hd)

include hS hk hT
theorem exists_smooth_reflection_of_isFoldRelated (s : ℝ) {x x'' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx'' : x'' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x'') :
    ∃ r : ℂ → ℂ, r (secondComplexCoordinate x) = secondComplexCoordinate x'' ∧ IsSmoothNear r (secondComplexCoordinate x) ∧ (∀ᶠ z in 𝓝 (secondComplexCoordinate x), a.constantData.gluing.IsReflection z (r z)) ∧
      IsSmoothNear (a.constantData.foldMap (DeformationData.widthParameter s) r) (a.pathGeometricChart s x) ∧
      ∀ᶠ w in 𝓝 (a.pathGeometricChart s x), a.constantData.foldMap (DeformationData.widthParameter s) r w ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) ∧ ∀ τ τ',
        (τ = a.foldValue s ∧ τ' = a.foldValue s ∨ a.boundConstant + 1 ≤ a.constantData.baseDepth (a.pathGeometricChart s x)) →
        CarriesFrameFunctionAtPoint (a.constantData.frame (DeformationData.widthParameter s) τ) (a.constantData.frame (DeformationData.widthParameter s) τ') (a.constantData.logVolumeRatio (DeformationData.widthParameter s) τ) (a.constantData.logVolumeRatio (DeformationData.widthParameter s) τ')
          (a.constantData.foldMap (DeformationData.widthParameter s) r) (-1) w := by
  obtain ⟨hUG, -, -, -, -, hfold⟩ := (hT s).1 x hx
  obtain ⟨h920, -, hD, -, -⟩ := hfold x'' hx'' hF
  have hz : (realFourSpaceToComplexPair (a.pathGeometricChart s x)).2 = secondComplexCoordinate x := secondComplexCoord_geometricChart ok hS hk s (domainAwayFromTube_subset_chartCuspComplement ok hx)
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := ok.geometricChartProperties.carry_of_isReflection (DeformationData.widthParameter s) (a.foldValue s) (a.foldValue s) (a.pathGeometricChart s x) hUG h920 (secondComplexCoordinate x'')
    (by rw [hz]; exact hF.2) (Or.inr ⟨(hS.2.2.2.2.2.2.2.2.2 s).2.1.1, rfl, by rw [hz]; exact hD⟩)
  rw [hz] at h1 h2 h3
  exact ⟨r, h1, h2, h3, h4, h5⟩

theorem invarianceCondition_of_facts [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] : InvarianceCondition a := by
  intro x hx x' hx' hrel
  have hxZ := domainAwayFromTube_subset_chartCuspComplement ok hx
  rcases hrel with hd | ⟨x'', hF, hd⟩
  · obtain ⟨j, k, m, rfl⟩ := exists_eq_deckTranslation_of_isDeckRelated a.constantData hd
    exact ⟨a.constantData.deckTranslation j k m, 1, rfl, Eventually.of_forall fun y => Or.inl (isDeckRelated_deckTranslation a.constantData j k m y),
      fun s => carriesFrameFunctionAt_deckTranslation ok hS hk hT s j k m hx⟩
  · have hx'' := mem_domainAwayFromTube_of_isDeckRelated ok hx' hd
    obtain ⟨j, k, m, rfl⟩ := exists_eq_deckTranslation_of_isDeckRelated a.constantData hd
    obtain ⟨r, hr0, -, hrR, -, -⟩ := exists_smooth_reflection_of_isFoldRelated ok hS hk hT 0 hx hx'' hF
    have hFx := foldMap_eq_of_isFoldRelated hF hr0
    refine ⟨a.constantData.deckTranslation j k m ∘ foldMap r, -1, ?_, ?_, fun s => ?_⟩
    · show a.constantData.deckTranslation j k m (foldMap r x) = _; rw [hFx]
    · exact (continuous_secondComplexCoord.continuousAt.tendsto.eventually hrR).mono fun y hy =>
        Or.inr ⟨foldMap r y, isFoldRelated_foldMap hy, isDeckRelated_deckTranslation a.constantData j k m _⟩
    · obtain ⟨rs, hr0s, hrss, hrRs, hfos, hCs⟩ := exists_smooth_reflection_of_isFoldRelated ok hS hk hT s hx hx'' hF
      have hwin : a.boundConstant + 1 ≤ a.constantData.baseDepth (a.pathGeometricChart s x) ∨ ((∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = a.foldValue s) ∧
          (∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x'')), a.schedule s t = a.foldValue s)) := by
        obtain ⟨-, -, -, -, -, hfold⟩ := (hT s).1 x hx
        obtain ⟨-, -, -, hw, -⟩ := hfold x'' hx'' hF
        obtain ⟨-, -, -, -, -, hfold''⟩ := (hT s).1 x'' hx''
        obtain ⟨-, -, -, hw'', -⟩ := hfold'' x hx (isFoldRelated_symm hF)
        have hbe : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := by
          show a.constantData.baseData.depth (secondComplexCoordinate (a.pathGeometricChart s x)) = _; rw [secondComplexCoord_geometricChart ok hS hk s hxZ]
        have hbe'' : a.constantData.baseData.depth (secondComplexCoordinate x'') = a.constantData.baseData.depth (secondComplexCoordinate x) :=
          (ok.relative_estimate.2.1 x hxZ x'' (Or.inr ⟨x'', hF, isDeckRelated_refl x''⟩)).2.2.2.1
        rcases hw with hb | hw
        · left; rw [hbe]; exact hb
        rcases hw'' with hb | hw''
        · left; rw [hbe, ← hbe'']; exact hb
        · exact Or.inr ⟨hw, hw''⟩
      have hc1 := carriesFrameFunctionAt_foldMap ok hS hk hT s hx hx'' hF hr0s hrss hrRs hfos hCs hwin
      have hreq : foldMap r =ᶠ[𝓝 x] foldMap rs :=
        (continuous_secondComplexCoord.continuousAt.tendsto.eventually (hrR.and hrRs)).mono fun y h => by
          simp only [foldMap]; rw [isReflection_unique h.1 h.2]
      have hc2 := (Fact.out : CarriesFrameFunctionProperties).congr hc1 hreq
      have hd2 : CarriesFrameFunctionAt (a.pulledBackFrame s) (a.pulledBackFrame s) (a.pulledBackLogVolumeRatio s) (a.pulledBackLogVolumeRatio s) (a.constantData.deckTranslation j k m) 1 (foldMap r x) := by
        rw [hFx]; exact carriesFrameFunctionAt_deckTranslation ok hS hk hT s j k m hx''
      have hinv : ∀ᶠ y in 𝓝 (foldMap r x), (a.pulledBackFrame s y).IsInvertible := by
        rw [hFx]
        filter_upwards [(isOpen_domainAwayFromTube ok).mem_nhds hx''] with y hy
        exact (smoothnessCondition_of_geometricChartProperties ok hS hk hT).2.1 s y hy
      have := (Fact.out : CarriesFrameFunctionProperties).trans hc2 hd2 hinv
      rw [mul_one] at this; exact this

end

theorem one_le_kappa_mul_sqrt_depth : HoldsForAdmissibleData fun a _ => ∃ C₁, a.IsAdmissible C₁ ∧ (0 < a.constantData.kappa → 1 ≤ a.constantData.kappa * √a.depth) := by
  apply HoldsForAdmissibleData.of_eventually_large (N := fun _ κ _ _ _ _ _ _ _ _ _ L => 0 < κ → 1 ≤ κ * √L)
  intro c κ CB Ks C C₁ R C₀ η θ
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop (κ⁻¹ ^ 2)] with L hL hκ
  have h1 : κ⁻¹ ≤ √L := by
    rw [← Real.sqrt_sq (inv_nonneg.2 hκ.le)]; exact Real.sqrt_le_sqrt hL
  have := mul_le_mul_of_nonneg_left h1 hκ.le
  rwa [mul_inv_cancel₀ hκ.ne'] at this

theorem scheduleProperties_and_geometricChartProperties [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] :
    HoldsForAdmissibleData fun a _ => (ScheduleProperties a ∧ DepthMapProperties a) ∧ ∃ C₁, a.IsAdmissible C₁ ∧ (0 < a.constantData.kappa → 1 ≤ a.constantData.kappa * √a.depth) :=
  HoldsForAdmissibleData.and_const (HoldsForAdmissibleData.and_const (P := ScheduleProperties) (Q := DepthMapProperties) (Fact.out : SchedulePropertiesHold) (Fact.out : GeometricChartPropertiesHold)) one_le_kappa_mul_sqrt_depth

end MonopoleEquations.FoldChartDeckSymmetry

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FoldChartDeckSymmetry

theorem smoothnessConditionHolds_of_facts [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] : SmoothnessConditionHolds :=
  scheduleProperties_and_geometricChartProperties.mono fun _ _ _ _ _ ⟨⟨hs, ht⟩, _, ok, hn⟩ => smoothnessCondition_of_geometricChartProperties ok hs (hn ok.constant_bounds.2.2.2.2.2.2.2.2.1) ht

instance instFactSmoothnessConditionHolds [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] : Fact SmoothnessConditionHolds := ⟨smoothnessConditionHolds_of_facts⟩

theorem invarianceConditionHolds_of_facts [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] : InvarianceConditionHolds :=
  scheduleProperties_and_geometricChartProperties.mono fun _ _ _ _ _ ⟨⟨hs, ht⟩, _, ok, hn⟩ => invarianceCondition_of_facts ok hs (hn ok.constant_bounds.2.2.2.2.2.2.2.2.1) ht

instance instFactInvarianceConditionHolds [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact SchedulePropertiesHold]
    [Fact GeometricChartPropertiesHold] : Fact InvarianceConditionHolds := ⟨invarianceConditionHolds_of_facts⟩

end MonopoleEquations.BubbleGluing
