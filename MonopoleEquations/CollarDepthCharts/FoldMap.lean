import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.CollarDepthCharts.GeometricChartDeckEquivariance
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartDeckSymmetry
open MonopoleEquations MonopoleEquations.BubbleGluing

def foldMap (r : ℂ → ℂ) (y : RealFourSpace) : RealFourSpace := complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair y).1, r (secondComplexCoordinate y))

section
variable [Fact OrthogonalComplexStructureFacts]

theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := by
  obtain ⟨L, -, hLs⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have : secondComplexCoordinate = fun y => (L.symm y).2 := by funext y; simp only [secondComplexCoordinate, hLs]
  rw [this]; exact continuous_snd.comp L.symm.continuous

theorem contDiffAt_foldMap {r : ℂ → ℂ} {y : RealFourSpace} (h : ContDiffAt ℝ ∞ r (secondComplexCoordinate y)) : ContDiffAt ℝ ∞ (foldMap r) y := by
  obtain ⟨L, hL, hLs⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have hz : secondComplexCoordinate = fun y => (L.symm y).2 := by funext y; simp only [secondComplexCoordinate, hLs]
  have hF : foldMap r = fun y => L (-(Complex.conjCLE (L.symm y).1), r (L.symm y).2) := by
    funext y; simp only [foldMap, hL, hLs, secondComplexCoordinate, Complex.conjCLE_apply]
  rw [hF]
  have h1 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => -(Complex.conjCLE (L.symm y).1)) y :=
    ((Complex.conjCLE.contDiff.comp (contDiff_fst.comp L.symm.contDiff)).neg).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => r (L.symm y).2) y := by
    have h0 : ContDiffAt ℝ ∞ r ((fun y : RealFourSpace => (L.symm y).2) y) := by rw [← hz]; exact h
    have := h0.comp y (contDiff_snd.comp L.symm.contDiff).contDiffAt; exact this
  have := L.contDiff.contDiffAt.comp y (h1.prodMk h2); exact this

variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hk : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth) (hT : DepthMapProperties a)
include ok hS hk hT

theorem carriesFrameFunctionAt_foldMap (s : ℝ) {x x'' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx'' : x'' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x'')
    {r : ℂ → ℂ} (hr0 : r (secondComplexCoordinate x) = secondComplexCoordinate x'') (hrs : IsSmoothNear r (secondComplexCoordinate x)) (hrR : ∀ᶠ z in 𝓝 (secondComplexCoordinate x), a.constantData.gluing.IsReflection z (r z))
    (hfo : IsSmoothNear (a.constantData.foldMap (DeformationData.widthParameter s) r) (a.pathGeometricChart s x))
    (hC : ∀ᶠ w in 𝓝 (a.pathGeometricChart s x), a.constantData.foldMap (DeformationData.widthParameter s) r w ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) ∧ ∀ τ τ',
      (τ = a.foldValue s ∧ τ' = a.foldValue s ∨ a.boundConstant + 1 ≤ a.constantData.baseDepth (a.pathGeometricChart s x)) →
      CarriesFrameFunctionAtPoint (a.constantData.frame (DeformationData.widthParameter s) τ) (a.constantData.frame (DeformationData.widthParameter s) τ') (a.constantData.logVolumeRatio (DeformationData.widthParameter s) τ) (a.constantData.logVolumeRatio (DeformationData.widthParameter s) τ')
        (a.constantData.foldMap (DeformationData.widthParameter s) r) (-1) w)
    (hwin : a.boundConstant + 1 ≤ a.constantData.baseDepth (a.pathGeometricChart s x) ∨ ((∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = a.foldValue s) ∧
      (∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x'')), a.schedule s t = a.foldValue s))) :
    CarriesFrameFunctionAt (a.pulledBackFrame s) (a.pulledBackFrame s) (a.pulledBackLogVolumeRatio s) (a.pulledBackLogVolumeRatio s) (foldMap r) (-1) x := by
  have hxZ := domainAwayFromTube_subset_chartCuspComplement ok hx
  have hRy : ∀ᶠ y in 𝓝 x, a.constantData.gluing.IsReflection (secondComplexCoordinate y) (r (secondComplexCoordinate y)) := continuous_secondComplexCoord.continuousAt.tendsto.eventually hrR
  have hsmF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (foldMap r) y :=
    (continuous_secondComplexCoord.continuousAt.tendsto.eventually hrs).mono fun y h => contDiffAt_foldMap h
  have hFx : foldMap r x = x'' := by
    simp only [foldMap]; rw [hr0, ← hF.1]; exact complexPairToRealFourSpace_realFourSpaceToComplexPair x''
  have hFc : ContinuousAt (foldMap r) x := hsmF.self_of_nhds.continuousAt
  have hFUA : ∀ᶠ y in 𝓝 x, foldMap r y ∈ a.domainAwayFromTube := by
    apply hFc.preimage_mem_nhds; rw [hFx]; exact (isOpen_domainAwayFromTube ok).mem_nhds hx''
  have hΘc : ContinuousAt (a.pathGeometricChart s) x := (contDiffAt_geometricChart ok hS hk s hxZ).continuousAt
  have hcomm0 := (((hT s).1 x hx).2.2.2.2.2 x'' hx'' hF).2.2.2.2 r
  have hcomm : ∀ᶠ y in 𝓝 x, a.pathGeometricChart s (foldMap r y) = a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y) :=
    (hcomm0.and hRy).mono fun y h => h.1 h.2
  have hcommN := hcomm.eventually_nhds
  have hfoN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (a.constantData.foldMap (DeformationData.widthParameter s) r) (a.pathGeometricChart s y) := hΘc.tendsto.eventually hfo
  have hCN := hΘc.tendsto.eventually hC
  have hfx : a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s x) = a.pathGeometricChart s x'' := by rw [← hcomm.self_of_nhds, hFx]
  have hτ : ∀ᶠ y in 𝓝 x, (a.schedule s (BubblingData.height (a.pathGeometricChart s y)) = a.foldValue s ∧
      a.schedule s (BubblingData.height (a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y))) = a.foldValue s) ∨ a.boundConstant + 1 ≤ a.constantData.baseDepth (a.pathGeometricChart s x) := by
    rcases hwin with hb | ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ => Or.inr hb
    · have hah : Continuous BubblingData.height := (contDiff_height ok hS hk).continuous
      have c1 : ContinuousAt (fun y => BubblingData.height (a.pathGeometricChart s y)) x := hah.continuousAt.comp hΘc
      have c2 : ContinuousAt (fun y => BubblingData.height (a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y))) x :=
        hah.continuousAt.comp (hfo.self_of_nhds.continuousAt.comp hΘc)
      rw [← hfx] at h2
      exact ((c1.tendsto.eventually h1).and (c2.tendsto.eventually h2)).mono fun y h => Or.inl h
  refine ⟨hsmF, ?_⟩
  filter_upwards [hRy, hcommN, hcomm, hfoN, hCN, hFUA, hsmF, hτ, (isOpen_domainAwayFromTube ok).mem_nhds hx] with
    y _ hcN hc hfoy hCy hFy hsmy hτy hy
  have hyZ := domainAwayFromTube_subset_chartCuspComplement ok hy
  have hFZ := domainAwayFromTube_subset_chartCuspComplement ok hFy
  have hCP := hCy.2 (a.schedule s (BubblingData.height (a.pathGeometricChart s y))) (a.schedule s (BubblingData.height (a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y))))
    (by rcases hτy with h | h; exacts [Or.inl h, Or.inr h])
  have hE' : (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s (foldMap r y))).IsInvertible := by
    rw [hc]; exact (ok.geometricChartProperties.frame_isSmoothNear _ _ _ hCy.1).2.2
  have hchg := frameChangeDerivative_pullbackFrame (E := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (differentiableAt_geometricChart ok hS hk s hyZ) (differentiableAt_geometricChart ok hS hk s hFZ)
    (hsmy.differentiableAt (by simp)) (hfoy.differentiableAt (by simp)) hcN (isInvertible_fderiv_geometricChart ok hS hk s hyZ)
    (isInvertible_fderiv_geometricChart ok hS hk s hFZ) hE'
  rw [frameChangeDerivative_congr (E := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (E' := a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s))
    (F := a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y))))
    (F' := a.constantData.frame (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y))))) rfl rfl] at hchg
  have h1 : a.pulledBackLogVolumeRatio s y = a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s y))) (a.pathGeometricChart s y) := rfl
  have h2 : a.pulledBackLogVolumeRatio s (foldMap r y) = a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y))))
      (a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y)) := by
    show a.constantData.logVolumeRatio (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s (foldMap r y)))) (a.pathGeometricChart s (foldMap r y)) = _
    rw [hc]
  have : CarriesFrameFunctionAtPoint (pullbackFrame (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s)) (pullbackFrame (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s))
      (a.pulledBackLogVolumeRatio s) (a.pulledBackLogVolumeRatio s) (foldMap r) (-1) y := carriesFrameFunctionAtPoint_pullbackFrame hchg h1 h2 hCP
  exact this

end
end MonopoleEquations.FoldChartDeckSymmetry
