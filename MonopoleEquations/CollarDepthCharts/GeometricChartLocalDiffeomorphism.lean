import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.CollarDepthCharts.ComplexPairFrameChange
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartDeckSymmetry
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hk : 1 ≤ a.constantData.kappa * √a.constantData.gluing.depth)
include ok

theorem domainAwayFromTube_subset_chartCuspComplement : a.domainAwayFromTube ⊆ chartCuspComplement a.constantData.gluing := fun _ hx => hx.1.1
theorem isOpen_domainAwayFromTube : IsOpen a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1

theorem kappa_le_one_div_ten_pow_six : a.constantData.kappa ≤ 1 / 10 ^ 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := ok.constant_bounds
  linarith

theorem widthExponent_widthParameter_nonneg (hS : ScheduleProperties a) (s : ℝ) : 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) := (hS.2.2.2.2.2.2.2.2.2 s).1

include hk hS
theorem geometricChart_preserves_coord_and_orientation {s : ℝ} {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x ∧ (fderiv ℝ (a.pathGeometricChart s) x).IsInvertible ∧ 0 < (fderiv ℝ (a.pathGeometricChart s) x).det ∧
      (∀ x', IsDeckRelated a.constantData.gluing x x' → a.pathGeometricChart s x' = a.pathGeometricChart s x + (x' - x)) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := ((ok.depth_estimate a.stepFunctions a.constantData.kappa hk (kappa_le_one_div_ten_pow_six ok)).2.2 _ (widthExponent_widthParameter_nonneg ok hS s)).2 x hx
  exact ⟨h1, h2, h3, h5⟩

theorem contDiffAt_geometricChart_uncurry (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => a.pathGeometricChart z.1 z.2) (s, x) := by
  obtain ⟨hZ, hsm, -⟩ := ok.depth_estimate a.stepFunctions a.constantData.kappa hk (kappa_le_one_div_ten_pow_six ok)
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × RealFourSpace => geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa p.1 p.2)
      (a.constantData.widthExponent (DeformationData.widthParameter s), x) :=
    hsm.contDiffAt ((isOpen_univ.prod hZ).mem_nhds ⟨mem_univ _, hx⟩)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => (a.constantData.widthExponent (DeformationData.widthParameter z.1), z.2)) (s, x) :=
    ((hS.2.2.2.2.2.2.2.1.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have := h1.comp (s, x) h2
  exact this

theorem contDiffAt_geometricChart (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) : ContDiffAt ℝ ∞ (a.pathGeometricChart s) x := by
  have h2 : ContDiffAt ℝ ∞ (fun x' : RealFourSpace => ((s, x') : ℝ × RealFourSpace)) x := contDiffAt_const.prodMk contDiffAt_id
  have := (contDiffAt_geometricChart_uncurry ok hS hk s hx).comp x h2
  exact this

theorem differentiableAt_geometricChart (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) : DifferentiableAt ℝ (a.pathGeometricChart s) x :=
  (contDiffAt_geometricChart ok hS hk s hx).differentiableAt (by simp)

theorem isInvertible_fderiv_geometricChart (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) : (fderiv ℝ (a.pathGeometricChart s) x).IsInvertible :=
  (geometricChart_preserves_coord_and_orientation ok hS hk (s := s) hx).2.1

theorem det_fderiv_geometricChart_pos (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) : 0 < (fderiv ℝ (a.pathGeometricChart s) x).det :=
  (geometricChart_preserves_coord_and_orientation ok hS hk (s := s) hx).2.2.1

theorem secondComplexCoord_geometricChart (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) : secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x :=
  (geometricChart_preserves_coord_and_orientation ok hS hk (s := s) hx).1

theorem contDiff_height : ContDiff ℝ ∞ BubblingData.height := by
  have : BubblingData.height = fun x : RealFourSpace => -(piLpProj ℝ (0 : Fin 4) x) := by ext x; simp [BubblingData.height]
  rw [this]; exact (piLpProj ℝ (0 : Fin 4)).contDiff.neg

theorem contDiffAt_parameters_geometricChart (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => ((DeformationData.widthParameter z.1, a.schedule z.1 (BubblingData.height (a.pathGeometricChart z.1 z.2))), a.pathGeometricChart z.1 z.2)) (s, x) := by
  have hΘ := contDiffAt_geometricChart_uncurry ok hS hk s hx
  have hah : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => BubblingData.height (a.pathGeometricChart z.1 z.2)) (s, x) := by
    have := (contDiff_height ok hS hk).contDiffAt.comp (s, x) hΘ; exact this
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => (z.1, BubblingData.height (a.pathGeometricChart z.1 z.2))) (s, x) := contDiffAt_fst.prodMk hah
  have hsg0 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => a.schedule z.1 z.2) := hS.2.2.2.2.2.2.1
  have hsg : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => a.schedule z.1 (BubblingData.height (a.pathGeometricChart z.1 z.2))) (s, x) := by
    have := hsg0.contDiffAt.comp (s, x) hp; exact this
  have hpp0 : ContDiff ℝ ∞ DeformationData.widthParameter := hS.1
  have hpp : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => DeformationData.widthParameter z.1) (s, x) := by
    have := hpp0.contDiffAt.comp (s, x) contDiffAt_fst; exact this
  exact (hpp.prodMk hsg).prodMk hΘ

theorem contDiffAt_fderiv_geometricChart (s : ℝ) {x : RealFourSpace} (hx : x ∈ chartCuspComplement a.constantData.gluing) :
    ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => fderiv ℝ (a.pathGeometricChart z.1) z.2) (s, x) := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × RealFourSpace) (x' : RealFourSpace) => a.pathGeometricChart z.1 x') ((s, x), x) :=
    by have h2 : ContDiffAt ℝ ∞ (fun p : (ℝ × RealFourSpace) × RealFourSpace => ((p.1.1, p.2) : ℝ × RealFourSpace)) ((s, x), x) :=
         contDiffAt_fst.fst.prodMk contDiffAt_snd
       have := (contDiffAt_geometricChart_uncurry ok hS hk s hx).comp ((s, x), x) h2
       exact this
  exact ContDiffAt.fderiv (f := fun (z : ℝ × RealFourSpace) (x' : RealFourSpace) => a.pathGeometricChart z.1 x') (g := Prod.snd) h
    contDiffAt_snd (by simp)

theorem smoothnessCondition_of_geometricChartProperties (hT : DepthMapProperties a) : SmoothnessCondition a := by
  have hUG : ∀ s, ∀ x ∈ a.domainAwayFromTube, a.pathGeometricChart s x ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) := fun s x hx => ((hT s).1 x hx).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨-, hx⟩
    have hxZ := domainAwayFromTube_subset_chartCuspComplement ok hx
    have hK := (ok.geometricChartProperties.frame_isSmoothNear (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (a.pathGeometricChart s x) (hUG s x hx)).1.self_of_nhds
    have hE : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace =>
        a.constantData.frame (DeformationData.widthParameter z.1) (a.schedule z.1 (BubblingData.height (a.pathGeometricChart z.1 z.2))) (a.pathGeometricChart z.1 z.2)) (s, x) := by
      have := hK.comp (s, x) (contDiffAt_parameters_geometricChart ok hS hk s hxZ); exact this
    obtain ⟨u, hu⟩ := isInvertible_fderiv_geometricChart ok hS hk s hxZ
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ (a.pathGeometricChart s) x) :=
      hu ▸ contDiffAt_map_inverse u
    have hI : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => (fderiv ℝ (a.pathGeometricChart z.1) z.2).inverse) (s, x) := by
      have := hinv.comp (s, x) (contDiffAt_fderiv_geometricChart ok hS hk s hxZ); exact this
    have := hI.clm_comp hE
    exact this.contDiffWithinAt
  · intro s x hx
    exact isInvertible_comp (isInvertible_inverse (isInvertible_fderiv_geometricChart ok hS hk s (domainAwayFromTube_subset_chartCuspComplement ok hx)))
      (ok.geometricChartProperties.frame_isSmoothNear _ _ _ (hUG s x hx)).2.2
  · rintro ⟨s, x⟩ ⟨-, hx⟩
    have hxZ := domainAwayFromTube_subset_chartCuspComplement ok hx
    have hK := (ok.geometricChartProperties.frame_isSmoothNear (DeformationData.widthParameter s) (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (a.pathGeometricChart s x) (hUG s x hx)).2.1.self_of_nhds
    have hE : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace =>
        a.constantData.logVolumeRatio (DeformationData.widthParameter z.1) (a.schedule z.1 (BubblingData.height (a.pathGeometricChart z.1 z.2))) (a.pathGeometricChart z.1 z.2)) (s, x) := by
      have := hK.comp (s, x) (contDiffAt_parameters_geometricChart ok hS hk s hxZ); exact this
    exact hE.contDiffWithinAt
  · intro s x hx
    refine ⟨?_, ?_⟩
    · filter_upwards [(isOpen_domainAwayFromTube ok).mem_nhds hx] with y hy
      exact frameChangeDerivative_pullbackFrame_self (isInvertible_fderiv_geometricChart ok hS hk s (domainAwayFromTube_subset_chartCuspComplement ok hy)) (ok.geometricChartProperties.frame_isSmoothNear _ _ _ (hUG s y hy)).2.2
    · exact volumeDensity_pullbackFrame (isInvertible_fderiv_geometricChart ok hS hk s (domainAwayFromTube_subset_chartCuspComplement ok hx)) (det_fderiv_geometricChart_pos ok hS hk s (domainAwayFromTube_subset_chartCuspComplement ok hx))

end
end MonopoleEquations.FoldChartDeckSymmetry
