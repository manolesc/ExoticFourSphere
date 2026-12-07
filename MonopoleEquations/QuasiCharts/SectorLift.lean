import MonopoleEquations.QuasiCharts.BranchedCoverChartLift
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverChartLift
open TubeModelGeometry

section
variable [Fact BranchedCoverMetricProperties] [Fact ModelDataCompatibility] [Fact IsRadialChange] [Fact ArgumentFormProperties]

theorem isSmoothNear_coverToFillingChart_and_frameChange_eq_one [Fact AdaptedChartFrameProperties] {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (x : RealFourSpace) :
    IsSmoothNear (coverToFillingChart l ε) x ∧ (‖evenCoordsToComplex x‖ < 1 / 16 → frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (fillingFrame l ε) (coverToFillingChart l ε) x = 1) := by
  refine ⟨Filter.Eventually.of_forall fun y => contDiffAt_coverToFillingChart l ε y, fun hs => ?_⟩
  have hz : ‖PlanarFieldEquations.threeHalvesPow (PlanarFieldEquations.planeComplexCoord x)‖ ≤ 1 / 2 := (norm_threeHalvesPow_lt_of_norm_lt (u := evenCoordsToComplex x) hs).le.trans (by norm_num)
  obtain ⟨hσ, hP, hQ⟩ := ((Fact.out : BranchedCoverMetricProperties).2.1 (PlanarFieldEquations.planeComplexCoord x)).2.2 hz
  have hE : (fillingFrame l ε (coverToFillingChart l ε x)).IsInvertible :=
    ((((Fact.out : AdaptedChartFrameProperties) 1).2.2.2.2.2 l ε hl hε).2.1).isInvertible _ (mem_univ _)
  have hfd : fderiv ℝ (coverToFillingChart l ε) x = piLpCLM ![piLpProj ℝ 0, l⁻¹ • piLpProj ℝ 1, piLpProj ℝ 2, ε⁻¹ • piLpProj ℝ 3] := by
    rw [coverToFillingChart_eq]
    exact (hasFDerivAt_toLp_four _ _ _ _ _ _ _ _ (piLpProj ℝ 0 : RealFourSpace →L[ℝ] ℝ).hasFDerivAt
      (((piLpProj ℝ 1 : RealFourSpace →L[ℝ] ℝ).hasFDerivAt).const_mul l⁻¹) (piLpProj ℝ 2 : RealFourSpace →L[ℝ] ℝ).hasFDerivAt
      (((piLpProj ℝ 3 : RealFourSpace →L[ℝ] ℝ).hasFDerivAt).const_mul ε⁻¹)).fderiv
  have h32 : Real.exp (-Real.log (3 / 2)) = 2 / 3 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have key : fderiv ℝ (coverToFillingChart l ε) x ∘L PlanarFieldEquations.branchedCoverMetric.orthonormalFrame x = fillingFrame l ε (coverToFillingChart l ε x) := by
    rw [hfd]
    refine ContinuousLinearMap.ext fun v => ?_
    ext i; fin_cases i <;> simp [PlanarFieldEquations.WarpedMetric.orthonormalFrame, PlanarFieldEquations.WarpedMetric.frameScales, fillingFrame, hσ, hP, hQ, h32]
  show (fillingFrame l ε (coverToFillingChart l ε x)).inverse ∘L fderiv ℝ (coverToFillingChart l ε) x ∘L PlanarFieldEquations.branchedCoverMetric.orthonormalFrame x = 1
  rw [key]; exact hE.inverse_comp_self

theorem coverToFillingChart_deckTransform {k : ℤ} {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {L : DeckPeriodicTubeSolutions.DeckLattice} (hL : IsDeckLattice k l ε L) (a b : ℤ)
    (x : RealFourSpace) : coverToFillingChart l ε (L.deckTransform a b x) = fillingDeckTransformation k a b (coverToFillingChart l ε x) := by
  have hω : cubeRootOfUnity = PlanarFieldEquations.cubeRootOfUnity := (Fact.out : ModelDataCompatibility).2.1
  apply realFourSpace_ext_of_evenCoordsToComplex_eq
  · show PlanarFieldEquations.cubeRootOfUnity ^ a * evenCoordsToComplex x = cubeRootOfUnity ^ a * evenCoordsToComplex x
    rw [hω]
  · show (x 1 + a * L.screwShift) / l = x 1 / l - a * (2 * π * k / 3)
    rw [hL.1]; field_simp; ring
  · show (x 3 + b * L.translationPeriod) / ε = x 3 / ε + b * (2 * π)
    rw [hL.2]; field_simp

end
end BranchedCoverChartLift

namespace TubeModelGeometry
open BranchedCoverChartLift

theorem sectorLiftProperties [Fact ModelDataCompatibility] [Fact IsRadialChange] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] [Fact BranchedCoverMetricProperties] : SectorLiftProperties := by
  intro k l ε hk hl hε
  refine ⟨fun β => ⟨isOpen_slitSector β, fun x hx => ?_⟩, fun x hx => mem_slitSector_and_branchedCoverMap_adaptedChartLift_eq k l ε hx,
    fun L hL x x' hx hx' => ⟨exists_deckTransform_of_branchedCoverMap_eq hk hl hε hL hx hx', ?_⟩,
    fun w hw => exists_branchedCoverMap_adaptedChartLift_eq k hl hε hw, fun x hx hs => fillingGluingMap_fillingChartMap_eq_branchedCoverMap k hk l ε hx hs, isSmoothNear_coverToFillingChart_and_frameChange_eq_one hl hε,
    fun L hL a b x => coverToFillingChart_deckTransform hl hε hL a b x⟩
  · have hpx := evenCoordsToComplex_ne_zero_of_mem_slitSector hx
    have hzx : threeHalvesPowBranch β x ≠ 0 := threeHalvesPowBranch_ne_zero hpx
    refine ⟨((isOpen_slitSector β).eventually_mem hx).mono fun y hy => contDiffAt_adaptedChartLift k l ε hy, ?_, ?_,
      frameChange_adaptedChartLift k hl hε hx, ?_⟩
    · show evenCoordsToComplex _ ≠ 0
      rw [evenCoordsToComplex_adaptedChartLift]; exact modelCoordinateInv_ne_zero hzx
    · rw [evenCoordsToComplex_adaptedChartLift, modelCoordinate_modelCoordinateInv hzx, norm_threeHalvesPowBranch]
    · rw [frameChange_adaptedChartLift k hl hε hx]; exact normalizesComplexStructure_rotation_comp_spinFrameChange β hpx
  · rintro ⟨a, b, rfl⟩
    exact branchedCoverMap_adaptedChartLift_deckTransform hl hε hL hx a b

instance instFactSectorLiftProperties
    [Fact ModelDataCompatibility] [Fact IsRadialChange] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] [Fact BranchedCoverMetricProperties] : Fact SectorLiftProperties :=
  ⟨sectorLiftProperties⟩

end TubeModelGeometry
end MonopoleEquations
