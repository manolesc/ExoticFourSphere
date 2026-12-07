import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.ThinTubeGluing.IneffectiveKernelCentralSigns
import MonopoleEquations.ThinTubeGluing.TubeAndBoxCompactness
import MonopoleEquations.ThinTubeGluing.BranchedCoverMetricFrame
import MonopoleEquations.ThinTubeGluing.DeckTransformFundamentalCell
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions ModelTubeGeometry

theorem coverCoordinateDeckProperties_holds [Fact BranchedCoverMetricProperties] [Fact FrameChangeActionProperties] : CoverCoordinateDeckProperties := by
  have hM : BranchedCoverMetricProperties := Fact.out
  have hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := fun u => (hM.2.1 u).1
  have hC := hM.2.2.1
  exact ⟨branchedCoverMetric_orthonormalFrame_isSmoothOn hM.1, fun x => ⟨branchedCoverMetric_orthonormalFrame_volumeDensity hM.1 x, branchedCoverMetric_volumeDensity_pos hM.1 _⟩, continuous_branchedCoverMetric_volumeDensity_complexCoord hM.1, continuous_threeHalvesRadius hZ,
    contDiffOn_threeHalvesRadius hZ, fun x => ⟨threeHalvesRadius_apply hZ x, threeHalvesRadius_nonneg x, ofCoords_complexCoord x⟩,
    fun u δ μ => ⟨complexCoord_ofCoords u δ μ, ofCoords_apply_one u δ μ, ofCoords_apply_three u δ μ⟩, ofCoords_zero_zero, contDiff_complexCoord, contDiff_ofCoords,
    fun ρ => ⟨isOpen_tube hZ ρ, convex_tube hZ ρ⟩,
    fun a ρ => ⟨isCompact_box hZ a ρ, convex_box hZ a ρ,
      fun a' ρ' ρ'' ha h1 h2 => compactNesting_box_box_tube hZ a ρ a' ρ' ρ'' ha h1 h2⟩,
    fun a ρ₁ ρ₂ => ⟨isCompact_annularBox hZ a ρ₁ ρ₂,
      fun a' ρ₁' ρ₂' U ha h1 h2 hU hs => compactNesting_annularBox hZ a ρ₁ ρ₂ a' ρ₁' ρ₂' U ha h1 h2 hU hs⟩,
    cubeRootOfUnity_pow_three, norm_cubeRootOfUnity, deckLattice_properties hZ hC, ineffectiveKernel_properties⟩

instance instFactCoverCoordinateDeckProperties [Fact BranchedCoverMetricProperties] [Fact FrameChangeActionProperties] : Fact CoverCoordinateDeckProperties :=
  ⟨coverCoordinateDeckProperties_holds⟩

end MonopoleEquations
