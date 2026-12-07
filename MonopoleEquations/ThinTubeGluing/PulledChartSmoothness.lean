import MonopoleEquations.ThinTubeGluing.PulledChartDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

variable {x₀ : RealFourSpace} {y : RealFourSpace}

lemma contDiff_translatedCylinderPoint (x₀ : RealFourSpace) : ContDiff ℝ ∞ (translatedCylinderPoint x₀) := contDiff_const.add complexProjection.contDiff

lemma contDiffOn_pulledChart (hx : 3 ≤ threeHalvesRadius x₀) : ContDiffOn ℝ ∞ (pulledChart x₀) (ball 0 1) := by
  have hU : ContDiffOn ℝ ∞ (fun y => twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)) (ball 0 1) :=
    contDiffOn_twoThirdsPowBranch.comp (contDiff_translatedCylinderPoint x₀).contDiffOn (fun y hy => translatedCylinderPoint_mem_branchHalfPlane hx hy)
  have e : pulledChart x₀ = fun y => (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)).re • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      (x₀ 1 + y 1 * (baseCoshRe x₀)⁻¹) • EuclideanSpace.single 1 1 +
      (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)).im • EuclideanSpace.single 2 1 + (x₀ 3 + y 3 * (baseCoshIm x₀)⁻¹) • EuclideanSpace.single 3 1 :=
    funext (pulledChart_eq_sum_single x₀)
  rw [e]
  have c1 : ContDiff ℝ ∞ (fun y : RealFourSpace => x₀ 1 + y 1 * (baseCoshRe x₀)⁻¹) :=
    contDiff_const.add ((EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.mul contDiff_const)
  have c3 : ContDiff ℝ ∞ (fun y : RealFourSpace => x₀ 3 + y 3 * (baseCoshIm x₀)⁻¹) :=
    contDiff_const.add ((EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.mul contDiff_const)
  exact ((((Complex.reCLM.contDiff.comp_contDiffOn hU).smul contDiffOn_const).add
    (c1.contDiffOn.smul contDiffOn_const)).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hU).smul contDiffOn_const)).add (c3.contDiffOn.smul contDiffOn_const)

lemma contDiffOn_chartBranchArg (hx : 3 ≤ threeHalvesRadius x₀) : ContDiffOn ℝ ∞ (chartBranchArg x₀) (ball 0 1) :=
  contDiffOn_branchArg.comp (contDiff_translatedCylinderPoint x₀).contDiffOn (fun y hy => translatedCylinderPoint_mem_branchHalfPlane hx hy)

lemma spinFrameChange_eq (x₀ y : RealFourSpace) : spinFrameChange x₀ y = (quaternionExpJ (chartBranchArg x₀ y / 4), quaternionExpJ (-(chartBranchArg x₀ y / 4)), 1) := by
  rw [spinFrameChange, star_rotationLift_one]; congr 2 <;> ring_nf

lemma contDiffOn_spinFrameChange (hx : 3 ≤ threeHalvesRadius x₀) : ContDiffOn ℝ ∞ (spinFrameChange x₀) (ball 0 1) := by
  have e : spinFrameChange x₀ = fun y => (quaternionExpJ (chartBranchArg x₀ y / 4), quaternionExpJ (-(chartBranchArg x₀ y / 4)), (1 : GaugeAmbientAlgebra 2 2)) := funext (spinFrameChange_eq x₀)
  rw [e]
  have h := contDiffOn_chartBranchArg hx
  exact (contDiff_quaternionExpJ.comp_contDiffOn (h.div_const 4)).prodMk
    ((contDiff_quaternionExpJ.comp_contDiffOn (h.div_const 4).neg).prodMk contDiffOn_const)

lemma spinFrameChange_mem_unitary [Fact FrameChangeActionProperties] (x₀ y : RealFourSpace) : spinFrameChange x₀ y ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrotU, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact Unitary.star_mem (hrotU _ 1 (one_mem _))

lemma orthonormalFrame_isSmoothOn_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, hK, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ⟨(hK ρ).1, hA.contDiffOn.mono (subset_univ _), fun x _ => hA.isInvertible x (mem_univ _)⟩

lemma mapsTo_pulledChart_ball_tube (hx : 3 ≤ threeHalvesRadius x₀) {ρ : ℝ} (hρ : threeHalvesRadius x₀ + 1 < ρ) : MapsTo (pulledChart x₀) (ball 0 1) (tube ρ) :=
  fun y hy => by show threeHalvesRadius _ < ρ; rw [threeHalvesRadius_pulledChart hx hy]; linarith [(norm_translatedCylinderPoint_mem_Ioo (x₀ := x₀) hy).2]

theorem isTransition_pulledChart [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] (hx : 3 ≤ threeHalvesRadius x₀) {ρ : ℝ} (hρ : threeHalvesRadius x₀ + 1 < ρ) :
    IsTransition (complexCoordFrame x₀) (ball 0 1) branchedCoverMetric.orthonormalFrame (tube ρ) (pulledChart x₀) (spinFrameChange x₀) where
  isLocalIsometry :=
    { source_smoothOn := warpedFrame_isSmoothOn _ _ isOpen_ball
      target_smoothOn := orthonormalFrame_isSmoothOn_tube ρ
      contDiffOn := contDiffOn_pulledChart hx
      mapsTo := mapsTo_pulledChart_ball_tube hx hρ
      norm_frameChange_apply := fun y _ v => by
        rw [frameChange_spinFrameChange]; exact ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (norm_quaternionExpJ _) (norm_quaternionExpJ _)).1 v
      fderiv_comp_frame_eq := fun y hy => by rw [(hasFDerivAt_pulledChart hx hy).fderiv]; exact chartFDeriv_comp_complexCoordFrame_eq hx hy }
  contDiffOn := contDiffOn_spinFrameChange hx
  mem_unitary := fun y _ => spinFrameChange_mem_unitary x₀ y
end BranchedChartPullback
end MonopoleEquations
