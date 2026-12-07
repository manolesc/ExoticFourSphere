import MonopoleEquations.RadialAndCylinderGauges.BranchedFrameComponentSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedFrameRegularity
open PlanarFieldEquations

theorem contDiff_complexExp : ContDiff ℝ ∞ Complex.exp :=
  (Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ

theorem contDiff_expTwoThirds : ContDiff ℝ ∞ expTwoThirds := contDiff_complexExp.comp (contDiff_const.mul contDiff_id)

variable [Fact LeftHalfPlaneExpBoundCalculus] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact GaugeActionCoordFormulas]

theorem contDiff_torusExpIm (y : Fin 4 → ℝ) : ContDiff ℝ ∞ (torusExpIm y) := contDiffOn_univ.1 ((Fact.out : TorusGaugeCylinderProperties) y).2.1.contDiffOn

theorem contDiff_and_expBounded_adjointAction_torusExpIm (s₀ : ℝ) (y : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (fun w => InfinitesimalGaugeAlgebra.adjointAction (torusExpIm y w)) ∧ ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w => InfinitesimalGaugeAlgebra.adjointAction (torusExpIm y w)) := by
  have hT := contDiff_torusExpIm y
  obtain ⟨C1, h1⟩ := expBoundedOnLeftHalfPlane_torusExp_im s₀ y
  have h1' : ExpBoundedOnLeftHalfPlane 0 s₀ C1 (torusExpIm y) := h1
  obtain ⟨C2, h2⟩ := expBoundedOnLeftHalfPlane_linear hT h1' starCLM
  have hS : ContDiff ℝ ∞ (fun w => starCLM (torusExpIm y w)) := starCLM.contDiff.comp hT
  obtain ⟨C3, h3⟩ := expBoundedOnLeftHalfPlane_bilinear (g := fun w => starCLM (torusExpIm y w)) hT hS h1' h2 skewPartMulLeftRight
  rw [show (0 : ℝ) + 0 = 0 by norm_num] at h3
  exact ⟨(skewPartMulLeftRight.contDiff.comp hT).clm_apply hS, C3, h3⟩

theorem contDiff_and_expBounded_positiveAction_rotationLift (s₀ : ℝ) (y : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (fun w : ℂ => bifundamentalDoubletFirstRep.positiveAction (rotationLift (1 / 3 * w.im) (torusExp y w.im))) ∧
    ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w : ℂ => bifundamentalDoubletFirstRep.positiveAction (rotationLift (1 / 3 * w.im) (torusExp y w.im))) := by
  have hR : ContDiff ℝ ∞ (fun w : ℂ => rotationLift (1 / 3 * w.im) (torusExp y w.im)) := by
    have hi : ContDiff ℝ ∞ (fun w : ℂ => 1 / 3 * w.im) := contDiff_const.mul Complex.imCLM.contDiff
    exact (contDiff_quaternionExpJ_comp (hi.neg.div_const 2)).prodMk ((contDiff_quaternionExpJ_comp (hi.div_const 2)).prodMk (contDiff_torusExpIm y))
  have hX : ContDiff ℝ ∞ (fun w : ℂ => fieldSymmetryAction (rotationLift (1 / 3 * w.im) (torusExp y w.im))) := SymmetryGroupAction.contDiff_fieldSymmetryAction.comp hR
  obtain ⟨C1, h1⟩ := expBoundedOnLeftHalfPlane_fieldSymmetryAction_rotationLift s₀ (1 / 3) y
  obtain ⟨C2, h2⟩ := expBoundedOnLeftHalfPlane_linear hX h1 matterBlock
  have e : (fun w : ℂ => matterBlock (fieldSymmetryAction (rotationLift (1 / 3 * w.im) (torusExp y w.im)))) =
      fun w : ℂ => bifundamentalDoubletFirstRep.positiveAction (rotationLift (1 / 3 * w.im) (torusExp y w.im)) := by
    funext w; exact matterBlock_fieldSymmetryAction _
  rw [e] at h2
  refine ⟨?_, C2, h2⟩
  rw [← e]; exact matterBlock.contDiff.comp hX

end BranchedFrameRegularity
end MonopoleEquations
