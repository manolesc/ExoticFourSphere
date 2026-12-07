import MonopoleEquations.RadialAndCylinderGauges.RotationLiftSymmetryNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace BranchedLinearizationKernel

lemma quaternionExpJ_eq_cos_add_sin (α : ℝ) : quaternionExpJ α = Real.cos α • quaternionMk 1 0 0 0 + Real.sin α • quaternionMk 0 0 1 0 := by
  ext <;> simp [quaternionExpJ, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]

lemma contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun α => Real.cos α • quaternionMk 1 0 0 0 + Real.sin α • quaternionMk 0 0 1 0 := funext quaternionExpJ_eq_cos_add_sin
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma contDiff_im : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff

lemma contDiff_rotationLift_torusExp_im [Fact TypeClassificationProperties] (b : ℝ) (y : Fin 4 → ℝ) :
    ContDiff ℝ ∞ fun w : ℂ => rotationLift (b * w.im) (torusExp y w.im) := by
  have htor : ContDiff ℝ ∞ (torusExp y) := ((Fact.out : TypeClassificationProperties).2.2.2.2.2.1 y).1
  unfold rotationLift
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ (htor.comp contDiff_im))
  · exact contDiff_quaternionExpJ.comp ((contDiff_const.mul contDiff_im).neg.div_const _)
  · exact contDiff_quaternionExpJ.comp ((contDiff_const.mul contDiff_im).div_const _)

lemma fieldSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : FieldSpace) : fieldSymmetryAction k (fieldSymmetryAction k' v) = fieldSymmetryAction (k * k') v :=
  (((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v).symm

lemma rotationLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrot, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hrot α h hh

lemma torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htor, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact htor y θ

lemma apply_exp_eq_fieldSymmetryAction_rotationLift [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (v v' : ℂ → FieldSpace)
    (hf : toCylinderFrame v' = fun w => fieldSymmetryAction (1, 1, torusExpIm y w) (toCylinderFrameOfBranched v w)) (w : ℂ) :
    v' (Complex.exp w) = fieldSymmetryAction (rotationLift ((-1 / 3) * w.im) (torusExp y w.im))
      (v (Complex.exp (((2 / 3 : ℝ) : ℂ) * w))) := by
  obtain ⟨-, -, -, -, -, hadd, -⟩ := (Fact.out : FrameChangeActionProperties)
  have h1 := congrFun hf w
  simp only [toCylinderFrame, fieldPullback, toCylinderFrameOfBranched, expTwoThirds, torusExpIm] at h1
  have h2 := congrArg (fieldSymmetryAction (rotationLift (-w.im) 1)) h1
  rw [fieldSymmetryAction_rotationLift_neg_self] at h2
  rw [h2, ← rotationLift_zero, fieldSymmetryAction_mul (rotationLift_one_mem_unitary _) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)),
    fieldSymmetryAction_mul (mul_mem (rotationLift_one_mem_unitary _) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _))) (rotationLift_one_mem_unitary _), ← hadd, ← hadd]
  have e1 : (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  have key : ∀ a b : ℝ, a = b → rotationLift a (torusExp y w.im) = rotationLift b (torusExp y w.im) := fun a b h => h ▸ rfl
  simp only [one_mul, mul_one]
  rw [key _ ((-1 / 3) * w.im) (by ring)]

end BranchedLinearizationKernel
end MonopoleEquations
