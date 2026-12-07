import MonopoleEquations.QuotientGluingModel.SmoothInversePairs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

variable (g : GluingData)
def faceScale : TubeFace → ℂ → ℂ
  | .verticalInvDeck, w => (Real.exp (-g.depth / 2 - neckProfileAtInfinity w) : ℝ)
  | .vertical, w | .verticalDeck, w | .verticalInv, w => (Real.exp (-g.depth / 2 - neckProfileAtZero w) : ℝ)
  | .horizontal, _ | .horizontalNegDeck, _ => (g.expNegDepth : ℂ)
  | .horizontalDeck, w => (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints w
  | .horizontalNeg, w => (g.expNegDepth : ℂ) * cutoffOneSubAtThreePoints w⁻¹ * exp (-(g.twists.radialTwist (logNorm w) / 2 : ℝ) * I)
def faceRotateNeg : TubeFace → ℂ → ℂ
  | .horizontalNeg, w => w * exp (-(g.twists.radialTwist (logNorm w) : ℝ) * I)
  | _, w => w
def faceRotate : TubeFace → ℂ → ℂ
  | .horizontalNeg, w => w * exp ((g.twists.radialTwist (logNorm w) : ℝ) * I)
  | _, w => w

theorem fromNormalized_apply (D : TubeFace) (p : ComplexTwoSpace) : g.fromNormalized D p = mk (faceScale g D) (faceRotateNeg g D) p := by
  cases D <;> refine Prod.ext ?_ ?_ <;> simp only [GluingData.fromNormalized, mk, faceScale, faceRotateNeg] <;> ring

theorem expNegDepth_ne_zero : (g.expNegDepth : ℂ) ≠ 0 := by
  simp only [GluingData.expNegDepth, ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'

theorem contDiffAt_logNorm (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => logNorm w) w :=
  ContDiffAt.log (contDiffAt_norm ℝ hw) (norm_ne_zero_iff.mpr hw)

theorem contDiffAt_ofReal_comp {θ : ℂ → ℝ} {w : ℂ} (h : ContDiffAt ℝ ∞ θ w) :
    ContDiffAt ℝ ∞ (fun w => (θ w : ℂ)) w :=
  ofRealCLM.contDiff.contDiffAt.comp w h

theorem contDiffAt_ofReal_exp_sub {r : ℂ → ℝ} {w : ℂ} (c : ℝ) (h : ContDiffAt ℝ ∞ r w) :
    ContDiffAt ℝ ∞ (fun w => ((Real.exp (c - r w) : ℝ) : ℂ)) w :=
  contDiffAt_ofReal_comp (Real.contDiff_exp.contDiffAt.comp w (contDiffAt_const.sub h))

theorem contDiffAt_exp_mul_I {θ : ℂ → ℝ} {w : ℂ} (h : ContDiffAt ℝ ∞ θ w) :
    ContDiffAt ℝ ∞ (fun w => exp ((θ w : ℂ) * I)) w :=
  ((contDiffAt_ofReal_comp h).mul contDiffAt_const).cexp

theorem contDiffAt_exp_neg_mul_I {θ : ℂ → ℝ} {w : ℂ} (h : ContDiffAt ℝ ∞ θ w) :
    ContDiffAt ℝ ∞ (fun w => exp (-(θ w : ℂ) * I)) w :=
  (((contDiffAt_ofReal_comp h).neg).mul contDiffAt_const).cexp

theorem logNorm_mul_exp_mul_I (w : ℂ) (x : ℝ) : logNorm (w * exp (x * I)) = logNorm w := by
  simp [logNorm, norm_exp_ofReal_mul_I]

theorem logNorm_mul_exp_neg_mul_I (w : ℂ) (x : ℝ) : logNorm (w * exp (-(x : ℂ) * I)) = logNorm w := by
  rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; ring]; exact logNorm_mul_exp_mul_I w _

theorem isSmoothWithInversePair_ofReal_exp {r : ℂ → ℝ} (hr : ∀ w ∈ complZeroOne, ContDiffAt ℝ ∞ r w) :
    IsSmoothWithInversePair (fun w => ((Real.exp (-g.depth / 2 - r w) : ℝ) : ℂ)) id id := by
  refine ⟨fun w hw => ⟨contDiffAt_ofReal_exp_sub _ (hr w hw), ?_, contDiffAt_id, hw, rfl⟩,
    fun w hw => ⟨contDiffAt_id, hw, rfl⟩⟩
  simp only [ne_eq, ofReal_eq_zero]; exact (Real.exp_pos _).ne'

theorem isSmoothWithInversePair_const : IsSmoothWithInversePair (fun _ => (g.expNegDepth : ℂ)) id id :=
  ⟨fun _ hw => ⟨contDiffAt_const, expNegDepth_ne_zero g, contDiffAt_id, hw, rfl⟩, fun _ hw => ⟨contDiffAt_id, hw, rfl⟩⟩

theorem isSmoothWithInversePair_pow_three_div_cutoffOneSub (hP : g.CutoffProfileProperties) : IsSmoothWithInversePair (fun w => (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints w) id id := by
  refine ⟨fun w hw => ⟨?_, div_ne_zero (pow_ne_zero _ (expNegDepth_ne_zero g)) (hP.cutoffOneSub_ne_zero w hw.1 hw.2), contDiffAt_id,
    hw, rfl⟩, fun w hw => ⟨contDiffAt_id, hw, rfl⟩⟩
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.mul ((hP.contDiffAt_cutoffOneSub w hw.1).inv (hP.cutoffOneSub_ne_zero w hw.1 hw.2))

end MonopoleEquations.FaceFoldingNormalization
