import MonopoleEquations.ExponentialDecay.ExpWeightedCompositionBounds
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

def connectionComponent (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def matterComponent : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace

lemma connectionComponent_apply (i : Fin 4) (x : FieldSpace) : connectionComponent i x = x.fst i := rfl
lemma matterComponent_apply (x : FieldSpace) : matterComponent x = x.snd := rfl

lemma quaternionExpJ_mul_neg (α : ℝ) : quaternionExpJ α * quaternionExpJ (-α) = 1 := by
  ext <;> simp [quaternionExpJ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    nlinarith [Real.cos_sq_add_sin_sq α]

lemma quaternionMul_quaternionExpJ_inv_cancel (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (α : ℝ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ α) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-α)) v) = v := by
  have h1 := hV.quaternionMul_mul (quaternionExpJ α) (quaternionExpJ (-α))
  rw [quaternionExpJ_mul_neg, hV.quaternionMul_one] at h1
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) h1
  simpa using this.symm

lemma complex_exp_re (w : ℂ) : (Complex.exp w).re = Real.exp w.re * Real.cos w.im := Complex.exp_re w
lemma complex_exp_im (w : ℂ) : (Complex.exp w).im = Real.exp w.re * Real.sin w.im := Complex.exp_im w

lemma eq_of_temporal_gauge (a b AC : GaugeAlgebra) (s θ : ℝ)
    (h0 : (Real.exp s * Real.cos θ) • a + (Real.exp s * Real.sin θ) • b = 0)
    (h1 : AC = (Real.exp s * Real.cos θ) • b - (Real.exp s * Real.sin θ) • a) :
    a = -(Real.exp (-s) * Real.sin θ) • AC ∧ b = (Real.exp (-s) * Real.cos θ) • AC := by
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hcs := Real.cos_sq_add_sin_sq θ
  subst h1
  constructor
  · have : a = a + (-(Real.exp (-s) * Real.cos θ)) • ((Real.exp s * Real.cos θ) • a + (Real.exp s * Real.sin θ) • b) := by
      rw [h0, smul_zero, add_zero]
    conv_lhs => rw [this]
    match_scalars <;> first | ring1 | linear_combination (-(Real.cos θ ^ 2 + Real.sin θ ^ 2)) * he - hcs
  · have : b = b + (-(Real.exp (-s) * Real.sin θ)) • ((Real.exp s * Real.cos θ) • a + (Real.exp s * Real.sin θ) • b) := by
      rw [h0, smul_zero, add_zero]
    conv_lhs => rw [this]
    match_scalars <;> first | ring1 | linear_combination (-(Real.cos θ ^ 2 + Real.sin θ ^ 2)) * he - hcs

end LogStripDerivativeBounds
end MonopoleEquations
