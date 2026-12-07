import MonopoleEquations.ConnectionsAndCurvature.CircleFactorSelfDualVanishing
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleFactorFlatness
variable {r s : ℕ}

theorem adjointAction_eq_self_of_fst_eq_one (g : GaugeAmbientAlgebra r s) (h1 : g.1 = 1) (h2 : ∀ b, ‖g.2 b‖ = 1) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = ξ := by
  ext (⟨f, k⟩ | b)
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl, h1]
    fin_cases k <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr, h2]; simp

def imaginaryAxisEmbedding : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I

theorem imaginaryAxisEmbedding_apply (t : ℝ) : imaginaryAxisEmbedding t = (t : ℂ) * Complex.I := by
  simp [imaginaryAxisEmbedding, Complex.real_smul]

theorem directionalDeriv_cexp_neg_mul_I {e : Frame} {v : RealFourSpace → ℝ} {x : RealFourSpace} (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    e.directionalDeriv i (fun y => Complex.exp (((-v y : ℝ) : ℂ) * Complex.I)) x =
      Complex.exp (((-v x : ℝ) : ℂ) * Complex.I) * (((-e.directionalDeriv i v x : ℝ) : ℂ) * Complex.I) := by
  have h1 : (fun y => Complex.exp (((-v y : ℝ) : ℂ) * Complex.I)) =
      fun y => Complex.exp (imaginaryAxisEmbedding (-v y)) := by funext y; rw [imaginaryAxisEmbedding_apply]
  have hnv : DifferentiableAt ℝ (fun y => -v y) x := hv.neg
  have hLv : DifferentiableAt ℝ (fun y => imaginaryAxisEmbedding (-v y)) x := imaginaryAxisEmbedding.differentiableAt.comp x hnv
  have hexp : ∀ z : ℂ, HasFDerivAt (𝕜 := ℝ) Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp z)).restrictScalars ℝ) z :=
    fun z => (Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ
  rw [h1, Frame.directionalDeriv_comp (hexp _).differentiableAt hLv, (hexp _).fderiv, Frame.directionalDeriv_continuousLinearMap imaginaryAxisEmbedding hnv,
    Frame.directionalDeriv_neg, imaginaryAxisEmbedding_apply, imaginaryAxisEmbedding_apply]
  simp [mul_comm]

end CircleFactorFlatness
end MonopoleEquations
