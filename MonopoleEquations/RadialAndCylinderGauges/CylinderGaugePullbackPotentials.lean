import MonopoleEquations.RadialAndCylinderGauges.VerticalLineIntegrals
open scoped Quaternion RealInnerProductSpace ContDiff Topology ComplexConjugate
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

theorem expPullback_add_piMulI (hA : FrameChangeActionProperties) {g : ℂ → GaugeAmbientAlgebra 2 2} (hE : IsNegationEquivariant g) (w : ℂ) :
    expPullback g (w + Real.pi * Complex.I) = star imaginaryUnitGauge * expPullback g w * imaginaryUnitGauge := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := hA
  have h1 : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have h2 := hE (Complex.exp w) (Complex.exp_ne_zero w)
  simp only [expPullback, h1]
  rw [mul_assoc, h2, ← mul_assoc, Unitary.star_mul_self_of_mem hnG, one_mul]

theorem abs_apply_le_norm (ξ : GaugeAlgebra) (α : GaugeAlgebraBasisIndex 2 2) : |ξ α| ≤ ‖ξ‖ := by
  have := PiLp.norm_apply_le ξ α
  rwa [Real.norm_eq_abs] at this

theorem le_zero_of_forall_le_mul_exp {x K : ℝ} (h : ∀ s ≤ (-2 : ℝ), x ≤ K * Real.exp ((1 / 10) * s)) : x ≤ 0 := by
  have h1 : Tendsto (fun s : ℝ => (1 / 10) * s) atBot atBot :=
    tendsto_id.const_mul_atBot (by norm_num)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul K
  simp only [mul_zero] at h2
  exact ge_of_tendsto h2 (eventually_atBot.2 ⟨-2, h⟩)

theorem potentialRe_eq (m : WarpedMetric) (c : ℂ → FieldSpace) :
    potentialRe m c = fun z => Real.exp (m.logConformalFactor z) • (piLpProj GaugeAlgebra 0 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (c z) := rfl
theorem potentialIm_eq (m : WarpedMetric) (c : ℂ → FieldSpace) :
    potentialIm m c = fun z => Real.exp (m.logConformalFactor z) • (piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (c z) := rfl

theorem contDiffOn_potentialRe_and_potentialIm {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (potentialRe (warpedMetric τ) c) puncturedPlane ∧ ContDiffOn ℝ ∞ (potentialIm (warpedMetric τ) c) puncturedPlane := by
  have hσ := (warpedMetric_isSmoothPositiveOn τ hτ).contDiffOn_logConformalFactor
  rw [potentialRe_eq, potentialIm_eq]
  exact ⟨(Real.contDiff_exp.comp_contDiffOn hσ).smul ((ContinuousLinearMap.contDiff _).comp_contDiffOn hc),
    (Real.contDiff_exp.comp_contDiffOn hσ).smul ((ContinuousLinearMap.contDiff _).comp_contDiffOn hc)⟩

theorem fderiv_continuousLinearMap_comp_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {G : ℂ → E} (hG : Differentiable ℝ G) (w v : ℂ) :
    fderiv ℝ (fun w => L (G w)) w v = L (fderiv ℝ G w v) := by
  have h : HasFDerivAt (fun w => L (G w)) (L.comp (fderiv ℝ G w)) w := L.hasFDerivAt.comp w (hG w).hasFDerivAt
  rw [h.fderiv]; rfl

theorem exp_log_add_mul_I (r θ : ℝ) (hr : 0 < r) :
    Complex.exp (((Real.log r : ℝ) : ℂ) + θ * Complex.I) = (r : ℂ) * Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

theorem torusVector_inr (y : Fin 4 → ℝ) : torusVector y (.inr 0) = y 2 ∧ torusVector y (.inr 1) = y 3 := by
  constructor <;> simp [torusVector, InfinitesimalGaugeAlgebra.basisVector]

end CylinderGaugePullback
end MonopoleEquations
