import MonopoleEquations.RadialAndCylinderGauges.CylinderGaugePullbackPotentials
open scoped Quaternion RealInnerProductSpace ContDiff Topology ComplexConjugate
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderGaugePullback
open PlanarFieldEquations

theorem allDerivsWeightedL2AwayFromOrigin_sub (hFC : AwayFromOriginCalculus) {f f' : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f)
    (hf' : ContDiffOn ℝ ∞ f' puncturedPlane) (hF' : AllDerivsWeightedL2AwayFromOrigin f') : AllDerivsWeightedL2AwayFromOrigin (fun z => f z - f' z) := by
  have h1 := ((hFC GaugeAlgebra GaugeAlgebra GaugeAlgebra).1 f' hf' hF').2.2.2.2.2.2.1 (-ContinuousLinearMap.id ℝ GaugeAlgebra)
  have h2 := ((hFC GaugeAlgebra GaugeAlgebra GaugeAlgebra).1 f hf hF).2.2.2.2.2.1 _
    ((ContinuousLinearMap.contDiff _).comp_contDiffOn hf') h1
  have e : (fun z => f z - f' z) = fun z => f z + (-ContinuousLinearMap.id ℝ GaugeAlgebra) (f' z) := by
    funext z; simp [sub_eq_add_neg]
  rw [e]; exact h2

theorem allDerivsWeightedL2AwayFromOrigin_prodMk (hFC : AwayFromOriginCalculus) {f f' : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (hF : AllDerivsWeightedL2AwayFromOrigin f)
    (hf' : ContDiffOn ℝ ∞ f' puncturedPlane) (hF' : AllDerivsWeightedL2AwayFromOrigin f') : AllDerivsWeightedL2AwayFromOrigin (fun z => (f z, f' z)) := by
  have h1 := ((hFC GaugeAlgebra (GaugeAlgebra × GaugeAlgebra) GaugeAlgebra).1 f hf hF).2.2.2.2.2.2.1 (ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra)
  have h2 := ((hFC GaugeAlgebra (GaugeAlgebra × GaugeAlgebra) GaugeAlgebra).1 f' hf' hF').2.2.2.2.2.2.1 (ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra)
  have h3 := ((hFC (GaugeAlgebra × GaugeAlgebra) (GaugeAlgebra × GaugeAlgebra) (GaugeAlgebra × GaugeAlgebra)).1 _
    ((ContinuousLinearMap.contDiff _).comp_contDiffOn hf) h1).2.2.2.2.2.1 _
    ((ContinuousLinearMap.contDiff _).comp_contDiffOn hf') h2
  have e : (fun z => (f z, f' z)) = fun z => ContinuousLinearMap.inl ℝ GaugeAlgebra GaugeAlgebra (f z) +
      ContinuousLinearMap.inr ℝ GaugeAlgebra GaugeAlgebra (f' z) := by
    funext z; ext <;> simp
  rw [e]; exact h3

theorem component_bound_polar_of_large_radius (hCZ : CylinderCoverProperties) (τ : ℝ) {c c' : ℂ → FieldSpace} (b : Fin 2) (r θ : ℝ) (hr : 0 < r) :
    |potentialIm (cylinderMetric τ) (toCylinderFrame c) (((Real.log r : ℝ) : ℂ) + θ * Complex.I) (.inr b) -
      potentialIm (cylinderMetric τ) (toCylinderFrame c') (((Real.log r : ℝ) : ℂ) + θ * Complex.I) (.inr b)| ≤
    2 * (r * ‖(potentialRe (warpedMetric τ) c ((r : ℂ) * Complex.exp (θ * Complex.I)) -
        potentialRe (warpedMetric τ) c' ((r : ℂ) * Complex.exp (θ * Complex.I)),
      potentialIm (warpedMetric τ) c ((r : ℂ) * Complex.exp (θ * Complex.I)) -
        potentialIm (warpedMetric τ) c' ((r : ℂ) * Complex.exp (θ * Complex.I)))‖) := by
  set w : ℂ := ((Real.log r : ℝ) : ℂ) + θ * Complex.I
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hz : Complex.exp w = z := exp_log_add_mul_I r θ hr
  have hzn : ‖z‖ = r := by
    simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have e1 := ((hCZ.2.1 c).2.2.2.1 τ w).2
  have e2 := ((hCZ.2.1 c').2.2.2.1 τ w).2
  set p := (potentialRe (warpedMetric τ) c z - potentialRe (warpedMetric τ) c' z, potentialIm (warpedMetric τ) c z - potentialIm (warpedMetric τ) c' z)
  have hd : potentialIm (cylinderMetric τ) (toCylinderFrame c) w - potentialIm (cylinderMetric τ) (toCylinderFrame c') w = -z.im • p.1 + z.re • p.2 := by
    rw [e1, e2, hz]; simp only [p, smul_sub]; abel
  have h1 : |potentialIm (cylinderMetric τ) (toCylinderFrame c) w (.inr b) - potentialIm (cylinderMetric τ) (toCylinderFrame c') w (.inr b)| ≤
      ‖potentialIm (cylinderMetric τ) (toCylinderFrame c) w - potentialIm (cylinderMetric τ) (toCylinderFrame c') w‖ := by
    have := abs_apply_le_norm (potentialIm (cylinderMetric τ) (toCylinderFrame c) w - potentialIm (cylinderMetric τ) (toCylinderFrame c') w) (.inr b)
    simpa using this
  refine h1.trans ?_
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  have a1 := Complex.abs_im_le_norm z
  have a2 := Complex.abs_re_le_norm z
  have b1 := norm_fst_le p
  have b2 := norm_snd_le p
  rw [hzn] at a1 a2
  nlinarith [abs_nonneg z.im, abs_nonneg z.re, norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]

end CylinderGaugePullback
end MonopoleEquations
