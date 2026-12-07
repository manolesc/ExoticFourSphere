import MonopoleEquations.RadialAndCylinderGauges.HyperbolicProductSeedSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductSeedField
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem derivAlong_of_eq_add_re_im {g h : ℝ → A} {g' h' : A} {z : ℂ} (hg : HasDerivAt g g' z.re) (hh : HasDerivAt h h' z.im)
    (f : ℂ → A) (hf : f = fun w => g w.re + h w.im) : derivAlongReal f z = g' ∧ derivAlongImag f z = h' := by
  have e : f = g ∘ Complex.re + h ∘ Complex.im := by rw [hf]; funext w; simp
  have H := (hg.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).add
    (hh.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  unfold derivAlongReal derivAlongImag; rw [e, H.fderiv]; simp

theorem hasDerivAt_const_zero (x : ℝ) : HasDerivAt (fun _ : ℝ => (0 : A)) 0 x := hasDerivAt_const x 0
end

theorem hasDerivAt_tanh_div_two_smul (x : ℝ) : HasDerivAt (fun x => (Real.tanh x / 2) • diagonalBasisSum) (((1 - Real.tanh x ^ 2) / 2) • diagonalBasisSum) x :=
  ((hasDerivAt_tanh x).div_const 2).smul_const diagonalBasisSum
theorem hasDerivAt_log_cosh (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh x) x := by
  have := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at this
theorem hasDerivAt_sinh_div_two_smul (x : ℝ) : HasDerivAt (fun x => (Real.sinh x / 2) • diagonalBasisSum) ((Real.cosh x / 2) • diagonalBasisSum) x :=
  ((Real.hasDerivAt_sinh x).div_const 2).smul_const diagonalBasisSum

variable (z : ℂ)

theorem derivAlong_firstFiberPotential : derivAlongReal (firstFiberPotential hyperbolicProductSeed) z = ((1 - Real.tanh z.re ^ 2) / 2) • diagonalBasisSum ∧ derivAlongImag (firstFiberPotential hyperbolicProductSeed) z = 0 :=
  derivAlong_of_eq_add_re_im (hasDerivAt_tanh_div_two_smul z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [firstFiberPotential, hyperbolicProductSeed_eq_mkField])
theorem derivAlong_secondFiberPotential : derivAlongReal (secondFiberPotential hyperbolicProductSeed) z = 0 ∧ derivAlongImag (secondFiberPotential hyperbolicProductSeed) z = ((1 - Real.tanh z.im ^ 2) / 2) • diagonalBasisSum :=
  derivAlong_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_tanh_div_two_smul z.im) _ (by funext w; simp [secondFiberPotential, hyperbolicProductSeed_eq_mkField])
theorem derivAlong_logFirstFiberWarp : derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z = Real.tanh z.re ∧ derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z = 0 :=
  derivAlong_of_eq_add_re_im (hasDerivAt_log_cosh z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [logFirstFiberWarp, hyperbolicPlaneProductMetric])
theorem derivAlong_logSecondFiberWarp : derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z = 0 ∧ derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z = Real.tanh z.im :=
  derivAlong_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_log_cosh z.im) _ (by funext w; simp [logSecondFiberWarp, hyperbolicPlaneProductMetric])
theorem derivAlong_logConformalWarpProduct : derivAlongReal (logConformalWarpProduct hyperbolicPlaneProductMetric) z = Real.tanh z.re ∧ derivAlongImag (logConformalWarpProduct hyperbolicPlaneProductMetric) z = Real.tanh z.im :=
  derivAlong_of_eq_add_re_im (hasDerivAt_log_cosh z.re) (hasDerivAt_log_cosh z.im) _ (by
    funext w; simp [logConformalWarpProduct, hyperbolicPlaneProductMetric, WarpedMetric.fiberWarpProduct, Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'])
theorem derivAlong_logConformalFactor : derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor z = 0 ∧ derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor z = 0 :=
  derivAlong_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [hyperbolicPlaneProductMetric])
theorem potentialRe_hyperbolicProductSeed : potentialRe hyperbolicPlaneProductMetric hyperbolicProductSeed = fun _ => 0 := by funext w; simp [potentialRe, hyperbolicPlaneProductMetric, hyperbolicProductSeed_eq_mkField]
theorem potentialIm_hyperbolicProductSeed : potentialIm hyperbolicPlaneProductMetric hyperbolicProductSeed = fun _ => 0 := by funext w; simp [potentialIm, hyperbolicPlaneProductMetric, hyperbolicProductSeed_eq_mkField]
theorem weightedSecondFiberPotential_hyperbolicProductSeed : weightedSecondFiberPotential hyperbolicPlaneProductMetric hyperbolicProductSeed = fun w => (0 : GaugeAlgebra) + (Real.sinh w.im / 2) • diagonalBasisSum := by
  funext w
  simp only [weightedSecondFiberPotential, secondFiberPotential, hyperbolicPlaneProductMetric, hyperbolicProductSeed_eq_mkField, mkField_fst, zero_add]
  show Real.cosh w.im • (Real.tanh w.im / 2) • diagonalBasisSum = _
  rw [smul_smul]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos w.im).ne']
theorem derivAlong_weightedSecondFiberPotential : derivAlongReal (weightedSecondFiberPotential hyperbolicPlaneProductMetric hyperbolicProductSeed) z = 0 ∧ derivAlongImag (weightedSecondFiberPotential hyperbolicPlaneProductMetric hyperbolicProductSeed) z = (Real.cosh z.im / 2) • diagonalBasisSum :=
  derivAlong_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_sinh_div_two_smul z.im) _ (weightedSecondFiberPotential_hyperbolicProductSeed)

end HyperbolicProductSeedField
end MonopoleEquations
