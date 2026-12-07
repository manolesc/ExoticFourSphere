import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductCurvature
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem derivAlongReal_derivAlongImag_of_eq_add_re_im {g h : ℝ → A} {g' h' : A} {z : ℂ} (hg : HasDerivAt g g' z.re) (hh : HasDerivAt h h' z.im)
    (f : ℂ → A) (hf : f = fun w => g w.re + h w.im) : derivAlongReal f z = g' ∧ derivAlongImag f z = h' := by
  have e : f = g ∘ Complex.re + h ∘ Complex.im := by rw [hf]; funext w; simp
  have H := (hg.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).add
    (hh.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  unfold derivAlongReal derivAlongImag; rw [e, H.fderiv]; simp

theorem hasDerivAt_const_zero (x : ℝ) : HasDerivAt (fun _ : ℝ => (0 : A)) 0 x := hasDerivAt_const x 0
end

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = Real.sinh / Real.cosh := funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  rw [Pi.div_apply, eq_sub_iff_add_eq, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hc)]
  ring

theorem hasDerivAt_log_cosh (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh x) x := by
  have := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at this

theorem hasDerivAt_tanh_half_smul_imaginaryUnits (x : ℝ) : HasDerivAt (fun x => (Real.tanh x / 2) • imaginaryUnits 0) (((1 - Real.tanh x ^ 2) / 2) • imaginaryUnits 0) x :=
  ((hasDerivAt_tanh x).div_const 2).smul_const (imaginaryUnits 0)

variable (z₀ z : ℂ)

theorem normalizedHyperbolicProductMetric_isSmoothPositiveOn_univ : (normalizedHyperbolicProductMetric z₀).IsSmoothPositiveOn Set.univ := by
  have hr : ContDiff ℝ ∞ fun z : ℂ => Real.cosh z.re := Real.contDiff_cosh.comp Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ fun z : ℂ => Real.cosh z.im := Real.contDiff_cosh.comp Complex.imCLM.contDiff
  refine ⟨isOpen_univ, contDiffOn_const, (hr.div_const _).contDiffOn, (hi.div_const _).contDiffOn, ?_⟩
  intro z _
  exact ⟨div_pos (Real.cosh_pos _) (Real.cosh_pos _), div_pos (Real.cosh_pos _) (Real.cosh_pos _)⟩
theorem derivs_logConformalFactor_normalizedHyperbolicProductMetric : derivAlongReal (normalizedHyperbolicProductMetric z₀).logConformalFactor z = 0 ∧ derivAlongImag (normalizedHyperbolicProductMetric z₀).logConformalFactor z = 0 :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [normalizedHyperbolicProductMetric])
theorem derivs_logFirstFiberWarp_normalizedHyperbolicProductMetric : derivAlongReal (logFirstFiberWarp (normalizedHyperbolicProductMetric z₀)) z = Real.tanh z.re ∧ derivAlongImag (logFirstFiberWarp (normalizedHyperbolicProductMetric z₀)) z = 0 :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im ((hasDerivAt_log_cosh z.re).sub_const (Real.log (Real.cosh z₀.re))) (hasDerivAt_const_zero z.im) _ (by
    funext w; simp [logFirstFiberWarp, normalizedHyperbolicProductMetric, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'])
theorem derivs_logSecondFiberWarp_normalizedHyperbolicProductMetric : derivAlongReal (logSecondFiberWarp (normalizedHyperbolicProductMetric z₀)) z = 0 ∧ derivAlongImag (logSecondFiberWarp (normalizedHyperbolicProductMetric z₀)) z = Real.tanh z.im :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_const_zero z.re) ((hasDerivAt_log_cosh z.im).sub_const (Real.log (Real.cosh z₀.im))) _ (by
    funext w; simp [logSecondFiberWarp, normalizedHyperbolicProductMetric, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'])
theorem derivs_logConformalWarpProduct_normalizedHyperbolicMetric : derivAlongReal (logConformalWarpProduct (normalizedHyperbolicProductMetric z₀)) z = Real.tanh z.re ∧ derivAlongImag (logConformalWarpProduct (normalizedHyperbolicProductMetric z₀)) z = Real.tanh z.im :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im ((hasDerivAt_log_cosh z.re).sub_const (Real.log (Real.cosh z₀.re)))
    ((hasDerivAt_log_cosh z.im).sub_const (Real.log (Real.cosh z₀.im))) _ (by
    funext w
    have h1 := (div_pos (Real.cosh_pos w.re) (Real.cosh_pos z₀.re)).ne'
    have h2 := (div_pos (Real.cosh_pos w.im) (Real.cosh_pos z₀.im)).ne'
    simp only [logConformalWarpProduct, normalizedHyperbolicProductMetric, WarpedMetric.fiberWarpProduct, zero_add]
    rw [Real.log_mul h1 h2, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne',
      Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'])
theorem derivs_logFirstFiberWarp_hyperbolicPlaneProductMetric : derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z = Real.tanh z.re ∧ derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z = 0 :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_log_cosh z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [logFirstFiberWarp, hyperbolicPlaneProductMetric])
theorem derivs_logSecondFiberWarp_hyperbolicPlaneProductMetric : derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z = 0 ∧ derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z = Real.tanh z.im :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_log_cosh z.im) _ (by funext w; simp [logSecondFiberWarp, hyperbolicPlaneProductMetric])
theorem derivs_logConformalWarpProduct_hyperbolicPlaneProductMetric : derivAlongReal (logConformalWarpProduct hyperbolicPlaneProductMetric) z = Real.tanh z.re ∧ derivAlongImag (logConformalWarpProduct hyperbolicPlaneProductMetric) z = Real.tanh z.im :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_log_cosh z.re) (hasDerivAt_log_cosh z.im) _ (by
    funext w; simp [logConformalWarpProduct, hyperbolicPlaneProductMetric, WarpedMetric.fiberWarpProduct, Real.log_mul (Real.cosh_pos _).ne' (Real.cosh_pos _).ne'])

def selfDualPartRe (w : ℂ) : ℍ := (Real.tanh w.re / 2) • imaginaryUnits 0
def selfDualPartIm (w : ℂ) : ℍ := (Real.tanh w.im / 2) • imaginaryUnits 0
theorem derivAlong_selfDualPartRe : derivAlongReal selfDualPartRe z = ((1 - Real.tanh z.re ^ 2) / 2) • imaginaryUnits 0 ∧ derivAlongImag selfDualPartRe z = 0 :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_tanh_half_smul_imaginaryUnits z.re) (hasDerivAt_const_zero z.im) _ (by funext w; simp [selfDualPartRe])
theorem derivAlong_selfDualPartIm : derivAlongReal selfDualPartIm z = 0 ∧ derivAlongImag selfDualPartIm z = ((1 - Real.tanh z.im ^ 2) / 2) • imaginaryUnits 0 :=
  derivAlongReal_derivAlongImag_of_eq_add_re_im (hasDerivAt_const_zero z.re) (hasDerivAt_tanh_half_smul_imaginaryUnits z.im) _ (by funext w; simp [selfDualPartIm])
theorem differentiableAt_selfDualPartRe : DifferentiableAt ℝ selfDualPartRe z :=
  (((hasDerivAt_tanh_half_smul_imaginaryUnits z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).differentiableAt)
theorem differentiableAt_selfDualPartIm : DifferentiableAt ℝ selfDualPartIm z :=
  (((hasDerivAt_tanh_half_smul_imaginaryUnits z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt).differentiableAt)

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def selfDualSpinorCurvature (e : Frame) (x : RealFourSpace) (i j : Fin 4) : ℍ :=
  e.directionalDeriv i (fun y => e.selfDualConnectionForm y j) x - e.directionalDeriv j (fun y => e.selfDualConnectionForm y i) x + (e.selfDualConnectionForm x i * e.selfDualConnectionForm x j - e.selfDualConnectionForm x j * e.selfDualConnectionForm x i) -
    ∑ k, e.structureCoeff i j k x • e.selfDualConnectionForm x k

theorem directionalDeriv_positiveSpinorConnection (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (a b : Fin 4)
    (hs : DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y b) x) (hA : DifferentiableAt ℝ (fun y => A y b) x) :
    e.directionalDeriv a (fun y => P.positiveSpinorConnection e A y b) x =
      P.quaternionMul (e.directionalDeriv a (fun y => e.selfDualConnectionForm y b) x) + P.infinitesimalAction (e.directionalDeriv a (fun y => A y b) x) := by
  unfold Frame.directionalDeriv QuaternionicRepresentation.positiveSpinorConnection
  have H : HasFDerivAt (fun y => P.quaternionMul (e.selfDualConnectionForm y b) + P.infinitesimalAction (A y b)) _ x :=
    (P.quaternionMul.hasFDerivAt.comp x hs.hasFDerivAt).add (P.infinitesimalAction.hasFDerivAt.comp x hA.hasFDerivAt)
  rw [H.fderiv]
  rfl

theorem curvature_positiveSpinorConnection_eq (P : QuaternionicRepresentation r s V) (hL : P.BracketIdentities) (hq : ∀ a b, P.quaternionMul (a * b) = P.quaternionMul a * P.quaternionMul b)
    (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4)
    (hs : ∀ k, DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y k) x) (hA : ∀ k, DifferentiableAt ℝ (fun y => A y k) x) :
    curvature e (P.positiveSpinorConnection e A) x i j = P.quaternionMul (selfDualSpinorCurvature e x i j) + P.infinitesimalAction (fieldStrength e A x i j) := by
  unfold curvature
  rw [directionalDeriv_positiveSpinorConnection P e A x i j (hs j) (hA j), directionalDeriv_positiveSpinorConnection P e A x j i (hs i) (hA i)]
  simp only [selfDualSpinorCurvature, fieldStrength, QuaternionicRepresentation.positiveSpinorConnection, PiLp.toLp_apply, map_add, map_sub, map_sum, map_smul, hq, hL.infinitesimalAction_bracket,
    mul_add, add_mul, hL.infinitesimalAction_commute_quaternionMul, smul_add, Finset.sum_add_distrib]
  abel
end

end HyperbolicProductCurvature
end MonopoleEquations
