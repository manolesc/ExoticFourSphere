import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology ContDiff Convolution
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace MollifierCommutatorKernel

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem hasCompactSupport_of_zero_imp_zero {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] {φ : RealFourSpace → X}
    {ψ : RealFourSpace → Y} (hψ : HasCompactSupport ψ) (h : ∀ y, ψ y = 0 → φ y = 0) : HasCompactSupport φ :=
  hψ.mono' (fun y hy => subset_tsupport _ (fun h0 => hy (h y h0)))

theorem contDiff_rescaledMollifier {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (n : ℕ) : ContDiff ℝ ∞ (rescaledMollifier ρ n) := by
  unfold rescaledMollifier
  exact contDiff_const.mul (hρ.contDiff.comp (contDiff_const_smul _))

theorem fderiv_convolve_rescaledMollifier {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (n : ℕ) (f : RealFourSpace → W) (hf : ContDiff ℝ ∞ f)
    (hfs : HasCompactSupport f) (x v : RealFourSpace) :
    fderiv ℝ (convolve (rescaledMollifier ρ n) f) x v = convolve (rescaledMollifier ρ n) (fun y => fderiv ℝ f y v) x := by
  have e : convolve (rescaledMollifier ρ n) f = (rescaledMollifier ρ n) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    funext x; rw [convolution_lsmul_swap]; rfl
  have hloc : LocallyIntegrable (rescaledMollifier ρ n) volume :=
    (contDiff_rescaledMollifier hρ n).continuous.locallyIntegrable
  rw [e, (hfs.hasFDerivAt_convolution_right _ hloc (hf.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hloc (hfs.fderiv ℝ) (hf.continuous_fderiv (by simp)),
    convolution_lsmul_swap]
  rfl

theorem apply_fderiv_convolve_sub_convolve_eq_neg_integral {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (n : ℕ) (a : RealFourSpace → W →L[ℝ] W') (ha : ContDiff ℝ ∞ a)
    (f : RealFourSpace → W) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) (x v : RealFourSpace) :
    a x (fderiv ℝ (convolve (rescaledMollifier ρ n) f) x v) - convolve (rescaledMollifier ρ n) (fun y => a y (fderiv ℝ f y v)) x
      = - ∫ y, fderiv ℝ (fun y => rescaledMollifier ρ n (x - y) • (a x - a y)) y v (f y) := by
  set P : RealFourSpace → (W →L[ℝ] W') := fun y => rescaledMollifier ρ n (x - y) • (a x - a y) with hPdef
  have hρc : Continuous (rescaledMollifier ρ n) := (contDiff_rescaledMollifier hρ n).continuous
  have hP : ContDiff ℝ ∞ P :=
    ((contDiff_rescaledMollifier hρ n).comp (contDiff_const.sub contDiff_id)).smul (contDiff_const.sub ha)
  have hdf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdP : Continuous (fun y => fderiv ℝ P y v) :=
    (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdfs : HasCompactSupport (fun y => fderiv ℝ f y v) := hfs.fderiv_apply (𝕜 := ℝ) v
  rw [fderiv_convolve_rescaledMollifier hρ n f hf hfs]
  unfold convolve
  have i1 : Integrable (fun y => rescaledMollifier ρ n (x - y) • fderiv ℝ f y v) :=
    ((hρc.comp (continuous_const.sub continuous_id)).smul hdf).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp_zero hdfs (fun y h => by simp [h]))
  have i2 : Integrable (fun y => rescaledMollifier ρ n (x - y) • a y (fderiv ℝ f y v)) :=
    ((hρc.comp (continuous_const.sub continuous_id)).smul (ha.continuous.clm_apply hdf)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp_zero hdfs (fun y h => by simp [h]))
  rw [← ContinuousLinearMap.integral_comp_comm _ i1, ← integral_sub ((a x).integrable_comp i1) i2]
  have e : ∀ y, a x (rescaledMollifier ρ n (x - y) • fderiv ℝ f y v) - rescaledMollifier ρ n (x - y) • a y (fderiv ℝ f y v)
      = P y (fderiv ℝ f y v) := by
    intro y; simp [P, smul_sub]
  simp_rw [e]
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := ContinuousLinearMap.id ℝ (W →L[ℝ] W')) (f := P)
    (f' := fun y => fderiv ℝ P y v) (g := f) (g' := fun y => fderiv ℝ f y v) (v := v)
    ((hdP.clm_apply hf.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp_zero hfs (fun y h => by simp [h])))
    ((hP.continuous.clm_apply hdf).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp_zero hdfs (fun y h => by simp [h])))
    ((hP.continuous.clm_apply hf.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp_zero hfs (fun y h => by simp [h])))
    (fun y _ => ((hP.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt v)
    (fun y _ => ((hf.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt v)
  simpa using h

def kernelProfile (ρ : RealFourSpace → ℝ) (La Ma : ℝ) (v w : RealFourSpace) : ℝ :=
  ‖v‖ * (‖fderiv ℝ ρ w‖ * (La * ‖w‖) + ρ w * Ma)

def scaledKernel (ρ : RealFourSpace → ℝ) (La Ma : ℝ) (v : RealFourSpace) (n : ℕ) (z : RealFourSpace) : ℝ :=
  ((n : ℝ) + 1) ^ 4 * kernelProfile ρ La Ma v (((n : ℝ) + 1) • z)

theorem norm_fderiv_smul_sub_le_scaledKernel {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (n : ℕ) (a : RealFourSpace → W →L[ℝ] W')
    (ha : ContDiff ℝ ∞ a) {La Ma : ℝ} (hLa : ∀ x y, ‖a x - a y‖ ≤ La * ‖x - y‖)
    (hMa : ∀ y, ‖fderiv ℝ a y‖ ≤ Ma) (x v y : RealFourSpace) :
    ‖fderiv ℝ (fun y => rescaledMollifier ρ n (x - y) • (a x - a y)) y v‖ ≤ scaledKernel ρ La Ma v n (x - y) := by
  set r : ℝ := (n : ℝ) + 1 with hr
  have hr0 : 0 < r := by positivity
  have hin : HasFDerivAt (fun y : RealFourSpace => r • (x - y))
      (r • ((0 : RealFourSpace →L[ℝ] RealFourSpace) - ContinuousLinearMap.id ℝ RealFourSpace)) y :=
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)).const_smul r
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ (r • (x - y))) (r • (x - y)) :=
    ((hρ.contDiff.differentiable (by simp)) _).hasFDerivAt
  have hφ : HasFDerivAt (fun y => rescaledMollifier ρ n (x - y)) (r ^ 4 • (fderiv ℝ ρ (r • (x - y))).comp
      (r • ((0 : RealFourSpace →L[ℝ] RealFourSpace) - ContinuousLinearMap.id ℝ RealFourSpace))) y :=
    (hρd.comp y hin).const_mul (r ^ 4)
  have hA : HasFDerivAt (fun y => a x - a y) ((0 : RealFourSpace →L[ℝ] (W →L[ℝ] W')) - fderiv ℝ a y) y :=
    (hasFDerivAt_const (a x) y).sub ((ha.differentiable (by simp)) y).hasFDerivAt
  have e1 : fderiv ℝ (fun y => rescaledMollifier ρ n (x - y) • (a x - a y)) y v =
      rescaledMollifier ρ n (x - y) • (-(fderiv ℝ a y v)) +
        (r ^ 4 * fderiv ℝ ρ (r • (x - y)) (r • (-v))) • (a x - a y) := by
    have h2 : HasFDerivAt (fun y => rescaledMollifier ρ n (x - y) • (a x - a y))
        (rescaledMollifier ρ n (x - y) • ((0 : RealFourSpace →L[ℝ] (W →L[ℝ] W')) - fderiv ℝ a y) +
          (r ^ 4 • (fderiv ℝ ρ (r • (x - y))).comp
            (r • ((0 : RealFourSpace →L[ℝ] RealFourSpace) - ContinuousLinearMap.id ℝ RealFourSpace))).smulRight (a x - a y)) y :=
      hφ.smul hA
    rw [h2.fderiv]
    simp [sub_eq_add_neg]
  have hsc : rescaledMollifier ρ n (x - y) = r ^ 4 * ρ (r • (x - y)) := rfl
  have hρ0 : 0 ≤ ρ (r • (x - y)) := hρ.nonneg _
  have b1 : ‖rescaledMollifier ρ n (x - y) • (-(fderiv ℝ a y v))‖ ≤ r ^ 4 * ρ (r • (x - y)) * (Ma * ‖v‖) := by
    rw [norm_smul, norm_neg, hsc, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hMa y) (norm_nonneg _))) (by positivity)
  have b2 : ‖(r ^ 4 * fderiv ℝ ρ (r • (x - y)) (r • (-v))) • (a x - a y)‖ ≤
      (r ^ 4 * (‖fderiv ℝ ρ (r • (x - y))‖ * (r * ‖v‖))) * (La * ‖x - y‖) := by
    rw [norm_smul]
    apply mul_le_mul _ (hLa x y) (norm_nonneg _) (by positivity)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 4)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hr0.le]
  have hn : ‖r • (x - y)‖ = r * ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg hr0.le]
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  unfold scaledKernel kernelProfile
  rw [← hr, hn]
  ring

theorem fderiv_eq_zero_of_one_lt_norm {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (w : RealFourSpace) (hw : 1 < ‖w‖) :
    fderiv ℝ ρ w = 0 := by
  have h : ρ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
    exact hρ.eq_zero_of_one_le_norm u (le_of_lt hu)
  rw [h.fderiv_eq]; simp

theorem scaledKernel_nonneg {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) {La Ma : ℝ} (hLa : 0 ≤ La) (hMa : 0 ≤ Ma)
    (v : RealFourSpace) (n : ℕ) (z : RealFourSpace) : 0 ≤ scaledKernel ρ La Ma v n z := by
  unfold scaledKernel kernelProfile
  have := hρ.nonneg (((n : ℝ) + 1) • z)
  positivity

theorem continuous_scaledKernel {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (La Ma : ℝ) (v : RealFourSpace) (n : ℕ) :
    Continuous (scaledKernel ρ La Ma v n) := by
  have h1 : Continuous (fderiv ℝ ρ) := hρ.contDiff.continuous_fderiv (by simp)
  have h2 : Continuous ρ := hρ.contDiff.continuous
  unfold scaledKernel kernelProfile
  fun_prop

theorem hasCompactSupport_scaledKernel {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (La Ma : ℝ) (v : RealFourSpace) (n : ℕ) :
    HasCompactSupport (scaledKernel ρ La Ma v n) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 1)
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hr : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  have hw : 1 < ‖((n : ℝ) + 1) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
  unfold scaledKernel kernelProfile
  rw [fderiv_eq_zero_of_one_lt_norm hρ _ hw, hρ.eq_zero_of_one_le_norm _ hw.le]
  simp

theorem integral_scaledKernel_eq_integral_kernelProfile {ρ : RealFourSpace → ℝ} (La Ma : ℝ) (v : RealFourSpace) (n : ℕ) :
    ∫ z, scaledKernel ρ La Ma v n z = ∫ w, kernelProfile ρ La Ma v w := by
  unfold scaledKernel
  rw [integral_const_mul, Measure.integral_comp_smul volume (kernelProfile ρ La Ma v)]
  have : Module.finrank ℝ RealFourSpace = 4 := by simp
  rw [this, smul_eq_mul, ← mul_assoc, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity),
    one_mul]

end MollifierCommutatorKernel
end MonopoleEquations
