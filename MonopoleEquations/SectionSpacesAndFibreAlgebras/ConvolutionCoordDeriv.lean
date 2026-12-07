import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierCoordDeriv
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

lemma contDiff_firstOrderOp {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstOrderOp a b f) := by
  unfold firstOrderOp
  exact (ha.clm_apply (contDiff_fderiv_of_contDiff hf)).add (hb.clm_apply hf)

lemma firstOrderOp_eq_zero_of_not_mem_tsupport (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') {f : RealFourSpace → W} {x : RealFourSpace}
    (hx : x ∉ tsupport f) : firstOrderOp a b f x = 0 := by
  have h1 : fderiv ℝ f x = 0 := by
    by_contra h; exact hx (support_fderiv_subset ℝ h)
  have h2 : f x = 0 := by
    by_contra h; exact hx (subset_tsupport _ h)
  simp [firstOrderOp, h1, h2]

lemma tsupport_firstOrderOp_subset (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) :
    tsupport (firstOrderOp a b f) ⊆ tsupport f :=
  closure_minimal (fun x hx => by by_contra h; exact hx (firstOrderOp_eq_zero_of_not_mem_tsupport a b h)) (isClosed_tsupport f)

lemma coordDeriv_firstOrderOp {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f) (m : Fin 4) :
    coordDeriv m (firstOrderOp a b f) = firstOrderOp a b (coordDeriv m f) + firstOrderOp (coordDeriv m a) (coordDeriv m b) f := by
  funext y
  have hDf := contDiff_fderiv_of_contDiff hf
  have hsym : fderiv ℝ (coordDeriv m f) y = fderiv ℝ (fderiv ℝ f) y (coordVector m) := by
    have e1 : fderiv ℝ (coordDeriv m f) y = (fderiv ℝ (fderiv ℝ f) y).flip (coordVector m) := by
      have := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ => coordVector m) (x := y) (differentiable_of_contDiff_infty hDf y)
        (differentiableAt_const _)
      rw [show coordDeriv m f = fun x => fderiv ℝ f x (coordVector m) from rfl, this]; simp
    rw [e1]; ext u
    simp only [ContinuousLinearMap.flip_apply]
    exact (hf.contDiffAt.isSymmSndFDerivAt (le_trans (by simp) (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))) u (coordVector m)
  have hA : DifferentiableAt ℝ (fun x => a x (fderiv ℝ f x)) y := (differentiable_of_contDiff_infty ha y).clm_apply (differentiable_of_contDiff_infty hDf y)
  have hB : DifferentiableAt ℝ (fun x => b x (f x)) y := (differentiable_of_contDiff_infty hb y).clm_apply (differentiable_of_contDiff_infty hf y)
  have hsum : fderiv ℝ (firstOrderOp a b f) y =
      fderiv ℝ (fun x => a x (fderiv ℝ f x)) y + fderiv ℝ (fun x => b x (f x)) y :=
    fderiv_add hA hB
  show fderiv ℝ (firstOrderOp a b f) y (coordVector m) = (a y (fderiv ℝ (coordDeriv m f) y) + b y (coordDeriv m f y)) +
    (coordDeriv m a y (fderiv ℝ f y) + coordDeriv m b y (f y))
  rw [hsum, hsym, fderiv_clm_apply (differentiable_of_contDiff_infty ha y) (differentiable_of_contDiff_infty hDf y), fderiv_clm_apply (differentiable_of_contDiff_infty hb y) (differentiable_of_contDiff_infty hf y)]
  simp only [coordDeriv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

lemma integrable_convolve_integrand {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) {f : RealFourSpace → W} (hf : Continuous f)
    (hs : HasCompactSupport f) (x : RealFourSpace) : Integrable (fun y => ρ (x - y) • f y) :=
  ((hρ.comp (continuous_const.sub continuous_id)).smul hf).integrable_of_hasCompactSupport
    (hasCompactSupport_of_forall_eq_zero_imp hs fun y h => by simp [h])

lemma convolve_add {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) {f g : RealFourSpace → W} (hf : Continuous f)
    (hfs : HasCompactSupport f) (hg : Continuous g) (hgs : HasCompactSupport g) :
    convolve ρ (f + g) = convolve ρ f + convolve ρ g := by
  funext x
  simp only [convolve, Pi.add_apply, smul_add]
  exact integral_add (integrable_convolve_integrand hρ hf hfs x) (integrable_convolve_integrand hρ hg hgs x)

lemma convolve_sum {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) {ι : Type} (s : Finset ι) {f : ι → RealFourSpace → W}
    (hf : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i)) :
    convolve ρ (fun y => ∑ i ∈ s, f i y) = fun x => ∑ i ∈ s, convolve ρ (f i) x := by
  funext x
  simp only [convolve, Finset.smul_sum]
  exact integral_finsetSum s fun i _ => integrable_convolve_integrand hρ (hf i) (hs i) x

lemma convolve_eq_convolution (ρ : RealFourSpace → ℝ) (f : RealFourSpace → W) :
    convolve ρ f = convolution ρ f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x; rw [convolution_lsmul_swap]; rfl

lemma coordDeriv_convolve {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (m : Fin 4) : coordDeriv m (convolve ρ f) = convolve ρ (coordDeriv m f) := by
  have := FiniteDimensional.complete ℝ W
  funext x
  rw [convolve_eq_convolution, convolve_eq_convolution]
  have hd := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.locallyIntegrable (μ := volume))
    (hf.of_le (by exact_mod_cast le_top)) x
  show fderiv ℝ _ x (coordVector m) = _
  rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.locallyIntegrable (μ := volume)) (hs.fderiv ℝ)
    (contDiff_fderiv_of_contDiff hf).continuous]
  rfl

lemma contDiff_rescaledMollifier {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (n : ℕ) : ContDiff ℝ ∞ (rescaledMollifier ρ n) := by
  unfold rescaledMollifier
  exact contDiff_const.mul (hρ.contDiff.comp (contDiff_const_smul _))

end
end FirstOrderMollifierCommutator
end MonopoleEquations
