import MonopoleEquations.WeightedAnalysis.PuncturedPlaneIntegrability
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleOperatorCoercivity
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def radialDeriv (f : ℂ → W) (z : ℂ) : W := fderiv ℝ f z z
def angularDeriv (f : ℂ → W) (z : ℂ) : W := fderiv ℝ f z (Complex.I * z)
def circleOperator (J Λ : W →L[ℝ] W) (f : ℂ → W) (z : ℂ) : W := -J (angularDeriv f z) + Λ (f z)

theorem two_inner_radialDeriv_circleOperator_eq {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) {J Λ : W →L[ℝ] W} (hJ : IsAdjointPair J (-J))
    (hΛ : IsAdjointPair Λ Λ) {z : ℂ} (hz : z ∈ originComplement) :
    2 * ⟪radialDeriv f z, circleOperator J Λ f z⟫ = fderiv ℝ (fun w => ⟪f w, circleOperator J Λ f w⟫) z z +
      fderiv ℝ (fun w => ⟪f w, J (radialDeriv f w)⟫) z (Complex.I * z) := by
  have hc : ContDiffAt ℝ ∞ f z := hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)
  have hf1 : HasFDerivAt f (fderiv ℝ f z) z := (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hc.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero).hasFDerivAt
  have hsym := hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hX : HasFDerivAt (radialDeriv f) ((fderiv ℝ f z).comp (ContinuousLinearMap.id ℝ ℂ) +
      (fderiv ℝ (fderiv ℝ f) z).flip z) z := hD.clm_apply (hasFDerivAt_id z)
  have hY : HasFDerivAt (angularDeriv f) ((fderiv ℝ f z).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ) +
      (fderiv ℝ (fderiv ℝ f) z).flip (Complex.I * z)) z :=
    hD.clm_apply ((hasFDerivAt_id z).const_mul Complex.I)
  have hA : HasFDerivAt (circleOperator J Λ f) (-(J.comp (fderiv ℝ (angularDeriv f) z)) + Λ.comp (fderiv ℝ f z)) z :=
    ((J.hasFDerivAt.comp z hY.differentiableAt.hasFDerivAt).neg).add (Λ.hasFDerivAt.comp z hf1)
  have hJX : HasFDerivAt (fun w => J (radialDeriv f w)) (J.comp (fderiv ℝ (radialDeriv f) z)) z :=
    J.hasFDerivAt.comp z hX.differentiableAt.hasFDerivAt
  rw [fderiv_inner_apply ℝ hf1.differentiableAt hA.differentiableAt,
    fderiv_inner_apply ℝ hf1.differentiableAt hJX.differentiableAt, hA.fderiv, hJX.fderiv, hX.fderiv,
    hY.fderiv]
  simp only [circleOperator, radialDeriv, angularDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, hsym (Complex.I * z) z, map_add,
    inner_add_right, inner_neg_right]
  have h1 := hJ (fderiv ℝ f z z) (fderiv ℝ f z (Complex.I * z))
  have h2 := hΛ (f z) (fderiv ℝ f z z)
  simp only [ContinuousLinearMap.neg_apply, inner_neg_right] at h1
  rw [real_inner_comm] at h1 h2
  linarith

theorem isRapidlyDecaying_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : ℂ → A}
    (h : ∀ z, f z = g z) (hf : IsRapidlyDecaying f) : IsRapidlyDecaying g := funext h ▸ hf

theorem integrable_fderiv_mul_div_norm_sq (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {q : ℂ → ℝ} (hq : IsRapidlyDecaying q)
    (hv : ∀ z, 1 / 2 < ‖z‖ → q z = 0) (a : ℂ) :
    Integrable fun z => fderiv ℝ q z (a * z) / ‖z‖ ^ 2 :=
  integrable_div_norm_sq hT hG (isRapidlyDecaying_fderiv_apply_mul hT hG hq hv a) (fderiv_apply_mul_self_vanishing hv a).1 (fderiv_apply_mul_self_vanishing hv a).2

theorem isRapidlyDecaying_radialDeriv (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {f : ℂ → W} (hf : IsRapidlyDecaying f)
    (hv : ∀ z, 1 / 2 < ‖z‖ → f z = 0) : IsRapidlyDecaying (radialDeriv f) :=
  isRapidlyDecaying_congr (fun z => by simp [radialDeriv]) (isRapidlyDecaying_fderiv_apply_mul hT hG hf hv 1)

theorem isRapidlyDecaying_angularDeriv (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {f : ℂ → W} (hf : IsRapidlyDecaying f)
    (hv : ∀ z, 1 / 2 < ‖z‖ → f z = 0) : IsRapidlyDecaying (angularDeriv f) :=
  isRapidlyDecaying_fderiv_apply_mul hT hG hf hv Complex.I

theorem isRapidlyDecaying_circleOperator (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {f : ℂ → W} (hf : IsRapidlyDecaying f)
    (hv : ∀ z, 1 / 2 < ‖z‖ → f z = 0) (J Λ : W →L[ℝ] W) : IsRapidlyDecaying (circleOperator J Λ f) :=
  isRapidlyDecaying_congr (fun z => by simp [circleOperator])
    (isRapidlyDecaying_add (isRapidlyDecaying_continuousLinearMap_comp hT (-J) (isRapidlyDecaying_angularDeriv hT hG hf hv)) (isRapidlyDecaying_continuousLinearMap_comp hT Λ hf))

theorem integral_inner_radialDeriv_circleOperator_eq_zero (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) (hDZ : IntegralDerivVanishes) {f : ℂ → W} (hf : IsRapidlyDecaying f)
    (hv : ∀ z, 1 / 2 ≤ ‖z‖ → f z = 0) {J Λ : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hΛ : IsAdjointPair Λ Λ) :
    ∫ z, ⟪radialDeriv f z, circleOperator J Λ f z⟫ / ‖z‖ ^ 2 = 0 := by
  have hv' : ∀ z, 1 / 2 < ‖z‖ → f z = 0 := fun z hz => hv z hz.le
  set h : ℂ → ℝ := fun w => ⟪f w, circleOperator J Λ f w⟫ with hh
  set g : ℂ → ℝ := fun w => ⟪f w, J (radialDeriv f w)⟫ with hg
  have hhr : IsRapidlyDecaying h := isRapidlyDecaying_inner hT hf (isRapidlyDecaying_circleOperator hT hG hf hv' J Λ)
  have hgr : IsRapidlyDecaying g := isRapidlyDecaying_inner hT hf (isRapidlyDecaying_continuousLinearMap_comp hT J (isRapidlyDecaying_radialDeriv hT hG hf hv'))
  have hhv : ∀ z, 1 / 2 ≤ ‖z‖ → h z = 0 := fun z hz => by simp [hh, hv z hz]
  have hgv : ∀ z, 1 / 2 ≤ ‖z‖ → g z = 0 := fun z hz => by simp [hg, hv z hz]
  have d1 := (hDZ.2 h hhr hhv).1
  have d2 := (hDZ.2 g hgr hgv).2
  have i1 := integrable_fderiv_mul_div_norm_sq hT hG hhr (fun z hz => hhv z hz.le) 1
  simp_rw [one_mul] at i1
  have i2 := integrable_fderiv_mul_div_norm_sq hT hG hgr (fun z hz => hgv z hz.le) Complex.I
  have key : ∀ z, ⟪radialDeriv f z, circleOperator J Λ f z⟫ / ‖z‖ ^ 2 =
      (1 / 2) * (fderiv ℝ h z z / ‖z‖ ^ 2 + fderiv ℝ g z (Complex.I * z) / ‖z‖ ^ 2) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    have := two_inner_radialDeriv_circleOperator_eq (hf 0).contDiffOn hJ hΛ (z := z) hz
    rw [show ⟪radialDeriv f z, circleOperator J Λ f z⟫ = (1 / 2) * (fderiv ℝ h z z + fderiv ℝ g z (Complex.I * z)) by
      rw [hh, hg]; linarith]
    ring
  simp_rw [key]
  rw [integral_const_mul, integral_add i1 i2, d1, d2]
  simp
end CircleOperatorCoercivity
end MonopoleEquations
