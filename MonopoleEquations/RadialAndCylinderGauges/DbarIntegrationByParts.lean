import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace DbarL2Estimates
open PlanarFieldEquations

lemma fderiv_eq_zero_of_not_mem_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ}
    (hz : z ∉ tsupport f) : fderiv ℝ f z = 0 :=
  Function.notMem_support.mp fun h => hz (support_fderiv_subset ℝ h)

lemma apply_eq_zero_of_not_mem_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ}
    (hz : z ∉ tsupport f) : f z = 0 :=
  image_eq_zero_of_notMem_tsupport hz

lemma integrable_of_eq_zero_off_tsupport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {g : ℂ → ℝ}
    (hf : HasCompactSupport f) (hg : Continuous g) (h : ∀ z, z ∉ tsupport f → g z = 0) :
    Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hf.isCompact h)

lemma integral_fderiv_apply_eq_zero (X : ℂ → ℝ) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (v : ℂ) :
    ∫ z, fderiv ℝ X z v = 0 := by
  have hd : Continuous fun z => fderiv ℝ X z v :=
    (hX.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable fun z => fderiv ℝ X z v := hd.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := X)
    (g := fun _ : ℂ => (1 : ℝ)) (v := v) (by simpa using hi) (by simp)
    (by simpa using hX.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => (hX.differentiable one_ne_zero) x) (fun x _ => differentiableAt_const _)
  simpa using this.symm

lemma integrable_fderiv_apply (X : ℂ → ℝ) (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (v : ℂ) :
    Integrable fun z => fderiv ℝ X z v :=
  ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) v)

theorem integral_derivAlongReal_add_derivAlongImag_eq_zero : ∀ X Y : ℂ → ℝ, ContDiff ℝ 1 X → ContDiff ℝ 1 Y → HasCompactSupport X →
    HasCompactSupport Y → ∫ z, (derivAlongReal X z + derivAlongImag Y z) = 0 := by
  intro X Y hX hY cX cY
  have h := integral_add (integrable_fderiv_apply X hX cX 1) (integrable_fderiv_apply Y hY cY Complex.I)
  simp only [derivAlongReal, derivAlongImag]
  rw [h, integral_fderiv_apply_eq_zero X hX cX, integral_fderiv_apply_eq_zero Y hY cY, add_zero]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_apply_sq_eq {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (v : E) : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.2, hJ.1, inner_neg_right, neg_neg]

lemma fderiv_fderiv_apply (f : ℂ → E) (hf : ContDiff ℝ 2 f) (z v w : ℂ) :
    fderiv ℝ (fun x => fderiv ℝ f x w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

lemma contDiff_fderiv_apply (f : ℂ → E) (hf : ContDiff ℝ 2 f) (w : ℂ) : ContDiff ℝ 1 fun x => fderiv ℝ f x w :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma fderiv_clm_apply_comp (J : E →L[ℝ] E) (g : ℂ → E) (hg : ContDiff ℝ 1 g) (z v : ℂ) :
    fderiv ℝ (fun x => J (g x)) z v = J (fderiv ℝ g z v) := by
  have : HasFDerivAt (fun x => J (g x)) (J.comp (fderiv ℝ g z)) z :=
    J.hasFDerivAt.comp z ((hg.differentiable one_ne_zero) z).hasFDerivAt
  rw [this.fderiv]; rfl

lemma fderiv_inner_sub_fderiv_inner_eq_two_inner {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (f : ℂ → E) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    fderiv ℝ (fun x => ⟪f x, J (fderiv ℝ f x Complex.I)⟫) z 1 -
      fderiv ℝ (fun x => ⟪f x, J (fderiv ℝ f x 1)⟫) z Complex.I =
      2 * ⟪derivAlongReal f z, J (derivAlongImag f z)⟫ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd : DifferentiableAt ℝ f z := (hf1.differentiable one_ne_zero) z
  have hgI : ContDiff ℝ 1 fun x => J (fderiv ℝ f x Complex.I) := J.contDiff.comp (contDiff_fderiv_apply f hf Complex.I)
  have hg1 : ContDiff ℝ 1 fun x => J (fderiv ℝ f x 1) := J.contDiff.comp (contDiff_fderiv_apply f hf 1)
  rw [fderiv_inner_apply ℝ hfd ((hgI.differentiable one_ne_zero) z),
    fderiv_inner_apply ℝ hfd ((hg1.differentiable one_ne_zero) z)]
  rw [fderiv_clm_apply_comp J _ (contDiff_fderiv_apply f hf Complex.I), fderiv_clm_apply_comp J _ (contDiff_fderiv_apply f hf 1), fderiv_fderiv_apply f hf, fderiv_fderiv_apply f hf,
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)) 1 Complex.I]
  have h3 : ⟪fderiv ℝ f z Complex.I, J (fderiv ℝ f z 1)⟫ = -⟪derivAlongReal f z, J (derivAlongImag f z)⟫ := by
    rw [← neg_neg ⟪fderiv ℝ f z Complex.I, J (fderiv ℝ f z 1)⟫, ← hJ.2, real_inner_comm]; rfl
  rw [h3]; simp only [derivAlongReal, derivAlongImag]; ring

theorem integral_norm_dbar_sq_eq (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) (f : ℂ → E) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∫ z, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) = ∫ z, ‖dbar J f z‖ ^ 2 := by
  set X : ℂ → ℝ := fun x => ⟪f x, J (fderiv ℝ f x Complex.I)⟫ with hXd
  set Y : ℂ → ℝ := fun x => ⟪f x, J (fderiv ℝ f x 1)⟫ with hYd
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hX : ContDiff ℝ 1 X := hf1.inner ℝ (J.contDiff.comp (contDiff_fderiv_apply f hf Complex.I))
  have hY : ContDiff ℝ 1 Y := hf1.inner ℝ (J.contDiff.comp (contDiff_fderiv_apply f hf 1))
  have cX : HasCompactSupport X := HasCompactSupport.intro hc.isCompact fun z hz => by
    simp [X, apply_eq_zero_of_not_mem_tsupport hz]
  have cY : HasCompactSupport Y := HasCompactSupport.intro hc.isCompact fun z hz => by
    simp [Y, apply_eq_zero_of_not_mem_tsupport hz]
  have ct : Continuous (derivAlongReal f) := (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ch : Continuous (derivAlongImag f) := (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hS : Integrable fun z => ‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2 :=
    integrable_of_eq_zero_off_tsupport hc ((ct.norm.pow 2).add (ch.norm.pow 2)) (fun z hz => by simp [derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport hz])
  have e : ∀ z, ‖dbar J f z‖ ^ 2 =
      (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) - (fderiv ℝ X z 1 - fderiv ℝ Y z Complex.I) := by
    intro z; rw [fderiv_inner_sub_fderiv_inner_eq_two_inner hJ f hf z, dbar, norm_sub_sq_real, norm_apply_sq_eq hJ]; ring
  simp_rw [e]
  have hi : Integrable (fun z => fderiv ℝ X z 1 - fderiv ℝ Y z Complex.I) :=
    (integrable_fderiv_apply X hX cX 1).sub (integrable_fderiv_apply Y hY cY Complex.I)
  rw [integral_sub hS hi,
    integral_sub (integrable_fderiv_apply X hX cX 1) (integrable_fderiv_apply Y hY cY Complex.I), integral_fderiv_apply_eq_zero X hX cX, integral_fderiv_apply_eq_zero Y hY cY]
  simp
end
end DbarL2Estimates
end MonopoleEquations
