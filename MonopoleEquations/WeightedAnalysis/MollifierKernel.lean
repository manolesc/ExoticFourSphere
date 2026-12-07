import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Convolution ContDiff RealInnerProductSpace
open MeasureTheory ContinuousLinearMap Metric

noncomputable section
namespace MonopoleEquations.Mollification
open MonopoleEquations MonopoleEquations.WeightedPuncturedPlane

theorem hasCompactSupport_of_eq_zero_imp {α β γ : Type} [TopologicalSpace α] [Zero β] [Zero γ] {F : α → β} {G : α → γ}
    (hG : HasCompactSupport G) (h : ∀ x, G x = 0 → F x = 0) : HasCompactSupport F :=
  hG.mono fun x hx h0 => hx (h x h0)

theorem sq_integral_weighted_le {α : Type} [MeasurableSpace α] {μ : Measure α} (h v : α → ℝ)
    (h0 : ∀ t, 0 ≤ h t) (hi : Integrable h μ) (h1 : Integrable (fun t => h t * v t) μ)
    (h2 : Integrable (fun t => h t * v t ^ 2) μ) :
    (∫ t, h t * v t ∂μ) ^ 2 ≤ (∫ t, h t ∂μ) * ∫ t, h t * v t ^ 2 ∂μ := by
  set A := ∫ t, h t ∂μ
  set B := ∫ t, h t * v t ∂μ
  set Cc := ∫ t, h t * v t ^ 2 ∂μ
  have key : ∀ a : ℝ, 0 ≤ A * (a * a) + (-2 * B) * a + Cc := by
    intro a
    have e : ∫ t, h t * (a - v t) ^ 2 ∂μ = A * (a * a) + (-2 * B) * a + Cc := by
      have : (fun t => h t * (a - v t) ^ 2) =
          fun t => (a * a) * h t + ((-2 * a) * (h t * v t) + h t * v t ^ 2) := by
        funext t; ring
      rw [this, integral_add (hi.const_mul _) ?_, integral_add (h1.const_mul _) h2,
        integral_const_mul, integral_const_mul]
      · ring
      · exact (h1.const_mul _).add h2
    rw [← e]
    exact integral_nonneg fun t => mul_nonneg (h0 t) (sq_nonneg _)
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

theorem integrable_of_continuous_of_hasCompactSupport {B : Type} [NormedAddCommGroup B] {F : ℂ → B} (hF : Continuous F)
    (hc : HasCompactSupport F) : Integrable F := hF.integrable_of_hasCompactSupport hc

theorem convolution_mul_nonneg (h u : ℂ → ℝ) (h0 : ∀ t, 0 ≤ h t) (u0 : ∀ t, 0 ≤ u t) (x : ℂ) :
    0 ≤ (h ⋆[mul ℝ ℝ, volume] u) x := by
  rw [convolution_mul]
  exact integral_nonneg fun t => mul_nonneg (h0 t) (u0 _)

theorem norm_convolution_le_convolution_norm {P A B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : P →L[ℝ] A →L[ℝ] B) (g : ℂ → P) (f : ℂ → A) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hf : Continuous f) (x : ℂ) :
    ‖(g ⋆[L, volume] f) x‖ ≤ ‖L‖ * ((fun t => ‖g t‖) ⋆[mul ℝ ℝ, volume] (fun t => ‖f t‖)) x := by
  rw [convolution_def, convolution_mul, ← integral_const_mul]
  have hv : Continuous fun t => f (x - t) := hf.comp (continuous_const.sub continuous_id)
  refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact integrable_of_continuous_of_hasCompactSupport (continuous_const.mul (hg.norm.mul hv.norm))
      (hasCompactSupport_of_eq_zero_imp hgc fun t ht => by simp [ht])
  · calc ‖L (g t) (f (x - t))‖ ≤ ‖L (g t)‖ * ‖f (x - t)‖ := (L (g t)).le_opNorm _
      _ ≤ ‖L‖ * ‖g t‖ * ‖f (x - t)‖ :=
          mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
      _ = ‖L‖ * (‖g t‖ * ‖f (x - t)‖) := by ring

theorem natCast_one_le_top : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem norm_iteratedFDeriv_convolution_le_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (g : ℂ → P)
    (hg : Continuous g) (hgc : HasCompactSupport g) : ∀ (m : ℕ) {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : P →L[ℝ] A →L[ℝ] B) (f : ℂ → A), ContDiff ℝ ∞ f → HasCompactSupport f → ∀ x,
    ‖iteratedFDeriv ℝ m (g ⋆[L, volume] f) x‖ ≤
      ‖L‖ * ((fun t => ‖g t‖) ⋆[mul ℝ ℝ, volume] (fun t => ‖iteratedFDeriv ℝ m f t‖)) x := by
  intro m
  induction m with
  | zero =>
    intro A B _ _ _ _ L f hf hfc x
    simp only [norm_iteratedFDeriv_zero]
    exact norm_convolution_le_convolution_norm L g f hg hgc hf.continuous x
  | succ m ih =>
    intro A B _ _ _ _ L f hf hfc x
    have hd : fderiv ℝ (g ⋆[L, volume] f) = g ⋆[L.precompR ℂ, volume] fderiv ℝ f := by
      funext y
      exact (hfc.hasFDerivAt_convolution_right L hg.locallyIntegrable
        (hf.of_le natCast_one_le_top) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ih (L.precompR ℂ) (fderiv ℝ f) (hf.fderiv_right (by simp)) (hfc.fderiv ℝ) x).trans ?_
    simp only [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right (norm_precompR_le _ L)
      (convolution_mul_nonneg _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) x)

theorem norm_iteratedFDeriv_convolution_le_left {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : Continuous f) : ∀ (m : ℕ) {P B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : P →L[ℝ] A →L[ℝ] B) (g : ℂ → P), ContDiff ℝ ∞ g → HasCompactSupport g → ∀ x,
    ‖iteratedFDeriv ℝ m (g ⋆[L, volume] f) x‖ ≤
      ‖L‖ * ((fun t => ‖iteratedFDeriv ℝ m g t‖) ⋆[mul ℝ ℝ, volume] (fun t => ‖f t‖)) x := by
  intro m
  induction m with
  | zero =>
    intro P B _ _ _ _ L g hg hgc x
    simp only [norm_iteratedFDeriv_zero]
    exact norm_convolution_le_convolution_norm L g f hg.continuous hgc hf x
  | succ m ih =>
    intro P B _ _ _ _ L g hg hgc x
    have hd : fderiv ℝ (g ⋆[L, volume] f) = fderiv ℝ g ⋆[L.precompL ℂ, volume] f := by
      funext y
      exact (hgc.hasFDerivAt_convolution_left L (hg.of_le natCast_one_le_top)
        hf.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ih (L.precompL ℂ) (fderiv ℝ g) (hg.fderiv_right (by simp)) (hgc.fderiv ℝ) x).trans ?_
    simp only [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right (norm_precompL_le _ L)
      (convolution_mul_nonneg _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) x)

variable {ε : ℝ}

theorem contDiff_mollifierKernel (ε : ℝ) : ContDiff ℝ ∞ (mollifierKernel ε) := by
  unfold mollifierKernel
  exact contDiff_const.mul ((halfUnitBump.contDiff_normed (n := ⊤)).comp (contDiff_const_smul ε⁻¹))

theorem continuous_mollifierKernel (ε : ℝ) : Continuous (mollifierKernel ε) := (contDiff_mollifierKernel ε).continuous

theorem mollifierKernel_nonneg (ε : ℝ) (y : ℂ) : 0 ≤ mollifierKernel ε y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (halfUnitBump.nonneg_normed _)

theorem mollifierKernel_neg (ε : ℝ) (y : ℂ) : mollifierKernel ε (-y) = mollifierKernel ε y := by
  unfold mollifierKernel; rw [smul_neg, halfUnitBump.normed_neg]

theorem mollifierKernel_eq_zero_of_le_norm (hε : 0 < ε) (y : ℂ) (hy : ε ≤ ‖y‖) : mollifierKernel ε y = 0 := by
  unfold mollifierKernel
  have : halfUnitBump.normed volume (ε⁻¹ • y) = 0 := by
    rw [← Function.notMem_support, halfUnitBump.support_normed_eq, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    have : halfUnitBump.rOut = 1 := rfl
    rw [this, not_lt, ← div_eq_inv_mul, le_div_iff₀ hε, one_mul]
    exact hy
  rw [this, mul_zero]

theorem hasCompactSupport_mollifierKernel (hε : 0 < ε) : HasCompactSupport (mollifierKernel ε) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ε) fun y hy => by
    apply mollifierKernel_eq_zero_of_le_norm hε
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    exact hy.le

theorem integral_mollifierKernel (hε : 0 < ε) : ∫ y, mollifierKernel ε y = 1 := by
  unfold mollifierKernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul, halfUnitBump.integral_normed,
    Complex.finrank_real_complex, smul_eq_mul, mul_one, abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem integrable_mollifierKernel (hε : 0 < ε) : Integrable (mollifierKernel ε) := integrable_of_continuous_of_hasCompactSupport (continuous_mollifierKernel ε) (hasCompactSupport_mollifierKernel hε)

theorem mollify_eq_convolution {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (ε : ℝ) (f : ℂ → W) :
    mollify ε f = mollifierKernel ε ⋆[lsmul ℝ ℝ, volume] f := by
  funext z; rw [convolution_lsmul]; rfl

end MonopoleEquations.Mollification
