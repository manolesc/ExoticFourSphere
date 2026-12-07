import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Convolution ContDiff
open MeasureTheory ContinuousLinearMap

noncomputable section
namespace MonopoleEquations.MollifierConvolution
open MonopoleEquations

theorem hasCompactSupport_of_eq_zero_imp {α β γ : Type} [TopologicalSpace α] [Zero β] [Zero γ] {F : α → β} {G : α → γ}
    (hG : HasCompactSupport G) (h : ∀ x, G x = 0 → F x = 0) : HasCompactSupport F :=
  hG.mono fun x hx h0 => hx (h x h0)

theorem sq_integral_mul_le_weighted {α : Type} [MeasurableSpace α] {μ : Measure α} (h v : α → ℝ)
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

theorem convolution_nonneg (h u : RealFourSpace → ℝ) (h0 : ∀ t, 0 ≤ h t) (u0 : ∀ t, 0 ≤ u t) (x : RealFourSpace) :
    0 ≤ (h ⋆[mul ℝ ℝ, volume] u) x := by
  rw [convolution_mul]
  exact integral_nonneg fun t => mul_nonneg (h0 t) (u0 _)

theorem continuous_convolution (h u : RealFourSpace → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h)
    (hu : Continuous u) : Continuous (h ⋆[mul ℝ ℝ, volume] u) :=
  hhc.continuous_convolution_left _ hh hu.locallyIntegrable

theorem hasCompactSupport_convolution (h u : RealFourSpace → ℝ) (hhc : HasCompactSupport h) (huc : HasCompactSupport u) :
    HasCompactSupport (h ⋆[mul ℝ ℝ, volume] u) :=
  hhc.convolution _ huc

theorem integrable_of_continuous_of_hasCompactSupport {B : Type} [NormedAddCommGroup B] {F : RealFourSpace → B} (hF : Continuous F)
    (hc : HasCompactSupport F) : Integrable F := hF.integrable_of_hasCompactSupport hc

theorem integral_sq_convolution_le (h u : RealFourSpace → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h) (h0 : ∀ t, 0 ≤ h t)
    (hu : Continuous u) (huc : HasCompactSupport u) :
    ∫ x, ((h ⋆[mul ℝ ℝ, volume] u) x) ^ 2 ≤ (∫ x, h x) ^ 2 * ∫ x, u x ^ 2 := by
  have hi : Integrable h := integrable_of_continuous_of_hasCompactSupport hh hhc
  have hu2 : Continuous fun x => u x ^ 2 := hu.pow 2
  have hu2c : HasCompactSupport fun x => u x ^ 2 := hasCompactSupport_of_eq_zero_imp huc fun x hx => by simp [hx]
  have hu2i : Integrable fun x => u x ^ 2 := integrable_of_continuous_of_hasCompactSupport hu2 hu2c
  have pw : ∀ x, ((h ⋆[mul ℝ ℝ, volume] u) x) ^ 2 ≤
      (∫ x, h x) * (h ⋆[mul ℝ ℝ, volume] fun x => u x ^ 2) x := by
    intro x
    rw [convolution_mul, convolution_mul]
    have hv : Continuous fun t => u (x - t) := hu.comp (continuous_const.sub continuous_id)
    refine sq_integral_mul_le_weighted h (fun t => u (x - t)) h0 hi ?_ ?_
    · exact integrable_of_continuous_of_hasCompactSupport (hh.mul hv) (hasCompactSupport_of_eq_zero_imp hhc fun t ht => by simp [ht])
    · exact integrable_of_continuous_of_hasCompactSupport (hh.mul (hv.pow 2)) (hasCompactSupport_of_eq_zero_imp hhc fun t ht => by simp [ht])
  have hci : Integrable (h ⋆[mul ℝ ℝ, volume] fun x => u x ^ 2) :=
    hi.integrable_convolution _ hu2i
  calc ∫ x, ((h ⋆[mul ℝ ℝ, volume] u) x) ^ 2
      ≤ ∫ x, (∫ x, h x) * (h ⋆[mul ℝ ℝ, volume] fun x => u x ^ 2) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (hci.const_mul _) (Filter.Eventually.of_forall pw)
    _ = (∫ x, h x) ^ 2 * ∫ x, u x ^ 2 := by
        rw [integral_const_mul, integral_convolution _ hi hu2i]
        simp only [mul_apply']
        ring

theorem norm_convolution_le {P A B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : P →L[ℝ] A →L[ℝ] B) (g : RealFourSpace → P) (f : RealFourSpace → A) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hf : Continuous f) (x : RealFourSpace) :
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

theorem one_le_top : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem norm_iteratedFDeriv_convolution_le_right {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (g : RealFourSpace → P)
    (hg : Continuous g) (hgc : HasCompactSupport g) : ∀ (m : ℕ) {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : P →L[ℝ] A →L[ℝ] B) (f : RealFourSpace → A), ContDiff ℝ ∞ f → HasCompactSupport f → ∀ x,
    ‖iteratedFDeriv ℝ m (g ⋆[L, volume] f) x‖ ≤
      ‖L‖ * ((fun t => ‖g t‖) ⋆[mul ℝ ℝ, volume] (fun t => ‖iteratedFDeriv ℝ m f t‖)) x := by
  intro m
  induction m with
  | zero =>
    intro A B _ _ _ _ L f hf hfc x
    simp only [norm_iteratedFDeriv_zero]
    exact norm_convolution_le L g f hg hgc hf.continuous x
  | succ m ih =>
    intro A B _ _ _ _ L f hf hfc x
    have hd : fderiv ℝ (g ⋆[L, volume] f) = g ⋆[L.precompR RealFourSpace, volume] fderiv ℝ f := by
      funext y
      exact (hfc.hasFDerivAt_convolution_right L hg.locallyIntegrable
        (hf.of_le one_le_top) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ih (L.precompR RealFourSpace) (fderiv ℝ f) (hf.fderiv_right (by simp)) (hfc.fderiv ℝ) x).trans ?_
    simp only [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right (norm_precompR_le _ L)
      (convolution_nonneg _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) x)

theorem norm_iteratedFDeriv_convolution_le_left {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : RealFourSpace → A)
    (hf : Continuous f) : ∀ (m : ℕ) {P B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : P →L[ℝ] A →L[ℝ] B) (g : RealFourSpace → P), ContDiff ℝ ∞ g → HasCompactSupport g → ∀ x,
    ‖iteratedFDeriv ℝ m (g ⋆[L, volume] f) x‖ ≤
      ‖L‖ * ((fun t => ‖iteratedFDeriv ℝ m g t‖) ⋆[mul ℝ ℝ, volume] (fun t => ‖f t‖)) x := by
  intro m
  induction m with
  | zero =>
    intro P B _ _ _ _ L g hg hgc x
    simp only [norm_iteratedFDeriv_zero]
    exact norm_convolution_le L g f hg.continuous hgc hf x
  | succ m ih =>
    intro P B _ _ _ _ L g hg hgc x
    have hd : fderiv ℝ (g ⋆[L, volume] f) = fderiv ℝ g ⋆[L.precompL RealFourSpace, volume] f := by
      funext y
      exact (hgc.hasFDerivAt_convolution_left L (hg.of_le one_le_top)
        hf.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ih (L.precompL RealFourSpace) (fderiv ℝ g) (hg.fderiv_right (by simp)) (hgc.fderiv ℝ) x).trans ?_
    simp only [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_right (norm_precompL_le _ L)
      (convolution_nonneg _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) x)

end MonopoleEquations.MollifierConvolution
