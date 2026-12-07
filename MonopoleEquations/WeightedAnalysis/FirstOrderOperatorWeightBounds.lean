import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderOperator
open WeightedPuncturedPlane

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _
theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := by simp [lengthScale, diskCutoff, norm_neg]
theorem slowWeight_neg (z : ℂ) : slowWeight (-z) = slowWeight z := by simp [slowWeight, diskCutoff, norm_neg]
theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight z)
theorem isWeight_slowWeight [Fact ScaleFunctionsProperties] : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem isWeight_lengthScale [Fact ScaleFunctionsProperties] : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isScaledDerivBounded_fderiv_lengthScale [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) :=
  (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.1

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem scaledJetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq l f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)
theorem scaledJetNormSq_zero (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq, norm_iteratedFDeriv_zero]

theorem scaledJetNormSq_congr [Fact ScaledJetCalculus] (k : ℕ) {f g : ℂ → A} {z : ℂ} (hz : z ∈ originComplement)
    (h : ∀ w ∈ originComplement, f w = g w) : scaledJetNormSq k f z = scaledJetNormSq k g z :=
  ((Fact.out : ScaledJetCalculus) A ℝ ℝ k).2.1 f g z (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) h)

theorem isScaledDerivBounded_of_eqOn [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (h : ∀ z ∈ originComplement, f z = g z) :
    IsScaledDerivBounded p g := ((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.1 p f g hf h
theorem isScaledDerivBounded_clm_apply [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => L (f z) := ((Fact.out : ScaledDerivBoundedCalculus) A A' ℝ).2.2.2.2.1 L p f hf
theorem isScaledDerivBounded_bilinear [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'}
    (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) : IsScaledDerivBounded (p + q) fun z => L (f z) (g z) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isScaledDerivBounded_lengthScale_smul_fderiv [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p fun z => lengthScale z • fderiv ℝ f z := (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.2.1
theorem isScaledDerivBounded_slowWeight_rpow_smul [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) :
    IsScaledDerivBounded (q + p) fun z => slowWeight z ^ q • f z :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.2.2.1 q
theorem integrable_weightedNormIntegrand_of_isScaledDerivBounded [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (q : ℝ) (k : ℕ)
    (h : q + p ≤ -2) : Integrable (weightedNormIntegrand q k f) :=
  (((Fact.out : ScaledDerivBoundedCalculus) A ℝ ℝ).2.2.2.1 p f hf).2.2.2.2 q k h
theorem integrable_weightedNormIntegrand_of_isRapidlyDecaying [Fact ScaledDerivBoundedCalculus] {f : ℂ → A} (hf : IsRapidlyDecaying f) (q : ℝ) (k : ℕ) :
    Integrable (weightedNormIntegrand q k f) :=
  integrable_weightedNormIntegrand_of_isScaledDerivBounded (hf (-2 - q)) q k (by linarith)
theorem isRapidlyDecaying_bilinear_of_isScaledDerivBounded [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A' →L[ℝ] A'') {p : ℝ} {f : ℂ → A} {g : ℂ → A'}
    (hf : IsScaledDerivBounded p f) (hg : IsRapidlyDecaying g) : IsRapidlyDecaying fun z => L (f z) (g z) := fun r => by
  have := isScaledDerivBounded_bilinear L hf (hg (r - p))
  rwa [show p + (r - p) = r by ring] at this

theorem ae_ne_zero : ∀ᵐ z : ℂ, z ≠ 0 := by
  have : ({0}ᶜ : Set ℂ) ∈ ae (volume : Measure ℂ) := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [this] with z hz
  exact hz

theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem weightedNormIntegrand_zero_zero (f : ℂ → A) (z : ℂ) : weightedNormIntegrand 0 0 f z = ‖f z‖ ^ 2 / lengthScale z ^ 2 := by
  simp [weightedNormIntegrand, scaledJetNormSq_zero]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem integrable_inner_div_lengthScale_sq [Fact ScaledDerivBoundedCalculus] {f g : ℂ → W} (hf : IsRapidlyDecaying f) (hg : IsRapidlyDecaying g) :
    Integrable fun z => ⟪f z, g z⟫ / lengthScale z ^ 2 := by
  have h1 := integrable_weightedNormIntegrand_of_isRapidlyDecaying (fun p => (hf p).add (hg p)) 0 0
  have h2 := integrable_weightedNormIntegrand_of_isRapidlyDecaying hf 0 0
  have h3 := integrable_weightedNormIntegrand_of_isRapidlyDecaying hg 0 0
  have := ((h1.sub h2).sub h3).div_const 2
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, weightedNormIntegrand_zero_zero, Pi.add_apply]
  rw [norm_add_sq_real]
  field_simp
  ring
end

theorem weightedNormSq_le_of_forall_le {p q : ℝ} {k j : ℕ} {f : ℂ → A} {g : ℂ → A'} {C : ℝ} (hf : Integrable (weightedNormIntegrand p k f))
    (hg : Integrable (weightedNormIntegrand q j g)) (h : ∀ z ∈ originComplement, weightedNormIntegrand p k f z ≤ C * weightedNormIntegrand q j g z) :
    weightedNormSq p k f ≤ C * weightedNormSq q j g := by
  unfold weightedNormSq
  rw [← integral_const_mul]
  refine integral_mono_ae hf (hg.const_mul C) ?_
  filter_upwards [ae_ne_zero] with z hz
  exact h z hz

end WeightedFirstOrderOperator
end MonopoleEquations
