import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedSlowWeight
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable [Fact ScaleFunctionsProperties]
theorem contDiff_cutoff : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
theorem cutoff_mem_unitInterval_and_support (z : ℂ) : 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → diskCutoff z = 1) ∧ (1 ≤ ‖z‖ → diskCutoff z = 0) :=
  (Fact.out : ScaleFunctionsProperties).2.1 z
theorem lengthScale_slowWeight_bounds (z : ℂ) : 0 < lengthScale z ∧ lengthScale z ≤ 1 ∧ 1 ≤ slowWeight z ∧ diskCutoff (-z) = diskCutoff z ∧ lengthScale (-z) = lengthScale z ∧ slowWeight (-z) = slowWeight z ∧
    (1 ≤ ‖z‖ → lengthScale z = 1 ∧ ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 1 + ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.1 z
theorem lengthScale_slowWeight_bounds_of_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : lengthScale z ≤ 2 * ‖z‖ ∧ min ‖z‖ 1 ≤ lengthScale z ∧ (‖z‖ ≤ 1 / 2 → lengthScale z = ‖z‖ ∧
    1 - Real.log ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 2 - Real.log ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz
theorem isWeight_lengthScale : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isWeight_slowWeight : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
theorem isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight : IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.1
theorem exists_rpow_norm_le_slowWeight_rpow (a : ℝ) (ha : 0 < a) (p : ℝ) : ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → ‖z‖ ^ a ≤ C * slowWeight z ^ p :=
  (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.1 a ha p
theorem isScaledDerivBounded_re_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.re / ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem isScaledDerivBounded_im_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => z.im / ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.2.2
theorem baseWeight_pos (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (lengthScale_slowWeight_bounds z).2.2.1
end

section
variable [Fact WeightClassProperties]
theorem isScaledDerivBounded_of_isWeight_of_le {m : ℂ → ℝ} {p C : ℝ} (hm : IsWeight m) (h : ∀ z ∈ originComplement, m z ≤ C * slowWeight z ^ p) : IsScaledDerivBounded p m :=
  (Fact.out : WeightClassProperties).2.2.2.2.1 m p C hm h
theorem isScaledDerivBounded_lengthScale_mul_logDeriv {m : ℂ → ℝ} (hm : IsWeight m) (i : Fin 2) : IsScaledDerivBounded 0 (fun z => lengthScale z * fderiv ℝ m z (coordDirection i) / m z) :=
  (Fact.out : WeightClassProperties).2.2.2.2.2.1 m hm i
theorem isScaledDerivBounded_tanh_re : IsScaledDerivBounded 0 (fun z : ℂ => Real.tanh z.re) := (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.1
theorem isScaledDerivBounded_tanh_im : IsScaledDerivBounded 0 (fun z : ℂ => Real.tanh z.im) := (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.2.1
theorem isWeight_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (t : ℝ) : IsWeight (m t) := (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.1 m h t
theorem isWeightFamily_lengthScale_rpow {a : ℝ → ℝ} (h : ContDiff ℝ ∞ a) : IsWeightFamily (fun t z => lengthScale z ^ a t) :=
  ((Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a h).1
theorem isScaledDerivBoundedFamily_of_isWeightFamily {m : ℝ → ℂ → ℝ} {m₀ : ℂ → ℝ} {p : ℝ} (hm : IsWeightFamily m) (h0 : ∀ z ∈ originComplement, 0 < m₀ z)
    (h1 : ∀ T, ∃ C, ∀ t, |t| ≤ T → ∀ z ∈ originComplement, m t z ≤ C * m₀ z) (h2 : ∀ q : ℝ, ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → m₀ z ≤ C * slowWeight z ^ q)
    (h3 : ∃ C, ∀ z ∈ originComplement, m₀ z ≤ C * slowWeight z ^ p) (h4 : ∀ t t', ∀ z, 1 ≤ ‖z‖ → m t z = m t' z) : IsScaledDerivBoundedFamily p m :=
  (Fact.out : WeightClassProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m m₀ p hm h0 h1 h2 h3 h4
end

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [Fact ScaledJetCalculus]
theorem scaledJetNormSq_nonneg {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (k : ℕ) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  (((Fact.out : ScaledJetCalculus) A A A k).1 f hf).2 z |>.1
theorem scaledJetNormSq_congr_of_eventuallyEq {f g : ℂ → A} (k : ℕ) {z : ℂ} (h : f =ᶠ[𝓝 z] g) : scaledJetNormSq k f z = scaledJetNormSq k g z :=
  ((Fact.out : ScaledJetCalculus) A A A k).2.1 f g z h
theorem exists_scaledJetNormSq_bilinear_le (L : A →L[ℝ] A' →L[ℝ] A'') (k : ℕ) : ∃ C, ∀ (f : ℂ → A) (g : ℂ → A'), ContDiffOn ℝ ∞ f originComplement →
    ContDiffOn ℝ ∞ g originComplement → ∀ z ∈ originComplement, scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
  ((Fact.out : ScaledJetCalculus) A A' A'' k).2.2.2.1 L
end

theorem scaledJetNormSq_zero_fun {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (z : ℂ) : scaledJetNormSq k (fun _ : ℂ => (0 : A)) z = 0 := by
  simp [scaledJetNormSq]

theorem slowWeight_le_four_of_norm_mem_Icc [Fact ScaleFunctionsProperties] {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 4 := by
  have hz : 0 < ‖z‖ := by linarith
  obtain ⟨c0, c1, -, -⟩ := cutoff_mem_unitInterval_and_support z
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
  have hl0 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz.le h2
  have hl1 : -Real.log ‖z‖ ≤ 2 := by
    rw [← Real.log_inv]
    have h4 : ‖z‖⁻¹ ≤ 4 := by rw [inv_le_comm₀ hz (by norm_num)]; linarith
    have he : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 1
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e2]; nlinarith
    rw [Real.log_le_iff_le_exp (inv_pos.mpr hz)]; linarith
  have : -(diskCutoff z * Real.log ‖z‖) ≤ -Real.log ‖z‖ := by nlinarith
  unfold slowWeight; linarith
theorem norm_lt_or_one_lt_of_four_lt_slowWeight [Fact ScaleFunctionsProperties] {z : ℂ} (h : 4 < slowWeight z) : ‖z‖ < 1 / 4 ∨ 1 < ‖z‖ := by
  by_contra hc; push Not at hc
  linarith [slowWeight_le_four_of_norm_mem_Icc hc.1 hc.2]

theorem isScaledDerivBounded_lengthScale [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] : IsScaledDerivBounded 0 lengthScale :=
  isScaledDerivBounded_of_isWeight_of_le (C := 1) isWeight_lengthScale fun z _ => by simp [(lengthScale_slowWeight_bounds z).2.1]
theorem isScaledDerivBounded_zero_smul [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a : ℂ → ℝ} {f : ℂ → A}
    (ha : IsScaledDerivBounded 0 a) (hf : IsScaledDerivBounded 0 f) : IsScaledDerivBounded 0 (fun z => a z • f z) := by
  simpa using isScaledDerivBounded_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A) ha hf
theorem isScaledDerivBoundedFamily_smul_of_zero [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a : ℝ → ℂ → ℝ} {f : ℝ → ℂ → A}
    {p : ℝ} (ha : IsScaledDerivBoundedFamily 0 a) (hf : IsScaledDerivBoundedFamily p f) : IsScaledDerivBoundedFamily p (fun t z => a t z • f t z) := by
  simpa using isScaledDerivBoundedFamily_bilinear (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A) ha hf
theorem isScaledDerivBounded_one_sub_cutoff [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBounded 0 (fun z => 1 - diskCutoff z) := by
  refine isScaledDerivBounded_of_eqOn_open_cover (O := {z | ‖z‖ < 1 / 2}) (O' := {z | 1 < ‖z‖}) (g := fun _ => (0 : ℝ)) (g' := fun _ => (1 : ℝ))
    (contDiff_const.sub contDiff_cutoff).contDiffOn (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) ⟨4, fun z _ h => ?_⟩ (fun z hz => ?_) (fun z hz => ?_)
    (isScaledDerivBounded_const _) (isScaledDerivBounded_const _)
  · rcases norm_lt_or_one_lt_of_four_lt_slowWeight h with h | h
    · left; show ‖z‖ < 1 / 2; linarith
    · right; exact h
  · simp [(cutoff_mem_unitInterval_and_support z).2.2.1 (le_of_lt hz)]
  · simp [(cutoff_mem_unitInterval_and_support z).2.2.2 (le_of_lt hz)]
theorem isScaledDerivBounded_cutoff [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBounded 0 diskCutoff := by
  refine isScaledDerivBounded_congr ((isScaledDerivBounded_const (1 : ℝ)).add (isScaledDerivBounded_one_sub_cutoff.smul (-1))) fun z _ => ?_
  simp
end ModelOperatorWeights
end MonopoleEquations
