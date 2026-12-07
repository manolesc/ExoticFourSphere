import MonopoleEquations.WeightedAnalysis.SliceDerivativeBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

section
variable [Fact WeightProperties]
theorem isWeight_doubledLengthScale : IsWeight doubledLengthScale := (Fact.out : WeightProperties).1
theorem isWeight_modelWeight (a : ℝ) : IsWeight (modelWeight a) := (Fact.out : WeightProperties).2.2.2.2.1 a
theorem weights_neg_and_doubledLengthScale_bounds (z : ℂ) : doubledLengthScale (-z) = doubledLengthScale z ∧ coshWeight (-z) = coshWeight z ∧ connectionWeight (-z) = connectionWeight z ∧ 0 < doubledLengthScale z ∧ doubledLengthScale z ≤ 1 ∧ (1 / 2 ≤ ‖z‖ → doubledLengthScale z = 1) ∧
    (z ≠ 0 → ‖z‖ ≤ 1 / 4 → doubledLengthScale z = 2 * ‖z‖) ∧ ∀ a, modelWeight a (-z) = modelWeight a z := (Fact.out : WeightProperties).2.2.2.2.2.1 z
variable {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem contDiff_coneExponentAt : ContDiff ℝ ∞ D.coneExponentAt := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).1
theorem contDiff_path_tauAt : ContDiff ℝ ∞ D.path.tauAt := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.1
theorem contDiff_path_exponentsAt : ContDiff ℝ ∞ D.path.exponentsAt := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.1
theorem tauAt_mem_Icc_and_coneExponentAt_bounds (s : ℝ) : D.path.tauAt s ∈ Set.Icc (0 : ℝ) 1 ∧ 2 / 3 ≤ D.coneExponentAt s ∧ D.coneExponentAt s ≤ 1 :=
  ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.1 s
theorem exp_logConformalFactor_warpedMetricAt (s : ℝ) (z : ℂ) : Real.exp ((D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ (D.coneExponentAt s - 1) :=
  ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.1 s z
theorem isWeightFamily_weightedPairingRatio : IsWeightFamily D.weightedPairingRatio := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.2.1
end

section
variable [Fact SeedReferenceProperties]
theorem referenceConfiguration_components_warpedMetric {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 4 → ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    potentialRe (warpedMetric τ) (referenceConfiguration τ y) z = (WeightedPuncturedPlane.diskCutoff z * z.im / ‖z‖ ^ 2) • torusVector y ∧
    potentialIm (warpedMetric τ) (referenceConfiguration τ y) z = -(WeightedPuncturedPlane.diskCutoff z * z.re / ‖z‖ ^ 2) • torusVector y ∧
    firstFiberPotential (referenceConfiguration τ y) z = ((1 - WeightedPuncturedPlane.diskCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (referenceConfiguration τ y) z = ((1 - WeightedPuncturedPlane.diskCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum := by
  have h := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 τ hτ y).2.2 z hz
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
end

def logOneAddCutoffCoshSubOne (D : CouplingPath) (φ : ℂ →L[ℝ] ℝ) (q : ℝ × ℂ) : ℝ :=
  Real.log (1 + (1 - (1 - D.path.tauAt q.1) * diskCutoff q.2) * (Real.cosh (φ q.2) - 1))

theorem fderiv_log_cosh_apply (φ : ℂ →L[ℝ] ℝ) (z v : ℂ) :
    fderiv ℝ (fun x => Real.log (Real.cosh (φ x))) z v = φ v * Real.tanh (φ z) := by
  have h1 := (Real.hasDerivAt_cosh (φ z)).log (Real.cosh_pos _).ne'
  have h2 := h1.comp_hasFDerivAt z φ.hasFDerivAt
  rw [show (fun x => Real.log (Real.cosh (φ x))) = (fun y => Real.log (Real.cosh y)) ∘ φ from rfl, h2.fderiv]
  simp [Real.tanh_eq_sinh_div_cosh, mul_comm]
section
variable [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible)
include hD
theorem one_le_one_add_cutoff_mul_cosh_sub_one (φ : ℂ →L[ℝ] ℝ) (q : ℝ × ℂ) : 1 ≤ 1 + (1 - (1 - D.path.tauAt q.1) * diskCutoff q.2) * (Real.cosh (φ q.2) - 1) := by
  obtain ⟨⟨h0, h1⟩, -, -⟩ := tauAt_mem_Icc_and_coneExponentAt_bounds hD q.1
  obtain ⟨c0, c1, -, -⟩ := cutoff_mem_unitInterval_and_support q.2
  have hc := Real.one_le_cosh (φ q.2)
  have : 0 ≤ 1 - (1 - D.path.tauAt q.1) * diskCutoff q.2 := by nlinarith
  nlinarith
theorem contDiff_logOneAddCutoffCoshSubOne (φ : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ (logOneAddCutoffCoshSubOne D φ) := by
  unfold logOneAddCutoffCoshSubOne
  refine ContDiff.log ?_ fun q => (lt_of_lt_of_le one_pos (one_le_one_add_cutoff_mul_cosh_sub_one hD φ q)).ne'
  exact contDiff_const.add ((contDiff_const.sub ((contDiff_const.sub ((contDiff_path_tauAt hD).comp contDiff_fst)).mul
    (contDiff_cutoff.comp contDiff_snd))).mul ((Real.contDiff_cosh.comp (φ.contDiff.comp contDiff_snd)).sub contDiff_const))
theorem isScaledDerivBoundedFamily_fderiv_logOneAddCutoffCoshSubOne [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] (φ : ℂ →L[ℝ] ℝ) (v : ℂ) (hφ : IsScaledDerivBounded 0 (fun z => Real.tanh (φ z))) :
    IsScaledDerivBoundedFamily 0 (fun s z => fderiv ℝ (fun x => logOneAddCutoffCoshSubOne D φ (s, x)) z v) := by
  have hH : ContDiff ℝ ∞ (fun q : ℝ × ℂ => fderiv ℝ (fun x => logOneAddCutoffCoshSubOne D φ (q.1, x)) q.2 v) := by
    refine contDiff_infty.2 fun n => ?_
    have hf : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × ℂ) (x : ℂ) => logOneAddCutoffCoshSubOne D φ (q.1, x)) :=
      (contDiff_logOneAddCutoffCoshSubOne hD φ).comp (ContDiff.prodMk (contDiff_fst.comp contDiff_fst) contDiff_snd)
    exact (ContDiff.fderiv hf contDiff_snd (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hg : IsScaledDerivBounded 0 (fun z => φ v * Real.tanh (φ z)) := by simpa using isScaledDerivBounded_zero_smul (isScaledDerivBounded_const (φ v)) hφ
  refine isScaledDerivBoundedFamily_of_eq_of_one_lt_norm (H := fun q : ℝ × ℂ => fderiv ℝ (fun x => logOneAddCutoffCoshSubOne D φ (q.1, x)) q.2 v) hH hg fun t z hz => ?_
  have he : (fun x => logOneAddCutoffCoshSubOne D φ (t, x)) =ᶠ[𝓝 z] fun x => Real.log (Real.cosh (φ x)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
    simp [logOneAddCutoffCoshSubOne, (cutoff_mem_unitInterval_and_support x).2.2.2 (le_of_lt hx)]
  rw [he.fderiv_eq, fderiv_log_cosh_apply]
theorem isScaledDerivBoundedFamily_derivAlongReal_logFirstFiberWarp [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] : IsScaledDerivBoundedFamily 0 (fun s z => derivAlongReal (logFirstFiberWarp (D.warpedMetricAt s)) z) :=
  isScaledDerivBoundedFamily_fderiv_logOneAddCutoffCoshSubOne hD Complex.reCLM 1 (by simpa using isScaledDerivBounded_tanh_re)
theorem isScaledDerivBoundedFamily_derivAlongImag_logFirstFiberWarp [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] : IsScaledDerivBoundedFamily 0 (fun s z => derivAlongImag (logFirstFiberWarp (D.warpedMetricAt s)) z) :=
  isScaledDerivBoundedFamily_fderiv_logOneAddCutoffCoshSubOne hD Complex.reCLM Complex.I (by simpa using isScaledDerivBounded_tanh_re)
theorem isScaledDerivBoundedFamily_derivAlongReal_logSecondFiberWarp [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] : IsScaledDerivBoundedFamily 0 (fun s z => derivAlongReal (logSecondFiberWarp (D.warpedMetricAt s)) z) :=
  isScaledDerivBoundedFamily_fderiv_logOneAddCutoffCoshSubOne hD Complex.imCLM 1 (by simpa using isScaledDerivBounded_tanh_im)
theorem isScaledDerivBoundedFamily_derivAlongImag_logSecondFiberWarp [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] : IsScaledDerivBoundedFamily 0 (fun s z => derivAlongImag (logSecondFiberWarp (D.warpedMetricAt s)) z) :=
  isScaledDerivBoundedFamily_fderiv_logOneAddCutoffCoshSubOne hD Complex.imCLM Complex.I (by simpa using isScaledDerivBounded_tanh_im)

theorem isScaledDerivBoundedFamily_lengthScale_rpow_coneExponentAt [Fact WeightClassProperties] : IsScaledDerivBoundedFamily 0 (fun s z => lengthScale z ^ D.coneExponentAt s) := by
  refine isScaledDerivBoundedFamily_of_isWeightFamily (m₀ := fun z => lengthScale z ^ (2 / 3 : ℝ)) (isWeightFamily_lengthScale_rpow (contDiff_coneExponentAt hD))
    (fun z _ => Real.rpow_pos_of_pos (lengthScale_slowWeight_bounds z).1 _) (fun T => ⟨1, fun t _ z _ => ?_⟩) (fun q => ?_)
    ⟨1, fun z _ => ?_⟩ (fun t t' z hz => by simp [((lengthScale_slowWeight_bounds z).2.2.2.2.2.2 hz).1])
  · rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge (lengthScale_slowWeight_bounds z).1 (lengthScale_slowWeight_bounds z).2.1 (tauAt_mem_Icc_and_coneExponentAt_bounds hD t).2.1
  · obtain ⟨C, hC⟩ := exists_rpow_norm_le_slowWeight_rpow (2 / 3) (by norm_num) q
    refine ⟨2 ^ (2 / 3 : ℝ) * C, fun z hz hz1 => ?_⟩
    have h1 : lengthScale z ^ (2 / 3 : ℝ) ≤ (2 * ‖z‖) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (lengthScale_slowWeight_bounds z).1.le (lengthScale_slowWeight_bounds_of_mem_puncturedPlane hz).1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (hC z hz hz1) (by positivity))
  · simp only [Real.rpow_zero, mul_one]
    exact Real.rpow_le_one (lengthScale_slowWeight_bounds z).1.le (lengthScale_slowWeight_bounds z).2.1 (by norm_num)
end
end ModelOperatorWeights
end MonopoleEquations
