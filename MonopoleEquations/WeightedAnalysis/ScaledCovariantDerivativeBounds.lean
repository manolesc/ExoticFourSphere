import MonopoleEquations.WeightedAnalysis.GaugeToFibreAlgebraDerivative
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

def invTenthRootLengthScale (z : ℂ) : ℝ := (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹
def lengthRhoPowerWeight (p : ℝ) (z : ℂ) : ℝ := (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 * slowWeight z ^ (2 * p)

theorem coordDirection_zero : coordDirection 0 = 1 := by simp [coordDirection]
theorem coordDirection_one : coordDirection 1 = Complex.I := by simp [coordDirection]

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact WeightClassProperties]
variable {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2}

theorem isWeight_invTenthRootLengthScale : IsWeight invTenthRootLengthScale := by
  obtain ⟨-, -, hpow, hinv, -⟩ := (Fact.out : WeightClassProperties)
  exact hinv _ (hpow doubledLengthScale (1 / 10) (Fact.out : WeightProperties).1)

theorem invTenthRootLengthScale_sq_mul_sq_eq_one (z : ℂ) : invTenthRootLengthScale z ^ 2 * (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 = 1 := by
  have : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (doubledLengthScale_pos z) _
  unfold invTenthRootLengthScale; field_simp

theorem lengthRhoPowerWeight_nonneg (p : ℝ) (z : ℂ) : 0 ≤ lengthRhoPowerWeight p z := by
  unfold lengthRhoPowerWeight
  have : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (by
    obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties); linarith [(hER z).2.2.1]) _
  positivity

theorem lengthRhoPowerWeight_zero_le_one (z : ℂ) : lengthRhoPowerWeight 0 z ≤ 1 := by
  unfold lengthRhoPowerWeight
  rw [mul_zero, Real.rpow_zero, mul_one]
  have h1 : doubledLengthScale z ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one (doubledLengthScale_pos z).le (doubledLengthScale_le_one z) (by norm_num)
  have h0 : 0 ≤ doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_nonneg (doubledLengthScale_pos z).le _
  nlinarith

theorem isScaledDerivBounded_neg_im_div_norm : IsScaledDerivBounded 0 (fun z : ℂ => -(z.im / ‖z‖)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ).2.2.1 0 _ _ (isScaledDerivBounded_im_div_norm.smul (-1)) (fun z _ => by simp)

theorem exists_scaledJetNormSq_scaledCovariantDeriv_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (p : ℝ) (k : ℕ) : ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 4 → scaledJetNormSq k (scaledCovariantDeriv y g) z ≤ C * lengthRhoPowerWeight p z := by
  obtain ⟨C, hC⟩ := (hH p).scaledJetNormSq_le k
  obtain ⟨Cw, hCw⟩ := scaledJetNormSq_weight_smul_comparable (A := GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) k isWeight_invTenthRootLengthScale
  refine ⟨|Cw| * C, fun z hz hz4 => ?_⟩
  have hev : (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z) =ᶠ[𝓝 z] fun w => invTenthRootLengthScale w • scaledCovariantDeriv y g w := by
    filter_upwards [puncturedBall_mem_nhds hz (show ‖z‖ < 1 / 2 by linarith)] with w hw
    rw [cutoff_eq_one_of_norm_le hw.2.le, one_mul]; rfl
  have h1 := hC z hz
  rw [scaledJetNormSq_congr k hev] at h1
  have h2 := (hCw (scaledCovariantDeriv y g) (contDiffOn_scaledCovariantDeriv hg.contDiffOn) z hz).2
  have hj := scaledJetNormSq_nonneg k (fun w => invTenthRootLengthScale w • scaledCovariantDeriv y g w) z
  have h3 : invTenthRootLengthScale z ^ 2 * scaledJetNormSq k (scaledCovariantDeriv y g) z ≤ |Cw| * (C * slowWeight z ^ (2 * p)) :=
    h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cw) hj).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
  have hm := invTenthRootLengthScale_sq_mul_sq_eq_one z
  have hl : 0 ≤ (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 := sq_nonneg _
  calc scaledJetNormSq k (scaledCovariantDeriv y g) z = (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 * (invTenthRootLengthScale z ^ 2 * scaledJetNormSq k (scaledCovariantDeriv y g) z) := by
        rw [← mul_assoc, mul_comm ((doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2), hm, one_mul]
    _ ≤ (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 * (|Cw| * (C * slowWeight z ^ (2 * p))) := mul_le_mul_of_nonneg_left h3 hl
    _ = |Cw| * C * lengthRhoPowerWeight p z := by unfold lengthRhoPowerWeight; ring

theorem exists_scaledJetNormSq_scaledCovariantDeriv_fst_snd_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z))
    (p : ℝ) (k : ℕ) : ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 4 →
      scaledJetNormSq k (fun w => (scaledCovariantDeriv y g w).1) z ≤ C * lengthRhoPowerWeight p z ∧ scaledJetNormSq k (fun w => (scaledCovariantDeriv y g w).2) z ≤ C * lengthRhoPowerWeight p z := by
  obtain ⟨C, hC⟩ := exists_scaledJetNormSq_scaledCovariantDeriv_le hg hH p k
  refine ⟨(‖ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)‖ ^ 2 + ‖ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)‖ ^ 2) * C,
    fun z hz hz4 => ?_⟩
  have h := hC z hz hz4
  have hj := scaledJetNormSq_nonneg k (scaledCovariantDeriv y g) z
  have a1 : scaledJetNormSq k (fun w => (scaledCovariantDeriv y g w).1) z ≤ ‖ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)‖ ^ 2 * scaledJetNormSq k (scaledCovariantDeriv y g) z :=
    scaledJetNormSq_clm_apply_le k (ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)) (contDiffOn_scaledCovariantDeriv hg.contDiffOn) hz
  have a2 : scaledJetNormSq k (fun w => (scaledCovariantDeriv y g w).2) z ≤ ‖ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)‖ ^ 2 * scaledJetNormSq k (scaledCovariantDeriv y g) z :=
    scaledJetNormSq_clm_apply_le k (ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)) (contDiffOn_scaledCovariantDeriv hg.contDiffOn) hz
  have s1 := sq_nonneg ‖ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)‖
  have s2 := sq_nonneg ‖ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)‖
  have b1 := mul_le_mul_of_nonneg_left h s1
  have b2 := mul_le_mul_of_nonneg_left h s2
  have hCb : 0 ≤ C * lengthRhoPowerWeight p z := hj.trans h
  constructor <;> nlinarith

theorem lengthScale_smul_fderiv_coordDirection_zero {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ < 1 / 2) : lengthScale w • fderiv ℝ g w (coordDirection 0) =
    (scaledCovariantDeriv y g w).1 + (-(w.im / ‖w‖)) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g w) := by
  rw [lengthScale_eq_norm_of_norm_le hw hw2.le, coordDirection_zero, scaledCovariantDeriv_eq]; simp only [neg_smul]; abel

theorem lengthScale_smul_fderiv_coordDirection_one {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ < 1 / 2) : lengthScale w • fderiv ℝ g w (coordDirection 1) =
    (scaledCovariantDeriv y g w).2 + (w.re / ‖w‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g w) := by
  rw [lengthScale_eq_norm_of_norm_le hw hw2.le, coordDirection_one, scaledCovariantDeriv_eq]; exact (sub_add_cancel _ _).symm

theorem exists_scaledJetNormSq_gauge_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z)) (k : ℕ) :
    ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 4 → scaledJetNormSq k g z ≤ C * 1 := by
  refine scaledJetNormSq_bound_of_fderiv_eq (δ := 1 / 4) (by norm_num) (commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))) (N1 := fun w => (scaledCovariantDeriv y g w).1)
    (N2 := fun w => (scaledCovariantDeriv y g w).2) (fun _ => 1) hg.contDiffOn (contDiffOn_scaledCovariantDeriv hg.contDiffOn).fst (contDiffOn_scaledCovariantDeriv hg.contDiffOn).snd isScaledDerivBounded_neg_im_div_norm isScaledDerivBounded_re_div_norm
    (fun w hw hw2 => lengthScale_smul_fderiv_coordDirection_zero hw hw2) (fun w hw hw2 => lengthScale_smul_fderiv_coordDirection_one hw hw2) ⟨1, fun z hz _ => ?_⟩ (fun k => ?_) k
  · have := norm_le_one_of_mem_unitary (hg.mem_unitary z hz)
    have h0 := norm_nonneg (g z)
    nlinarith
  · obtain ⟨C, hC⟩ := exists_scaledJetNormSq_scaledCovariantDeriv_fst_snd_le hg hH 0 k
    refine ⟨|C|, fun z hz hz4 => ?_⟩
    have h := hC z hz hz4
    have hb := lengthRhoPowerWeight_zero_le_one z
    have hb0 := lengthRhoPowerWeight_nonneg 0 z
    have : C * lengthRhoPowerWeight 0 z ≤ |C| * 1 := by
      calc C * lengthRhoPowerWeight 0 z ≤ |C| * lengthRhoPowerWeight 0 z := mul_le_mul_of_nonneg_right (le_abs_self C) hb0
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg C)
    exact ⟨h.1.trans this, h.2.trans this⟩

theorem isScaledDerivBounded_cutoff_smul (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z)) :
    IsScaledDerivBounded 0 (fun z => diskCutoff z • g z) := by
  refine isScaledDerivBounded_of_bound_near_origin (δ := 1 / 4) (by norm_num) (by norm_num) ((contDiff_cutoff.contDiffOn).smul hg.contDiffOn)
    (fun z hz => by rw [cutoff_eq_zero_of_one_le_norm hz, zero_smul]) (fun k => ?_)
  obtain ⟨C, hC⟩ := exists_scaledJetNormSq_gauge_le hg hH k
  refine ⟨C, fun z hz hz4 => ?_⟩
  have hev : (fun z => diskCutoff z • g z) =ᶠ[𝓝 z] g := by
    filter_upwards [puncturedBall_mem_nhds hz (show ‖z‖ < 1 / 2 by linarith)] with w hw
    rw [cutoff_eq_one_of_norm_le hw.2.le, one_smul]
  rw [scaledJetNormSq_congr k hev, mul_zero, Real.rpow_zero]; exact hC z hz hz4
end
end GaugeRayLimit
end MonopoleEquations
