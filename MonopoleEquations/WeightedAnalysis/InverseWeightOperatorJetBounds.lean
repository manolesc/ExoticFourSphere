import MonopoleEquations.WeightedAnalysis.WeightedVariationComponents
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

theorem invWeightOperator_apply_eq_weighted_components (D : CouplingPath) (s : ℝ) (v : ℂ → FieldSpace) : (fun z => invWeightOperator D s z (v z)) = fun z =>
    (D.baseConnectionWeight s z)⁻¹ • scaledEvenComponentsEmbedding D.invSqrtTwiceCoupling (connectionEvenComponents (v z)) + (D.fiberConnectionWeight s z)⁻¹ • scaledOddComponentsEmbedding D.invSqrtTwiceCoupling (connectionOddComponents (v z)) + (D.spinorWeight s z)⁻¹ • matterEmbedding (matterComponent (v z)) :=
  funext fun _ => fieldDiagonal_fieldCouplingScale_eq_sum _ _ _ _ _

theorem scaledJetNormSq_invWeightOperator_le_components (hJ : ScaledJetCalculus) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (k : ℕ) : ∃ K, 0 ≤ K ∧ ∀ s (v U : ℂ → FieldSpace),
    ContDiffOn ℝ ∞ v originComplement → Set.EqOn U (fun z => invWeightOperator D s z (v z)) originComplement →
    ContDiffOn ℝ ∞ U originComplement ∧ ∀ z ∈ originComplement, scaledJetNormSq k U z ≤ K * ((D.baseConnectionWeight s z)⁻¹ ^ 2 * scaledJetNormSq k (fun w => connectionEvenComponents (v w)) z +
      (D.fiberConnectionWeight s z)⁻¹ ^ 2 * scaledJetNormSq k (fun w => connectionOddComponents (v w)) z + (D.spinorWeight s z)⁻¹ ^ 2 * scaledJetNormSq k (fun w => matterComponent (v w)) z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hia, hih, hif, -⟩ := hM.2.2.2.2.2.2 D hD
  obtain ⟨Cw, hCw⟩ := weights_scaledJetNormSq_le_uniform hM D hD k
  obtain ⟨K3, hK0, hK3⟩ := scaledJetNormSq_sum_three_weighted_le hJ k (scaledEvenComponentsEmbedding D.invSqrtTwiceCoupling) (scaledOddComponentsEmbedding D.invSqrtTwiceCoupling) matterEmbedding
  refine ⟨K3 * max Cw 0, mul_nonneg hK0 (le_max_right _ _), fun s v U hv hU => ?_⟩
  have sa : ContDiffOn ℝ ∞ (fun z => (D.baseConnectionWeight s z)⁻¹) originComplement := isWeightFamily_contDiffOn hia s
  have sh : ContDiffOn ℝ ∞ (fun z => (D.fiberConnectionWeight s z)⁻¹) originComplement := isWeightFamily_contDiffOn hih s
  have sf : ContDiffOn ℝ ∞ (fun z => (D.spinorWeight s z)⁻¹) originComplement := isWeightFamily_contDiffOn hif s
  have gA : ContDiffOn ℝ ∞ (fun z => connectionEvenComponents (v z)) originComplement := connectionEvenComponents.contDiff.comp_contDiffOn hv
  have gB : ContDiffOn ℝ ∞ (fun z => connectionOddComponents (v z)) originComplement := connectionOddComponents.contDiff.comp_contDiffOn hv
  have gF : ContDiffOn ℝ ∞ (fun z => matterComponent (v z)) originComplement := matterComponent.contDiff.comp_contDiffOn hv
  rw [invWeightOperator_apply_eq_weighted_components] at hU
  constructor
  · refine ContDiffOn.congr ?_ hU
    exact ((sa.smul ((scaledEvenComponentsEmbedding D.invSqrtTwiceCoupling).contDiff.comp_contDiffOn gA)).add (sh.smul ((scaledOddComponentsEmbedding D.invSqrtTwiceCoupling).contDiff.comp_contDiffOn gB))).add
      (sf.smul (matterEmbedding.contDiff.comp_contDiffOn gF))
  · intro z hz
    rw [(hJ FieldSpace FieldSpace FieldSpace k).2.1 U _ z (Filter.eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz) hU), mul_assoc]
    exact hK3 (max Cw 0) _ _ _ _ _ _ sa sh sf gA gB gF z hz (fun i hi =>
      ⟨le_mul_sq_of_coeff_le (hCw s z hz i hi).2.2.2.1 (le_max_left _ _), le_mul_sq_of_coeff_le (hCw s z hz i hi).2.2.2.2.1 (le_max_left _ _),
        le_mul_sq_of_coeff_le (hCw s z hz i hi).2.2.2.2.2 (le_max_left _ _)⟩)

theorem scaledJetNormSq_le_of_scaledDerivBoundNearOrigin (hG : ScaleFunctionsProperties) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {k : ℕ} {a : ℝ}
    {C : ℕ → ℝ} (h : ∀ j ≤ k, ScaledDerivBoundNearOrigin a j (C j) f) {z : ℂ} (hz : z ∈ originComplement) (hz1 : ‖z‖ ≤ 1) :
    scaledJetNormSq k f z ≤ (∑ j ∈ Finset.range (k + 1), 4 ^ j * C j ^ 2) * (‖z‖ ^ a) ^ 2 := by
  obtain ⟨hr, -, hL2, hLr, -⟩ := scaleFunctions_bounds_near_origin hG hz hz1
  unfold scaledJetNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := by simp at hj; omega
  have hD := norm_nonneg (iteratedFDeriv ℝ j f z)
  have hL0 : 0 ≤ lengthScale z := le_trans hr.le hLr
  have h1 : lengthScale z ^ j ≤ 2 ^ j * ‖z‖ ^ j := by rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hL2 j
  have h2 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ 2 ^ j * (C j * ‖z‖ ^ a) := by
    calc _ ≤ 2 ^ j * ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ := mul_le_mul_of_nonneg_right h1 hD
      _ = 2 ^ j * (‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h j hjk z hz hz1) (by positivity)
  calc _ ≤ (2 ^ j * (C j * ‖z‖ ^ a)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = _ := by rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring

theorem sq_mul_le_of_rpow_bounds {w R r b a d T J : ℝ} (hr : 0 < r) (hw0 : 0 ≤ w) (hw : w ≤ 6 * R * r ^ b) (hJ : J ≤ T * (r ^ a) ^ 2)
    (hJ0 : 0 ≤ J) (hab : b + a = d) : w ^ 2 * J ≤ 36 * T * (R ^ 2 * (r ^ d) ^ 2) := by
  have h1 : w ^ 2 ≤ (6 * R * r ^ b) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  calc w ^ 2 * J ≤ (6 * R * r ^ b) ^ 2 * (T * (r ^ a) ^ 2) := mul_le_mul h1 hJ hJ0 (sq_nonneg _)
    _ = _ := by rw [← hab, Real.rpow_add hr]; ring

theorem scaledJetNormSq_invWeightOperator_le_near_origin (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (k : ℕ) : ∃ K, 0 ≤ K ∧
    ∀ s (v U : ℂ → FieldSpace), ContDiffOn ℝ ∞ v originComplement → Set.EqOn U (fun z => invWeightOperator D s z (v z)) originComplement →
    ∀ (d : ℝ) (C : ℕ → ℝ), (∀ j ≤ k, WeightedBounds (D.weightParameter s) d j (C j) v) → ∀ z ∈ originComplement, ‖z‖ ≤ 1 →
    scaledJetNormSq k U z ≤ K * (∑ j ∈ Finset.range (k + 1), 4 ^ j * C j ^ 2) * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := scaledJetNormSq_invWeightOperator_le_components hJ hM D hD k
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -⟩ := hM.2.2.2.2.2.2 D hD
  refine ⟨K * 108, by positivity, fun s v U hv hU d C hB z hz hz1 => ?_⟩
  have h0 := (hK s v U hv hU).2 z hz
  obtain ⟨-, ta, -, th, -, tf⟩ := weights_bounds_near_origin hG hM D hD s hz hz1
  have hr : 0 < ‖z‖ := (scaleFunctions_bounds_near_origin hG hz hz1).1
  have jA := scaledJetNormSq_le_of_scaledDerivBoundNearOrigin hG (fun j hj => (hB j hj).base_bound_near_origin) hz hz1
  have jB := scaledJetNormSq_le_of_scaledDerivBoundNearOrigin hG (fun j hj => (hB j hj).fibre_bound_near_origin) hz hz1
  have jF := scaledJetNormSq_le_of_scaledDerivBoundNearOrigin hG (fun j hj => (hB j hj).spinor_bound_near_origin) hz hz1
  have eA' := sq_mul_le_of_rpow_bounds hr (inv_nonneg.2 (hwa.pos s z hz).le) ta jA (scaledJetNormSq_nonneg _ _ _) (d := d)
    (by show D.coneExponentAt s - 1 / 10 + (1 / 10 + d - D.coneExponentAt s) = d; ring)
  have eB' := sq_mul_le_of_rpow_bounds hr (inv_nonneg.2 (hwh.pos s z hz).le) th jB (scaledJetNormSq_nonneg _ _ _) (d := d) (by ring)
  have eF' := sq_mul_le_of_rpow_bounds hr (inv_nonneg.2 (hwf.pos s z hz).le) tf jF (scaledJetNormSq_nonneg _ _ _) (d := d)
    (by show D.coneExponentAt s / 2 + (d - D.coneExponentAt s / 2) = d; ring)
  calc _ ≤ _ := h0
    _ ≤ K * (36 * (∑ j ∈ Finset.range (k + 1), 4 ^ j * C j ^ 2) * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2) +
        36 * (∑ j ∈ Finset.range (k + 1), 4 ^ j * C j ^ 2) * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2) +
        36 * (∑ j ∈ Finset.range (k + 1), 4 ^ j * C j ^ 2) * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add eA' eB') eF') hK0
    _ = _ := by ring

theorem scaledJetNormSq_le_sum_sq_iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (k : ℕ) {z : ℂ}
    (h0 : 0 ≤ lengthScale z) (h1 : lengthScale z ≤ 1) : scaledJetNormSq k f z ≤ ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j f z ^ 2 := by
  unfold scaledJetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  have hD := norm_nonneg (iteratedFDeriv ℝ j f z)
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hD (pow_le_one₀ h0 h1)) 2

theorem scaledJetNormSq_invWeightOperator_le_away_from_origin (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (k : ℕ) : ∃ K, 0 ≤ K ∧
    ∀ s (v U : ℂ → FieldSpace), ContDiffOn ℝ ∞ v originComplement → Set.EqOn U (fun z => invWeightOperator D s z (v z)) originComplement →
    ∀ z, 1 / 2 ≤ ‖z‖ → scaledJetNormSq k U z ≤ K * (slowWeight z ^ 2 * coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := scaledJetNormSq_invWeightOperator_le_components hJ hM D hD k
  set P := ‖connectionEvenComponents‖ ^ 2 + ‖connectionOddComponents‖ ^ 2 + ‖matterComponent‖ ^ 2 with hP
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨K * (3 * P), by positivity, fun s v U hv hU z hz => ?_⟩
  have hzO : z ∈ originComplement := half_le_norm_subset_puncturedPlane hz
  have h0 := (hK s v U hv hU).2 z hzO
  obtain ⟨hR, hL, hL1, hl, hW⟩ := scaleFunctions_bounds_away_from_origin hG hM hz
  obtain ⟨-, fa, -, fh, -, ff⟩ := weights_bounds_away_from_origin hG hM D hD s hz
  have js := scaledJetNormSq_le_sum_sq_iteratedFDerivNorm v k (by linarith) hL1
  have S0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ju0 := scaledJetNormSq_nonneg k v z
  have jA : scaledJetNormSq k (fun w => connectionEvenComponents (v w)) z ≤ P * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2 :=
    le_trans (scaledJetNormSq_comp_clm_le hJ connectionEvenComponents k hv hzO) (mul_le_mul (by rw [hP]; nlinarith [sq_nonneg ‖connectionOddComponents‖, sq_nonneg ‖matterComponent‖]) js ju0 hP0)
  have jB : scaledJetNormSq k (fun w => connectionOddComponents (v w)) z ≤ P * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2 :=
    le_trans (scaledJetNormSq_comp_clm_le hJ connectionOddComponents k hv hzO) (mul_le_mul (by rw [hP]; nlinarith [sq_nonneg ‖connectionEvenComponents‖, sq_nonneg ‖matterComponent‖]) js ju0 hP0)
  have jF : scaledJetNormSq k (fun w => matterComponent (v w)) z ≤ P * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2 :=
    le_trans (scaledJetNormSq_comp_clm_le hJ matterComponent k hv hzO) (mul_le_mul (by rw [hP]; nlinarith [sq_nonneg ‖connectionOddComponents‖, sq_nonneg ‖connectionEvenComponents‖]) js ju0 hP0)
  have hRW : 0 ≤ slowWeight z ^ 2 * coshWeight z := by positivity
  calc _ ≤ _ := h0
    _ ≤ K * (slowWeight z ^ 2 * coshWeight z * (P * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2) +
        slowWeight z ^ 2 * coshWeight z * (P * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2) +
        slowWeight z ^ 2 * coshWeight z * (P * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul fa jA (scaledJetNormSq_nonneg _ _ _) hRW)
        (mul_le_mul fh jB (scaledJetNormSq_nonneg _ _ _) hRW)) (mul_le_mul ff jF (scaledJetNormSq_nonneg _ _ _) hRW)) hK0
    _ = _ := by ring

end WeightedFieldDecomposition
end MonopoleEquations
