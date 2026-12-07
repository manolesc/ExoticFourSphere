import MonopoleEquations.WeightedAnalysis.WeightedL2BoundCriteria
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

theorem scaledDerivBoundNearOrigin_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a C C' : ℝ} {j : ℕ} {f : ℂ → A}
    (h : ScaledDerivBoundNearOrigin a j C f) (hC : C ≤ C') : ScaledDerivBoundNearOrigin a j C' f := fun z hz hz1 =>
  le_trans (h z hz hz1) (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg z) a))
theorem weightedL2BoundAwayFromOrigin_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {d C C' : ℝ} {j : ℕ} {f : ℂ → A}
    (h : WeightedL2BoundAwayFromOrigin d j C f) (hC : C ≤ C') : WeightedL2BoundAwayFromOrigin d j C' f := ⟨h.1, h.2.trans hC⟩

theorem mem_rapidEquivariantSubmodule_spec (u : rapidEquivariantSubmodule fieldNegationSymmetry) : IsRapidlyDecaying u.1 ∧ u.1 0 = 0 ∧ ∀ z, u.1 z = fieldNegationSymmetry (u.1 (-z)) := u.2

theorem variation_eq_weighted_components (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) : D.variation s u = fun z =>
    D.baseConnectionWeight s z • scaledEvenComponentsEmbedding D.sqrtTwiceCoupling (connectionEvenComponents (u z)) + D.fiberConnectionWeight s z • scaledOddComponentsEmbedding D.sqrtTwiceCoupling (connectionOddComponents (u z)) + D.spinorWeight s z • matterEmbedding (matterComponent (u z)) :=
  funext fun _ => fieldDiagonal_fieldCouplingScale_eq_sum _ _ _ _ _

theorem scaledJetNormSq_comp_clm_le (hJ : ScaledJetCalculus) {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : FieldSpace →L[ℝ] B) (k : ℕ)
    {f : ℂ → FieldSpace} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) : scaledJetNormSq k (fun w => L (f w)) z ≤ ‖L‖ ^ 2 * scaledJetNormSq k f z :=
  (hJ FieldSpace B B k).2.2.2.2.1 L f hf z hz

theorem sq_iteratedFDerivNorm_le_of_half_le_lengthScale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (j : ℕ) {z : ℂ}
    (hL : 1 / 2 ≤ lengthScale z) : iteratedFDerivNorm j f z ^ 2 ≤ 4 ^ j * scaledJetNormSq j f z := by
  have h1 := sq_scaled_iteratedFDerivNorm_le_scaledJetNormSq le_rfl f z (j := j)
  have h2 : 1 ≤ (2 * lengthScale z) ^ j := one_le_pow₀ (by linarith)
  have h3 : (4 : ℝ) ^ j * (lengthScale z ^ j * iteratedFDerivNorm j f z) ^ 2 = ((2 * lengthScale z) ^ j) ^ 2 * iteratedFDerivNorm j f z ^ 2 := by
    rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
  have h4 : 1 ≤ ((2 * lengthScale z) ^ j) ^ 2 := one_le_pow₀ h2
  have h5 : (4 : ℝ) ^ j * (lengthScale z ^ j * iteratedFDerivNorm j f z) ^ 2 ≤ 4 ^ j * scaledJetNormSq j f z :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith [sq_nonneg (iteratedFDerivNorm j f z)]

theorem exists_weightedL2BoundAwayFromOrigin_variation (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (u : rapidEquivariantSubmodule fieldNegationSymmetry) (hsm : ContDiffOn ℝ ∞ (D.variation s u.1) originComplement) (j : ℕ) : ∃ C, WeightedL2BoundAwayFromOrigin 0 j C (D.variation s u.1) := by
  obtain ⟨hu, -, hue⟩ := mem_rapidEquivariantSubmodule_spec u
  have hu0 : ContDiffOn ℝ ∞ u.1 originComplement := (hu 0).contDiffOn
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -⟩ := hM.2.2.2.2.2.2 D hD
  have sa := isWeightFamily_contDiffOn hwa s
  have sh := isWeightFamily_contDiffOn hwh s
  have sf := isWeightFamily_contDiffOn hwf s
  have gA : ContDiffOn ℝ ∞ (fun z => connectionEvenComponents (u.1 z)) originComplement := connectionEvenComponents.contDiff.comp_contDiffOn hu0
  have gB : ContDiffOn ℝ ∞ (fun z => connectionOddComponents (u.1 z)) originComplement := connectionOddComponents.contDiff.comp_contDiffOn hu0
  have gF : ContDiffOn ℝ ∞ (fun z => matterComponent (u.1 z)) originComplement := matterComponent.contDiff.comp_contDiffOn hu0
  obtain ⟨Cw, hCw⟩ := weights_scaledJetNormSq_le_uniform hM D hD j
  obtain ⟨K3, hK0, hK3⟩ := scaledJetNormSq_sum_three_weighted_le hJ j (scaledEvenComponentsEmbedding D.sqrtTwiceCoupling) (scaledOddComponentsEmbedding D.sqrtTwiceCoupling) matterEmbedding
  set P := ‖connectionEvenComponents‖ ^ 2 + ‖connectionOddComponents‖ ^ 2 + ‖matterComponent‖ ^ 2 with hP
  have hint : MeasureTheory.Integrable (weightedNormIntegrand 0 j u.1) :=
    ((hT FieldSpace FieldSpace FieldSpace).2.2.2.1 (-2) u.1 (hu (-2))).2.2.2.2 0 j (by norm_num)
  refine weightedL2BoundAwayFromOrigin_of_le_integrable (K := 4 ^ j * (K3 * (max Cw 0 * (12 * P)))) hsm hint fun z hz => ?_
  have hzO : z ∈ originComplement := half_le_norm_subset_puncturedPlane hz
  obtain ⟨hR, hL, hL1, hl, hW⟩ := scaleFunctions_bounds_away_from_origin hG hM hz
  obtain ⟨fa, -, fh, -, ff, -⟩ := weights_bounds_away_from_origin hG hM D hD s hz
  have h1 : scaledJetNormSq j (D.variation s u.1) z ≤ K3 * (max Cw 0 * (D.baseConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionEvenComponents (u.1 w)) z +
      D.fiberConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionOddComponents (u.1 w)) z + D.spinorWeight s z ^ 2 * scaledJetNormSq j (fun w => matterComponent (u.1 w)) z)) := by
    rw [variation_eq_weighted_components]
    exact hK3 (max Cw 0) (D.baseConnectionWeight s) (D.fiberConnectionWeight s) (D.spinorWeight s) _ _ _ sa sh sf gA gB gF z hzO (fun i hi =>
      ⟨le_mul_sq_of_coeff_le (hCw s z hzO i hi).1 (le_max_left _ _), le_mul_sq_of_coeff_le (hCw s z hzO i hi).2.1 (le_max_left _ _),
        le_mul_sq_of_coeff_le (hCw s z hzO i hi).2.2.1 (le_max_left _ _)⟩)
  have ju0 := scaledJetNormSq_nonneg j u.1 z
  have jA : scaledJetNormSq j (fun w => connectionEvenComponents (u.1 w)) z ≤ P * scaledJetNormSq j u.1 z :=
    le_trans (scaledJetNormSq_comp_clm_le hJ connectionEvenComponents j hu0 hzO) (mul_le_mul_of_nonneg_right (by rw [hP]; nlinarith [sq_nonneg ‖connectionOddComponents‖, sq_nonneg ‖matterComponent‖]) ju0)
  have jB : scaledJetNormSq j (fun w => connectionOddComponents (u.1 w)) z ≤ P * scaledJetNormSq j u.1 z :=
    le_trans (scaledJetNormSq_comp_clm_le hJ connectionOddComponents j hu0 hzO) (mul_le_mul_of_nonneg_right (by rw [hP]; nlinarith [sq_nonneg ‖connectionEvenComponents‖, sq_nonneg ‖matterComponent‖]) ju0)
  have jF : scaledJetNormSq j (fun w => matterComponent (u.1 w)) z ≤ P * scaledJetNormSq j u.1 z :=
    le_trans (scaledJetNormSq_comp_clm_le hJ matterComponent j hu0 hzO) (mul_le_mul_of_nonneg_right (by rw [hP]; nlinarith [sq_nonneg ‖connectionOddComponents‖, sq_nonneg ‖connectionEvenComponents‖]) ju0)
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hW0 : 0 ≤ coshWeight z := by linarith
  have mA : coshWeight z * D.baseConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionEvenComponents (u.1 w)) z ≤ 4 * (P * scaledJetNormSq j u.1 z) :=
    mul_le_mul fa jA (scaledJetNormSq_nonneg _ _ _) (by norm_num)
  have mB : coshWeight z * D.fiberConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionOddComponents (u.1 w)) z ≤ 4 * (P * scaledJetNormSq j u.1 z) :=
    mul_le_mul fh jB (scaledJetNormSq_nonneg _ _ _) (by norm_num)
  have mF : coshWeight z * D.spinorWeight s z ^ 2 * scaledJetNormSq j (fun w => matterComponent (u.1 w)) z ≤ 4 * (P * scaledJetNormSq j u.1 z) :=
    mul_le_mul ff jF (scaledJetNormSq_nonneg _ _ _) (by norm_num)
  have hwd : scaledJetNormSq j u.1 z ≤ weightedNormIntegrand 0 j u.1 z := by
    unfold weightedNormIntegrand
    rw [mul_zero, Real.rpow_zero, one_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_one₀ (n := 2) (by linarith : (0:ℝ) ≤ lengthScale z) hL1]
  have hC0 : 0 ≤ max Cw 0 := le_max_right _ _
  rw [zero_mul, Real.exp_zero, mul_one]
  calc coshWeight z * iteratedFDerivNorm j (D.variation s u.1) z ^ 2 ≤ coshWeight z * (4 ^ j * scaledJetNormSq j (D.variation s u.1) z) :=
        mul_le_mul_of_nonneg_left (sq_iteratedFDerivNorm_le_of_half_le_lengthScale _ j hL) hW0
    _ ≤ coshWeight z * (4 ^ j * (K3 * (max Cw 0 * (D.baseConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionEvenComponents (u.1 w)) z +
      D.fiberConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionOddComponents (u.1 w)) z + D.spinorWeight s z ^ 2 * scaledJetNormSq j (fun w => matterComponent (u.1 w)) z)))) := by
        gcongr
    _ = 4 ^ j * (K3 * (max Cw 0 * (coshWeight z * D.baseConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionEvenComponents (u.1 w)) z +
      coshWeight z * D.fiberConnectionWeight s z ^ 2 * scaledJetNormSq j (fun w => connectionOddComponents (u.1 w)) z + coshWeight z * D.spinorWeight s z ^ 2 * scaledJetNormSq j (fun w => matterComponent (u.1 w)) z))) := by
        ring
    _ ≤ 4 ^ j * (K3 * (max Cw 0 * (12 * P * scaledJetNormSq j u.1 z))) := by
        gcongr; linarith
    _ ≤ 4 ^ j * (K3 * (max Cw 0 * (12 * P * weightedNormIntegrand 0 j u.1 z))) := by
        gcongr
    _ = _ := by ring

theorem weightedVariation_and_weightedConfiguration (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hM : WeightProperties) (fb : FieldComponentProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (u : rapidEquivariantSubmodule fieldNegationSymmetry) : WeightedVariation (D.weightParameter s) (D.variation s u.1) ∧ WeightedConfiguration (D.weightParameter s) (D.torusParameter s) (D.configuration s u.1) := by
  obtain ⟨hu, -, hue⟩ := mem_rapidEquivariantSubmodule_spec u
  have hu0 : ContDiffOn ℝ ∞ u.1 originComplement := (hu 0).contDiffOn
  obtain ⟨-, -, -, -, -, -, hwa, hwh, hwf, -⟩ := hM.2.2.2.2.2.2 D hD
  have sa := isWeightFamily_contDiffOn hwa s
  have sh := isWeightFamily_contDiffOn hwh s
  have sf := isWeightFamily_contDiffOn hwf s
  have gA : ContDiffOn ℝ ∞ (fun z => connectionEvenComponents (u.1 z)) originComplement := connectionEvenComponents.contDiff.comp_contDiffOn hu0
  have gB : ContDiffOn ℝ ∞ (fun z => connectionOddComponents (u.1 z)) originComplement := connectionOddComponents.contDiff.comp_contDiffOn hu0
  have gF : ContDiffOn ℝ ∞ (fun z => matterComponent (u.1 z)) originComplement := matterComponent.contDiff.comp_contDiffOn hu0
  have hsm : ContDiffOn ℝ ∞ (D.variation s u.1) originComplement := by
    rw [variation_eq_weighted_components]
    exact ((sa.smul ((scaledEvenComponentsEmbedding D.sqrtTwiceCoupling).contDiff.comp_contDiffOn gA)).add (sh.smul ((scaledOddComponentsEmbedding D.sqrtTwiceCoupling).contDiff.comp_contDiffOn gB))).add
      (sf.smul (matterEmbedding.contDiff.comp_contDiffOn gF))
  have hW : WeightedVariation (D.weightParameter s) (D.variation s u.1) := by
    refine ⟨hsm, fun z _ => ?_, fun j => ?_⟩
    · show D.fieldNormalization s z (u.1 z) = fieldNegationSymmetry (D.fieldNormalization s (-z) (u.1 (-z)))
      rw [hue z]
      exact congrArg (fun L : FieldSpace →L[ℝ] FieldSpace => L (u.1 (-z))) (fieldNormalization_equivariant fb hM D hD s z).1
    obtain ⟨Cu, hCu⟩ := (hu 0).scaledJetNormSq_le j
    have hCu' : ∀ z ∈ originComplement, ∀ i ≤ j, scaledJetNormSq i u.1 z ≤ Cu := fun z hz i hi => by
      have := hCu z hz; simp only [mul_zero, Real.rpow_zero, mul_one] at this; exact le_trans (scaledJetNormSq_mono hi _ _) this
    obtain ⟨Cw, hCw⟩ := weights_scaledJetNormSq_le_uniform hM D hD j
    obtain ⟨Cj, hCj0, hCj⟩ := scaledJetNormSq_weight_smul_le (A := GaugeAlgebra × GaugeAlgebra) hJ j
    obtain ⟨Cj', hCj0', hCj'⟩ := scaledJetNormSq_weight_smul_le (A := MatterSpace) hJ j
    obtain ⟨CA, tA⟩ : ∃ C, ScaledDerivBoundNearOrigin (1 / 10 - D.coneExponentAt s) j C (fun z => D.baseConnectionWeight s z • (connectionEvenComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling) (u.1 z)) := by
      refine ⟨√(max (Cj * Cw * ‖connectionEvenComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling‖ ^ 2 * Cu) 0) * 4, ?_⟩
      refine scaledDerivBoundNearOrigin_of_pointwise hG fun z hz hz1 => ⟨(hwa.pos s z hz).le, (weights_bounds_near_origin hG hM D hD s hz hz1).1, ?_⟩
      have h1 := hCj (D.baseConnectionWeight s) (fun w => (connectionEvenComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling) (u.1 w)) Cw sa
        ((connectionEvenComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling).contDiff.comp_contDiffOn hu0) z hz (fun i hi => (hCw s z hz i hi).1)
      have h2 := scaledJetNormSq_comp_clm_le hJ (connectionEvenComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling) j hu0 hz
      have h3 := hCu' z hz j le_rfl
      have hP : 0 ≤ Cw * D.baseConnectionWeight s z ^ 2 := le_trans (scaledJetNormSq_nonneg 0 _ z) (hCw s z hz 0 (Nat.zero_le _)).1
      calc _ ≤ _ := h1
        _ ≤ Cj * (Cw * D.baseConnectionWeight s z ^ 2) * (‖connectionEvenComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling‖ ^ 2 * Cu) := by
          gcongr; exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
        _ = _ := by ring
    obtain ⟨CB, tB⟩ : ∃ C, ScaledDerivBoundNearOrigin (-(1 / 10)) j C (fun z => D.fiberConnectionWeight s z • (connectionOddComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling) (u.1 z)) := by
      refine ⟨√(max (Cj * Cw * ‖connectionOddComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling‖ ^ 2 * Cu) 0) * 4, ?_⟩
      refine scaledDerivBoundNearOrigin_of_pointwise hG fun z hz hz1 => ⟨(hwh.pos s z hz).le, (weights_bounds_near_origin hG hM D hD s hz hz1).2.2.1, ?_⟩
      have h1 := hCj (D.fiberConnectionWeight s) (fun w => (connectionOddComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling) (u.1 w)) Cw sh
        ((connectionOddComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling).contDiff.comp_contDiffOn hu0) z hz (fun i hi => (hCw s z hz i hi).2.1)
      have h2 := scaledJetNormSq_comp_clm_le hJ (connectionOddComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling) j hu0 hz
      have h3 := hCu' z hz j le_rfl
      have hP : 0 ≤ Cw * D.fiberConnectionWeight s z ^ 2 := le_trans (scaledJetNormSq_nonneg 0 _ z) (hCw s z hz 0 (Nat.zero_le _)).2.1
      calc _ ≤ _ := h1
        _ ≤ Cj * (Cw * D.fiberConnectionWeight s z ^ 2) * (‖connectionOddComponents ∘L fieldCouplingScale D.sqrtTwiceCoupling‖ ^ 2 * Cu) := by
          gcongr; exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
        _ = _ := by ring
    obtain ⟨CF, tF⟩ : ∃ C, ScaledDerivBoundNearOrigin (-(D.coneExponentAt s / 2)) j C (fun z => D.spinorWeight s z • (matterComponent ∘L fieldCouplingScale D.sqrtTwiceCoupling) (u.1 z)) := by
      refine ⟨√(max (Cj' * Cw * ‖matterComponent ∘L fieldCouplingScale D.sqrtTwiceCoupling‖ ^ 2 * Cu) 0) * 4, ?_⟩
      refine scaledDerivBoundNearOrigin_of_pointwise hG fun z hz hz1 => ⟨(hwf.pos s z hz).le, (weights_bounds_near_origin hG hM D hD s hz hz1).2.2.2.2.1, ?_⟩
      have h1 := hCj' (D.spinorWeight s) (fun w => (matterComponent ∘L fieldCouplingScale D.sqrtTwiceCoupling) (u.1 w)) Cw sf
        ((matterComponent ∘L fieldCouplingScale D.sqrtTwiceCoupling).contDiff.comp_contDiffOn hu0) z hz (fun i hi => (hCw s z hz i hi).2.2.1)
      have h2 := scaledJetNormSq_comp_clm_le hJ (matterComponent ∘L fieldCouplingScale D.sqrtTwiceCoupling) j hu0 hz
      have h3 := hCu' z hz j le_rfl
      have hP : 0 ≤ Cw * D.spinorWeight s z ^ 2 := le_trans (scaledJetNormSq_nonneg 0 _ z) (hCw s z hz 0 (Nat.zero_le _)).2.2.1
      calc _ ≤ _ := h1
        _ ≤ Cj' * (Cw * D.spinorWeight s z ^ 2) * (‖matterComponent ∘L fieldCouplingScale D.sqrtTwiceCoupling‖ ^ 2 * Cu) := by
          gcongr; exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
        _ = _ := by ring
    obtain ⟨Cf, hf⟩ := exists_weightedL2BoundAwayFromOrigin_variation hJ hG hT hM D hD s u hsm j
    refine ⟨max (max CA CB) (max CF Cf), ⟨?_, ?_, ?_, weightedL2BoundAwayFromOrigin_mono hf (le_trans (le_max_right _ _) (le_max_right _ _))⟩⟩
    · have e : (1 / 10 + 0 - coneExponent (D.weightParameter s)) = 1 / 10 - D.coneExponentAt s := by rw [add_zero]; rfl
      rw [e]; exact scaledDerivBoundNearOrigin_mono tA (le_trans (le_max_left _ _) (le_max_left _ _))
    · rw [add_zero]; exact scaledDerivBoundNearOrigin_mono tB (le_trans (le_max_right _ _) (le_max_left _ _))
    · have e : (0 - coneExponent (D.weightParameter s) / 2) = -(D.coneExponentAt s / 2) := by rw [zero_sub]; rfl
      rw [e]; exact scaledDerivBoundNearOrigin_mono tF (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨hW, ?_⟩
  show WeightedVariation _ (D.referenceConfigurationAt s + D.variation s u.1 - D.referenceConfigurationAt s)
  rw [add_sub_cancel_left]; exact hW
end WeightedFieldDecomposition
end MonopoleEquations
