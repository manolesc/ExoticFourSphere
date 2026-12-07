import MonopoleEquations.WeightedAnalysis.InverseWeightOperatorJetBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

theorem volume_restrict_puncturedPlane : (volume : Measure ℂ).restrict originComplement = volume :=
  Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))

theorem integrable_and_integral_le_add_of_le {f g h : ℂ → ℝ} (hfc : ContinuousOn f originComplement) (hf0 : ∀ z, 0 ≤ f z) (hg : Integrable g)
    (hg0 : ∀ z, 0 ≤ g z) (hh : IntegrableOn h {z : ℂ | 1 / 2 ≤ ‖z‖}) (h1 : ∀ z ∈ originComplement, ‖z‖ ≤ 1 → f z ≤ g z)
    (h2 : ∀ z, 1 / 2 ≤ ‖z‖ → f z ≤ h z) :
    Integrable f ∧ ∫ z, f z ≤ (∫ z, g z) + ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, h z := by
  have mT : MeasurableSet (originComplement \ {z : ℂ | 1 / 2 ≤ ‖z‖}) := isOpen_puncturedPlane.measurableSet.diff measurableSet_half_le_norm
  have hT : ∀ z ∈ originComplement \ {z : ℂ | 1 / 2 ≤ ‖z‖}, f z ≤ g z := fun z hz => by
    have h3 : ¬ (1 / 2 ≤ ‖z‖) := hz.2
    exact h1 z hz.1 (by linarith [not_le.1 h3])
  have iT : IntegrableOn f (originComplement \ {z : ℂ | 1 / 2 ≤ ‖z‖}) :=
    Integrable.mono' hg.integrableOn ((hfc.mono Set.sdiff_subset).aestronglyMeasurable mT)
      (ae_restrict_of_forall_mem mT fun z hz => by rw [Real.norm_of_nonneg (hf0 z)]; exact hT z hz)
  have iF : IntegrableOn f {z : ℂ | 1 / 2 ≤ ‖z‖} :=
    Integrable.mono' hh ((hfc.mono half_le_norm_subset_puncturedPlane).aestronglyMeasurable measurableSet_half_le_norm)
      (ae_restrict_of_forall_mem measurableSet_half_le_norm fun z hz => by rw [Real.norm_of_nonneg (hf0 z)]; exact h2 z hz)
  have hU : (originComplement \ {z : ℂ | 1 / 2 ≤ ‖z‖}) ∪ {z : ℂ | 1 / 2 ≤ ‖z‖} = originComplement := Set.sdiff_union_of_subset half_le_norm_subset_puncturedPlane
  have iO : IntegrableOn f originComplement := hU ▸ iT.union iF
  have hi : Integrable f := by rw [IntegrableOn, volume_restrict_puncturedPlane] at iO; exact iO
  refine ⟨hi, ?_⟩
  calc ∫ z, f z = ∫ z in originComplement, f z := by rw [volume_restrict_puncturedPlane]
    _ = (∫ z in originComplement \ {z : ℂ | 1 / 2 ≤ ‖z‖}, f z) + ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, f z := by
      rw [← setIntegral_union Set.disjoint_sdiff_left measurableSet_half_le_norm iT iF, hU]
    _ ≤ (∫ z in originComplement \ {z : ℂ | 1 / 2 ≤ ‖z‖}, g z) + ∫ z in {z : ℂ | 1 / 2 ≤ ‖z‖}, h z :=
      add_le_add (setIntegral_mono_on iT hg.integrableOn mT hT) (setIntegral_mono_on iF hh measurableSet_half_le_norm h2)
    _ ≤ _ := by
      exact add_le_add_left (setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)) _

theorem exists_slowWeight_rpow_mul_le (hG : ScaleFunctionsProperties) {p d : ℝ} (hd : 0 < d ∨ (d = 0 ∧ p ≤ -3)) : ∃ Cg, 0 ≤ Cg ∧ ∀ z ∈ originComplement, ‖z‖ ≤ 1 →
    slowWeight z ^ (2 * p) * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2) ≤ Cg * slowWeight z ^ (-4 : ℝ) := by
  have hR : ∀ z, 1 ≤ slowWeight z := fun z => (hG.2.2.1 z).2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpow, -⟩ := hG
  rcases hd with hd | ⟨rfl, hp⟩
  · obtain ⟨C, hC⟩ := hpow (2 * d) (by positivity) (-2 * p - 6)
    refine ⟨max C 0, le_max_right _ _, fun z hz hz1 => ?_⟩
    have hρ : 0 < slowWeight z := by linarith [hR z]
    have h1 : (‖z‖ ^ d) ^ 2 ≤ max C 0 * slowWeight z ^ (-2 * p - 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), mul_comm d]
      exact le_trans (hC z hz hz1) (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hρ.le _))
    calc _ ≤ slowWeight z ^ (2 * p) * (slowWeight z ^ 2 * (max C 0 * slowWeight z ^ (-2 * p - 6))) := by gcongr
      _ = max C 0 * (slowWeight z ^ (2 * p) * slowWeight z ^ (2 : ℝ) * slowWeight z ^ (-2 * p - 6)) := by rw [Real.rpow_two]; ring
      _ = _ := by rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 2; ring
  · refine ⟨1, zero_le_one, fun z hz hz1 => ?_⟩
    have hρ : 0 < slowWeight z := by linarith [hR z]
    rw [Real.rpow_zero, one_pow, mul_one, one_mul, ← Real.rpow_two, ← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_le (hR z) (by linarith)

theorem continuousOn_weightedNormIntegrand (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) {U : ℂ → FieldSpace} (hU : ContDiffOn ℝ ∞ U originComplement) (p : ℝ) (k : ℕ) :
    ContinuousOn (weightedNormIntegrand p k U) originComplement := by
  have hER := hG.2.2.1
  obtain ⟨-, -, -, -, -, hell, hrho, -⟩ := hG
  show ContinuousOn (fun z => slowWeight z ^ (2 * p) * scaledJetNormSq k U z / lengthScale z ^ 2) originComplement
  exact ((hrho.contDiffOn.continuousOn.rpow_const (fun z _ => Or.inl (by linarith [(hER z).2.2.1]))).mul
    ((hJ FieldSpace FieldSpace FieldSpace k).1 U hU).1).div (hell.contDiffOn.continuousOn.pow 2) (fun z _ => pow_ne_zero 2 (hER z).1.ne')

theorem exists_bound_weightedNormSq_invWeightOperator (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (k : ℕ) (p d : ℝ)
    (hd : 0 < d ∨ (d = 0 ∧ p ≤ -3)) (C : ℕ → ℝ) : ∃ C', ∀ s (v U : ℂ → FieldSpace), ContDiffOn ℝ ∞ v originComplement →
    (∀ j ≤ k, WeightedBounds (D.weightParameter s) d j (C j) v) → Set.EqOn U (fun z => invWeightOperator D s z (v z)) originComplement →
    ContDiffOn ℝ ∞ U originComplement ∧ Integrable (weightedNormIntegrand p k U) ∧ weightedNormSq p k U ≤ C' := by
  obtain ⟨K0, -, hK0⟩ := scaledJetNormSq_invWeightOperator_le_components hJ hM D hD k
  obtain ⟨K1, hK10, hK1⟩ := scaledJetNormSq_invWeightOperator_le_near_origin hJ hG hM D hD k
  obtain ⟨K2, hK20, hK2⟩ := scaledJetNormSq_invWeightOperator_le_away_from_origin hJ hG hM D hD k
  obtain ⟨Cg, hCg0, hCg⟩ := exists_slowWeight_rpow_mul_le hG hd
  obtain ⟨Ce, hCe⟩ := exists_slowWeight_rpow_le_mul_exp hG (q := 2 * p + 2) (d := d) (hd.imp id fun h => ⟨h.1, by linarith [h.2]⟩)
  have hER := hG.2.2.1
  have hI0 : Integrable (fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := hG.2.2.2.2.2.2.2.2.2.2.1
  set T := ∑ j ∈ Finset.range (k + 1), 4 ^ j * C j ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨K1 * T * Cg * (∫ z, slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) + 4 * K2 * max Ce 0 * ∑ j ∈ Finset.range (k + 1), C j,
    fun s v U hv hB hU => ?_⟩
  have hUs := (hK0 s v U hv hU).1
  have hρ : ∀ z, 0 < slowWeight z := fun z => by linarith [(hER z).2.2.1]
  have key := integrable_and_integral_le_add_of_le (f := weightedNormIntegrand p k U) (g := fun z => K1 * T * Cg * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2))
    (h := fun z => 4 * K2 * max Ce 0 * ∑ j ∈ Finset.range (k + 1), coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j v z ^ 2)
    (continuousOn_weightedNormIntegrand hJ hG hUs p k)
    (fun z => div_nonneg (mul_nonneg (Real.rpow_nonneg (hρ z).le _) (scaledJetNormSq_nonneg _ _ _)) (sq_nonneg _))
    (hI0.const_mul _)
    (fun z => mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (hρ z).le _) (sq_nonneg _)))
    ((integrable_finsetSum _ fun j hj => (hB j (by simp at hj; omega)).bound_away_from_origin.1).const_mul _)
    (fun z hz hz1 => by
      have h1 := hK1 s v U hv hU d C hB z hz hz1
      have h2 := hCg z hz hz1
      have hl : 0 < lengthScale z ^ 2 := pow_pos (hER z).1 2
      have hp0 := Real.rpow_nonneg (hρ z).le (2 * p)
      show slowWeight z ^ (2 * p) * scaledJetNormSq k U z / lengthScale z ^ 2 ≤ _
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hl.le
      calc _ ≤ slowWeight z ^ (2 * p) * (K1 * T * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2)) := mul_le_mul_of_nonneg_left h1 hp0
        _ = K1 * T * (slowWeight z ^ (2 * p) * (slowWeight z ^ 2 * (‖z‖ ^ d) ^ 2)) := by ring
        _ ≤ K1 * T * (Cg * slowWeight z ^ (-4 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring)
    (fun z hz => by
      have h1 := hK2 s v U hv hU z hz
      have h2 := hCe z hz
      obtain ⟨hR, hL, hL1, -, hW⟩ := scaleFunctions_bounds_away_from_origin hG hM hz
      have hl : 0 < lengthScale z ^ 2 := pow_pos (hER z).1 2
      have hp0 := Real.rpow_nonneg (hρ z).le (2 * p)
      have S0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h3 : slowWeight z ^ (2 * p) * slowWeight z ^ 2 ≤ max Ce 0 * Real.exp (d * ‖z‖) := by
        rw [← Real.rpow_two, ← Real.rpow_add (hρ z)]
        exact le_trans h2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      have h4 : (1 : ℝ) ≤ 4 * lengthScale z ^ 2 := by nlinarith
      show slowWeight z ^ (2 * p) * scaledJetNormSq k U z / lengthScale z ^ 2 ≤ _
      rw [div_le_iff₀ hl, ← Finset.mul_sum]
      have hX : 0 ≤ K2 * (max Ce 0 * Real.exp (d * ‖z‖) * (coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2)) := by
        have := le_max_right Ce 0
        have := (Real.exp_pos (d * ‖z‖)).le
        positivity
      calc _ ≤ slowWeight z ^ (2 * p) * (K2 * (slowWeight z ^ 2 * coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hp0
        _ = K2 * (slowWeight z ^ (2 * p) * slowWeight z ^ 2 * (coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2)) := by ring
        _ ≤ K2 * (max Ce 0 * Real.exp (d * ‖z‖) * (coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2)) := by
            gcongr
        _ ≤ K2 * (max Ce 0 * Real.exp (d * ‖z‖) * (coshWeight z * ∑ j ∈ Finset.range (k + 1), iteratedFDerivNorm j v z ^ 2)) *
            (4 * lengthScale z ^ 2) := le_mul_of_one_le_right hX h4
        _ = _ := by ring)
  refine ⟨hUs, key.1, le_trans key.2 ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j hj => (hB j (by simp at hj; omega)).bound_away_from_origin.1]
  have := le_max_right Ce 0
  gcongr with j hj
  exact (hB j (by simp at hj; omega)).bound_away_from_origin.2
end WeightedFieldDecomposition
end MonopoleEquations
