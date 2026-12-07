import MonopoleEquations.WeightedAnalysis.ScaleFunctionWeightBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace WeightedFieldDecomposition

theorem scaledJetNormSq_sum_three_weighted_le (hJ : ScaledJetCalculus) {A1 A2 A3 : Type} [NormedAddCommGroup A1] [NormedSpace ℝ A1] [NormedAddCommGroup A2]
    [NormedSpace ℝ A2] [NormedAddCommGroup A3] [NormedSpace ℝ A3]
    (k : ℕ) (L1 : A1 →L[ℝ] FieldSpace) (L2 : A2 →L[ℝ] FieldSpace) (L3 : A3 →L[ℝ] FieldSpace) : ∃ C, 0 ≤ C ∧
    ∀ (Cw : ℝ) (m1 m2 m3 : ℂ → ℝ) (g1 : ℂ → A1) (g2 : ℂ → A2) (g3 : ℂ → A3),
    ContDiffOn ℝ ∞ m1 originComplement → ContDiffOn ℝ ∞ m2 originComplement → ContDiffOn ℝ ∞ m3 originComplement →
    ContDiffOn ℝ ∞ g1 originComplement → ContDiffOn ℝ ∞ g2 originComplement → ContDiffOn ℝ ∞ g3 originComplement → ∀ z ∈ originComplement,
    (∀ i ≤ k, scaledJetNormSq i m1 z ≤ Cw * m1 z ^ 2 ∧ scaledJetNormSq i m2 z ≤ Cw * m2 z ^ 2 ∧ scaledJetNormSq i m3 z ≤ Cw * m3 z ^ 2) →
    scaledJetNormSq k (fun w => m1 w • L1 (g1 w) + m2 w • L2 (g2 w) + m3 w • L3 (g3 w)) z ≤
      C * (Cw * (m1 z ^ 2 * scaledJetNormSq k g1 z + m2 z ^ 2 * scaledJetNormSq k g2 z + m3 z ^ 2 * scaledJetNormSq k g3 z)) := by
  obtain ⟨Cj, hCj0, hCj⟩ := scaledJetNormSq_weight_smul_le (A := FieldSpace) hJ k
  set S := ‖L1‖ ^ 2 + ‖L2‖ ^ 2 + ‖L3‖ ^ 2
  refine ⟨4 * Cj * S, by positivity, fun Cw m1 m2 m3 g1 g2 g3 hm1 hm2 hm3 hg1 hg2 hg3 z hz hb => ?_⟩
  have one : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (L : B →L[ℝ] FieldSpace) (g : ℂ → B) (m : ℂ → ℝ),
      ContDiffOn ℝ ∞ m originComplement → ContDiffOn ℝ ∞ g originComplement → (∀ i ≤ k, scaledJetNormSq i m z ≤ Cw * m z ^ 2) → ‖L‖ ^ 2 ≤ S →
      scaledJetNormSq k (fun w => m w • L (g w)) z ≤ Cj * S * (Cw * m z ^ 2 * scaledJetNormSq k g z) := by
    intro B _ _ L g m hm hg hbm hL
    have hP : 0 ≤ Cw * m z ^ 2 := le_trans (scaledJetNormSq_nonneg 0 m z) (hbm 0 (Nat.zero_le _))
    have h1 := hCj m (fun w => L (g w)) Cw hm (L.contDiff.comp_contDiffOn hg) z hz hbm
    have h2 := (hJ B FieldSpace FieldSpace k).2.2.2.2.1 L g hg z hz
    have hg0 := scaledJetNormSq_nonneg k g z
    calc _ ≤ Cj * (Cw * m z ^ 2) * scaledJetNormSq k (fun w => L (g w)) z := h1
      _ ≤ Cj * (Cw * m z ^ 2) * (‖L‖ ^ 2 * scaledJetNormSq k g z) := by gcongr
      _ ≤ Cj * (Cw * m z ^ 2) * (S * scaledJetNormSq k g z) := by gcongr
      _ = _ := by ring
  have hS1 : ‖L1‖ ^ 2 ≤ S := by simp only [S]; nlinarith [sq_nonneg ‖L2‖, sq_nonneg ‖L3‖]
  have hS2 : ‖L2‖ ^ 2 ≤ S := by simp only [S]; nlinarith [sq_nonneg ‖L1‖, sq_nonneg ‖L3‖]
  have hS3 : ‖L3‖ ^ 2 ≤ S := by simp only [S]; nlinarith [sq_nonneg ‖L2‖, sq_nonneg ‖L1‖]
  have e1 := one L1 g1 m1 hm1 hg1 (fun i hi => (hb i hi).1) hS1
  have e2 := one L2 g2 m2 hm2 hg2 (fun i hi => (hb i hi).2.1) hS2
  have e3 := one L3 g3 m3 hm3 hg3 (fun i hi => (hb i hi).2.2) hS3
  have s1 : ContDiffOn ℝ ∞ (fun w => m1 w • L1 (g1 w)) originComplement := hm1.smul (L1.contDiff.comp_contDiffOn hg1)
  have s2 : ContDiffOn ℝ ∞ (fun w => m2 w • L2 (g2 w)) originComplement := hm2.smul (L2.contDiff.comp_contDiffOn hg2)
  have s3 : ContDiffOn ℝ ∞ (fun w => m3 w • L3 (g3 w)) originComplement := hm3.smul (L3.contDiff.comp_contDiffOn hg3)
  have a := scaledJetNormSq_add_le (f := (fun w => m1 w • L1 (g1 w)) + (fun w => m2 w • L2 (g2 w))) (s1.add s2) s3 k hz
  have b := scaledJetNormSq_add_le s1 s2 k hz
  have n3 := scaledJetNormSq_nonneg k (fun w => m3 w • L3 (g3 w)) z
  have p1 : 0 ≤ Cj * S * (Cw * m1 z ^ 2 * scaledJetNormSq k g1 z) := le_trans (scaledJetNormSq_nonneg _ _ _) e1
  have p2 : 0 ≤ Cj * S * (Cw * m2 z ^ 2 * scaledJetNormSq k g2 z) := le_trans (scaledJetNormSq_nonneg _ _ _) e2
  have p3 : 0 ≤ Cj * S * (Cw * m3 z ^ 2 * scaledJetNormSq k g3 z) := le_trans (scaledJetNormSq_nonneg _ _ _) e3
  change scaledJetNormSq k ((fun w => m1 w • L1 (g1 w)) + (fun w => m2 w • L2 (g2 w)) + (fun w => m3 w • L3 (g3 w))) z ≤ _
  calc _ ≤ 2 * (2 * scaledJetNormSq k (fun w => m1 w • L1 (g1 w)) z + 2 * scaledJetNormSq k (fun w => m2 w • L2 (g2 w)) z) +
        2 * scaledJetNormSq k (fun w => m3 w • L3 (g3 w)) z := by linarith
    _ ≤ 4 * (Cj * S * (Cw * m1 z ^ 2 * scaledJetNormSq k g1 z)) + 4 * (Cj * S * (Cw * m2 z ^ 2 * scaledJetNormSq k g2 z)) +
        4 * (Cj * S * (Cw * m3 z ^ 2 * scaledJetNormSq k g3 z)) := by linarith
    _ = _ := by ring

theorem scaledDerivBoundNearOrigin_of_pointwise (hG : ScaleFunctionsProperties) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {j : ℕ}
    {K c a : ℝ} {B : ℂ → ℝ} (hB : ∀ z ∈ originComplement, ‖z‖ ≤ 1 → 0 ≤ B z ∧ B z ≤ c * ‖z‖ ^ a ∧ scaledJetNormSq j f z ≤ K * B z ^ 2) :
    ScaledDerivBoundNearOrigin a j (√(max K 0) * c) f := by
  intro z hz0 hz1
  have hz : z ∈ originComplement := hz0
  obtain ⟨hr, -, -, hLr, -⟩ := scaleFunctions_bounds_near_origin hG hz hz1
  obtain ⟨hB0, hBc, hj⟩ := hB z hz hz1
  have hD := norm_nonneg (iteratedFDeriv ℝ j f z)
  have h1 : ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ lengthScale z ^ j * iteratedFDerivNorm j f z := by
    gcongr
  have h2 : lengthScale z ^ j * iteratedFDerivNorm j f z ≤ √(scaledJetNormSq j f z) := by
    apply Real.le_sqrt_of_sq_le; exact sq_scaled_iteratedFDerivNorm_le_scaledJetNormSq le_rfl f z
  have h3 : √(scaledJetNormSq j f z) ≤ √(max K 0) * B z := by
    rw [← Real.sqrt_sq hB0, ← Real.sqrt_mul (le_max_right _ _)]
    exact Real.sqrt_le_sqrt (le_trans hj (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ √(max K 0) * (c * ‖z‖ ^ a) := mul_le_mul_of_nonneg_left hBc (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem continuousOn_iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement)
    (j : ℕ) : ContinuousOn (iteratedFDerivNorm j f) originComplement := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) isOpen_puncturedPlane.uniqueDiffOn
  exact (h.congr fun z hz => (iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hz).symm).norm

theorem continuous_coshWeight : Continuous coshWeight := by
  unfold coshWeight; fun_prop

theorem measurableSet_half_le_norm : MeasurableSet {z : ℂ | 1 / 2 ≤ ‖z‖} :=
  (isClosed_le continuous_const continuous_norm).measurableSet

theorem half_le_norm_subset_puncturedPlane : {z : ℂ | 1 / 2 ≤ ‖z‖} ⊆ originComplement := fun z hz h => by
  rw [Set.mem_singleton_iff] at h; subst h; have : (1 / 2 : ℝ) ≤ ‖(0 : ℂ)‖ := hz
  rw [norm_zero] at this; norm_num at this

theorem weightedL2BoundAwayFromOrigin_of_le_integrable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {j : ℕ} {d K : ℝ}
    {h : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f originComplement) (hh : MeasureTheory.Integrable h)
    (hb : ∀ z, 1 / 2 ≤ ‖z‖ → coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 ≤ K * h z) :
    ∃ C, WeightedL2BoundAwayFromOrigin d j C f := by
  refine ⟨_, ?_, le_rfl⟩
  have hc : ContinuousOn (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) {z : ℂ | 1 / 2 ≤ ‖z‖} :=
    ((continuous_coshWeight.continuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).continuousOn).mul (((continuousOn_iteratedFDerivNorm hf j).mono half_le_norm_subset_puncturedPlane).pow 2))
  refine MeasureTheory.Integrable.mono' (hh.integrableOn.const_mul K) (hc.aestronglyMeasurable measurableSet_half_le_norm) ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_half_le_norm fun z hz => ?_
  have hW : 0 ≤ coshWeight z := by unfold coshWeight; nlinarith [Real.one_le_cosh z.re, Real.one_le_cosh z.im]
  rw [Real.norm_of_nonneg (by positivity)]
  exact hb z hz

theorem fieldNormalization_equivariant (fb : FieldComponentProperties) (hM : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    D.fieldNormalization s z ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L D.fieldNormalization s (-z) ∧ invWeightOperator D s z ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L invWeightOperator D s (-z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hev⟩ := hM.2.2.2.2.2.2 D hD
  obtain ⟨ea, eh, ef, -⟩ := hev s z
  have hdg := fun α β γ => (fb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 α β γ).1
  have hsc := fun a => (fb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a).1
  unfold CouplingPath.fieldNormalization invWeightOperator
  rw [ea, eh, ef]
  constructor
  · rw [ContinuousLinearMap.comp_assoc, hsc, ← ContinuousLinearMap.comp_assoc, hdg, ContinuousLinearMap.comp_assoc]
  · rw [ContinuousLinearMap.comp_assoc, hsc, ← ContinuousLinearMap.comp_assoc, hdg, ContinuousLinearMap.comp_assoc]
end WeightedFieldDecomposition
end MonopoleEquations
