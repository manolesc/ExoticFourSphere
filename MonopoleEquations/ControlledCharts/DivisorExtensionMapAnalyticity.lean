import MonopoleEquations.ControlledCharts.DivisorExtensionMap
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivisorExtensionMap
open MonopoleEquations MonopoleEquations.BubbleGluing

attribute [local fun_prop] analyticAt_fst analyticAt_snd

section
variable [Fact OrthogonalComplexStructureFacts]

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.symm_apply_apply z
  rw [h1, h2] at this
  exact this

lemma complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.apply_symm_apply x
  rw [h1, h2] at this
  exact this

lemma continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact L.symm.continuous

lemma isSmoothNear_realFourSpaceToComplexPair (y : RealFourSpace) : IsSmoothNear realFourSpaceToComplexPair y := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact Eventually.of_forall fun _ => L.symm.contDiff.contDiffAt

lemma isSmoothNear_complexPairToRealFourSpace (z : ComplexTwoSpace) : IsSmoothNear complexPairToRealFourSpace z := by
  obtain ⟨L, h1, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h1]; exact Eventually.of_forall fun _ => L.contDiff.contDiffAt

end

lemma isSmoothNear_comp {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {h : E → A} {x : E} (hF : IsSmoothNear F (h x)) (hh : IsSmoothNear h x) : IsSmoothNear (F ∘ h) x := by
  have hc : ContinuousAt h x := hh.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hF, hh] with y h1 h2
  exact h1.comp y h2

lemma analyticAt_extensionNumerator (D : TubeFace) (i : Fin 5) (q : ComplexTwoSpace) : AnalyticAt ℂ (fun q => extensionNumerator D q i) q := by
  unfold extensionNumerator
  rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp only [hD, if_true, Bool.false_eq_true, if_false] <;>
    fin_cases i <;> simp only [verticalNumerator, horizontalNumerator, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] <;> fun_prop

lemma analyticAt_extensionDenominator (D : TubeFace) (q : ComplexTwoSpace) : AnalyticAt ℂ (extensionDenominator D) q := by
  unfold extensionDenominator
  rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp only [hD, if_true, Bool.false_eq_true, if_false]
  · unfold verticalDenominator; fun_prop
  · unfold horizontalDenominator; fun_prop

lemma analyticAt_extensionMap (D : TubeFace) (i : Fin 5) {q : ComplexTwoSpace} (hd : extensionDenominator D q ≠ 0) : AnalyticAt ℂ (fun q => extensionMap D q i) q := by
  unfold extensionMap
  exact (analyticAt_extensionNumerator D i q).mul ((analyticAt_extensionDenominator D q).inv hd)

lemma analyticAt_extensionScalar (D : TubeFace) {q : ComplexTwoSpace} (hg : IsOffDivisor D q) : AnalyticAt ℂ (extensionScalar D) q := by
  obtain ⟨h0, -, hd, -⟩ := hg
  have hd' := analyticAt_extensionDenominator D q
  unfold extensionScalar extensionDenominator at *
  rcases isVertical_eq_true_or_eq_false D with hD | hD <;> simp only [hD, if_true, Bool.false_eq_true, if_false] at hd hd' ⊢
  · unfold verticalScalar; exact (by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => -(q.1 * q.2 ^ 2 * (q.2 - 1))) q).mul (hd'.inv hd)
  · unfold horizontalScalar
    exact (by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => (q.2 - 1) * (q.1 * q.2 - 1) ^ 2) q).mul
      (((by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => q.2) q).mul hd').inv (mul_ne_zero h0 hd))

lemma analyticAt_rawFaceChart (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) : AnalyticAt ℂ (rawFaceChart D) q := by
  obtain ⟨h0, -, -, hH⟩ := hg
  rcases isVertical_eq_true_or_eq_false D with hD | hD
  · have e : rawFaceChart D = fun q : ComplexTwoSpace => (q.1, (q.2 - 1) / (q.1 * q.2)) := funext (rawFaceChart_of_isVertical D hD)
    rw [e]
    exact (by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => q.1) q).prod
      ((by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => q.2 - 1) q).div (by fun_prop) (mul_ne_zero ha h0))
  · have e : rawFaceChart D = fun q : ComplexTwoSpace => (q.2, (1 - q.1 * q.2)⁻¹) := funext (rawFaceChart_of_not_isVertical D hD)
    rw [e]
    exact (by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => q.2) q).prod
      ((by fun_prop : AnalyticAt ℂ (fun q : ComplexTwoSpace => 1 - q.1 * q.2) q).inv (hH hD))

lemma rawFaceChart_mem_genericLocus (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) : rawFaceChart D q ∈ genericLocus := by
  have hd := (extensionScalar_eq_and_potentialDenominator_ne_zero D q ha hg).2
  set u := rawFaceChart D q
  unfold potentialDenominator at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply hd; rw [h]; ring
  · intro h; apply hd; rw [h]; ring
  · intro h; apply hd; rw [h]; ring
  · intro h; apply hd; rw [h]; ring

lemma logSumSqExtension_eq_rawFaceChart_add_log_norm (D : TubeFace) {q : ComplexTwoSpace} (ha : q.1 ≠ 0) (hg : IsOffDivisor D q) (h3 : extensionMap D q 3 ≠ 0) :
    extensionScalar D q ≠ 0 ∧ 0 < ∑ i, ‖logTwoFormCoefficients (rawFaceChart D q) i‖ ^ 2 ∧
    logSumSqExtension D q = logSumSqTwoForms (rawFaceChart D q) + 2 * Real.log ‖extensionScalar D q‖ := by
  have hF := extensionMap_eq_logTwoFormCoefficients_mul D q ha hg
  have hg0 : extensionScalar D q ≠ 0 := by intro h; apply h3; rw [hF, h, mul_zero]
  have hh3 : logTwoFormCoefficients (rawFaceChart D q) 3 ≠ 0 := by intro h; apply h3; rw [hF, h, zero_mul]
  have hpos : 0 < ∑ i, ‖logTwoFormCoefficients (rawFaceChart D q) i‖ ^ 2 :=
    Finset.sum_pos' (fun i _ => by positivity) ⟨3, Finset.mem_univ _, by positivity⟩
  refine ⟨hg0, hpos, ?_⟩
  unfold logSumSqExtension logSumSqTwoForms
  simp_rw [hF, norm_mul, mul_pow]
  rw [← Finset.sum_mul, Real.log_mul hpos.ne' (by positivity), Real.log_pow]
  push_cast; ring

end MonopoleEquations.DivisorExtensionMap
