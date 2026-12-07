import MonopoleEquations.WeightedAnalysis.RotationAverage
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleOperatorCoercivity
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integrable_norm_sq_div_norm_sq (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {h : ℂ → W} (hh : IsRapidlyDecaying h) (h0 : h 0 = 0)
    (hv : ∀ z, 1 / 2 < ‖z‖ → h z = 0) : Integrable fun z => ‖h z‖ ^ 2 / ‖z‖ ^ 2 :=
  integrable_div_norm_sq hT hG (isRapidlyDecaying_congr (fun z => real_inner_self_eq_norm_sq (h z)) (isRapidlyDecaying_inner hT hh hh))
    (by simp [h0]) (fun z hz => by simp [hv z hz])

theorem integrable_inner_div_norm_sq (hT : ScaledDerivBoundedCalculus) (hG : ScaleFunctionsProperties) {a b : ℂ → W} (ha : IsRapidlyDecaying a) (hb : IsRapidlyDecaying b)
    (h0 : a 0 = 0) (hv : ∀ z, 1 / 2 < ‖z‖ → a z = 0) :
    Integrable fun z => ⟪a z, b z⟫ / ‖z‖ ^ 2 :=
  integrable_div_norm_sq hT hG (isRapidlyDecaying_inner hT ha hb) (by simp [h0]) (fun z hz => by simp [hv z hz])

theorem weightedNormSq_zero_zero_eq_integral (hG : ScaleFunctionsProperties) {h : ℂ → W} (h0 : h 0 = 0) (hv : ∀ z, 1 / 2 < ‖z‖ → h z = 0) :
    weightedNormSq 0 0 h = ∫ z, ‖h z‖ ^ 2 / ‖z‖ ^ 2 := by
  unfold weightedNormSq
  congr 1; funext z
  rw [weightedNormIntegrand_zero_zero]
  exact div_lengthScale_sq_eq_div_norm_sq hG (q := fun z => ‖h z‖ ^ 2) (by simp [h0]) (fun z hz => by simp [hv z hz]) z
end CircleOperatorCoercivity

open CircleOperatorCoercivity WeightedPuncturedPlane

theorem cylinderModelCoercive [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] [Fact HalfCircleTwistedEstimate] : CylinderModelCoercive := by
  intro W _ _ _ σ J Λ hTD
  have hG : ScaleFunctionsProperties := Fact.out
  have hT : ScaledDerivBoundedCalculus := Fact.out
  have hDZ : IntegralDerivVanishes := Fact.out
  have hCG : HalfCircleTwistedEstimate := Fact.out
  have hS : ∀ v, σ (NormedSpace.exp (Real.pi • -(J ∘L Λ)) v) = v → v = 0 := by
    intro v; rw [smul_neg, ← neg_smul]; exact hTD.eq_zero_of_twisted_fixed v
  obtain ⟨C0, hC0⟩ := hCG W σ (-(J ∘L Λ)) hS
  set C := max C0 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (C * Real.pi), div_pos one_pos (mul_pos hCpos Real.pi_pos), fun e f hf hv => ?_⟩
  obtain ⟨hr, h0, hs⟩ := hf
  have hv' : ∀ z, 1 / 2 < ‖z‖ → f z = 0 := fun z hz => hv z hz.le
  have hXv : ∀ z, 1 / 2 < ‖z‖ → radialDeriv f z = 0 := fun z hz => by simp [radialDeriv, fderiv_eq_zero_of_half_lt_norm hv' hz]
  have hAv : ∀ z, 1 / 2 < ‖z‖ → circleOperator J Λ f z = 0 := fun z hz => by
    simp [circleOperator, angularDeriv, fderiv_eq_zero_of_half_lt_norm hv' hz, hv' z hz]
  have hX0 : radialDeriv f 0 = 0 := by simp [radialDeriv]
  have hA0 : circleOperator J Λ f 0 = 0 := by simp [circleOperator, angularDeriv, h0]
  have hXr := isRapidlyDecaying_radialDeriv hT hG hr hv'
  have hAr := isRapidlyDecaying_circleOperator hT hG hr hv' J Λ
  set F : ℂ → ℝ := fun z => ‖circleOperator J Λ f z‖ ^ 2 / ‖z‖ ^ 2 with hF
  have hFi : Integrable F := integrable_norm_sq_div_norm_sq hT hG hAr hA0 hAv
  have hlow : ∫ z, F z ≤ weightedNormSq 0 0 fun z =>
      e • fderiv ℝ f z z - J (fderiv ℝ f z (Complex.I * z)) + Λ (f z) := by
    have heq : (fun z => e • fderiv ℝ f z z - J (fderiv ℝ f z (Complex.I * z)) + Λ (f z)) =
        fun z => e • radialDeriv f z + circleOperator J Λ f z := by
      funext z; simp only [radialDeriv, circleOperator, angularDeriv]; abel
    rw [heq, weightedNormSq_zero_zero_eq_integral hG (by simp [hX0, hA0]) (fun z hz => by simp [hXv z hz, hAv z hz])]
    have hpt : ∀ z, ‖e • radialDeriv f z + circleOperator J Λ f z‖ ^ 2 / ‖z‖ ^ 2 =
        e ^ 2 * (‖radialDeriv f z‖ ^ 2 / ‖z‖ ^ 2) + F z + 2 * e * (⟪radialDeriv f z, circleOperator J Λ f z⟫ / ‖z‖ ^ 2) := by
      intro z
      rw [norm_add_sq_real, norm_smul, inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs, hF]
      simp only [conj_trivial]
      ring
    simp_rw [hpt]
    have i1 : Integrable fun z => e ^ 2 * (‖radialDeriv f z‖ ^ 2 / ‖z‖ ^ 2) :=
      (integrable_norm_sq_div_norm_sq hT hG hXr hX0 hXv).const_mul _
    have i12 : Integrable fun z => e ^ 2 * (‖radialDeriv f z‖ ^ 2 / ‖z‖ ^ 2) + F z := i1.add hFi
    have i3 : Integrable fun z => 2 * e * (⟪radialDeriv f z, circleOperator J Λ f z⟫ / ‖z‖ ^ 2) :=
      (integrable_inner_div_norm_sq hT hG hXr hAr hX0 hXv).const_mul _
    rw [integral_add i12 i3, integral_add i1 hFi, integral_const_mul,
      integral_const_mul, integral_inner_radialDeriv_circleOperator_eq_zero hT hG hDZ hr hv hTD.isAdjointPair_neg hTD.isAdjointPair_self]
    have : 0 ≤ ∫ z, ‖radialDeriv f z‖ ^ 2 / ‖z‖ ^ 2 := integral_nonneg fun z => by positivity
    nlinarith [sq_nonneg e]
  obtain ⟨hai, hav⟩ := integrable_and_integral_rotation_average hFi
  have hup : ∫ z, ‖f z‖ ^ 2 / ‖z‖ ^ 2 ≤ C * (Real.pi * ∫ z, F z) := by
    rw [← hav, ← integral_const_mul]
    refine integral_mono (integrable_norm_sq_div_norm_sq hT hG hr h0 hv') (hai.const_mul C) fun z => ?_
    have hI : 0 ≤ ∫ θ in Set.Ioc 0 Real.pi, F (rotationByAngle θ z) :=
      integral_nonneg fun θ => by simp only [hF]; positivity
    by_cases hz : z = 0
    · subst hz; simp only [h0, norm_zero]; simp; positivity
    have hzp : 0 < ‖z‖ ^ 2 := by positivity
    have := norm_sq_le_integral_circleOperator hTD.isAdjointPair_neg hTD.comp_self_eq_neg_one hC0 (hr 0).contDiffOn hs hz
    rw [div_le_iff₀ hzp]
    calc ‖f z‖ ^ 2 ≤ C0 * (‖z‖ ^ 2 * ∫ θ in Set.Ioc 0 Real.pi, F (rotationByAngle θ z)) := this
      _ ≤ C * (‖z‖ ^ 2 * ∫ θ in Set.Ioc 0 Real.pi, F (rotationByAngle θ z)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring
  rw [weightedNormSq_zero_zero_eq_integral hG h0 hv']
  calc 1 / (C * Real.pi) * ∫ z, ‖f z‖ ^ 2 / ‖z‖ ^ 2 ≤ 1 / (C * Real.pi) * (C * (Real.pi * ∫ z, F z)) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
    _ = ∫ z, F z := by field_simp
    _ ≤ _ := hlow

instance instFactCylinderCoercivity
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] [Fact HalfCircleTwistedEstimate] : Fact CylinderModelCoercive := ⟨cylinderModelCoercive⟩
end MonopoleEquations
