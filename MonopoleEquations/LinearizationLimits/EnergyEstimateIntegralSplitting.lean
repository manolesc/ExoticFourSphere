import MonopoleEquations.LinearizationLimits.EnergyEstimateIntegralProperties
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

theorem sq_min_one_mul_add_le_of_le_sqrt_mul_sqrt {m W D F G IF IG : ℝ} (hm : 0 < m) (hW : 0 ≤ W) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (h : m * W + D = IF + IG) (h1 : IF ≤ √F * √W) (h2 : IG ≤ √G * √D) :
    min m 1 ^ 2 * (W + D) ≤ F + G := by
  have hμ : 0 < min m 1 := lt_min hm one_pos
  have hμm : min m 1 ≤ m := min_le_left _ _
  have hμ1 : min m 1 ≤ 1 := min_le_right _ _
  set μ := min m 1
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ p ^ 2 = W := ⟨√W, Real.sqrt_nonneg _, Real.sq_sqrt hW⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 ≤ q ∧ q ^ 2 = D := ⟨√D, Real.sqrt_nonneg _, Real.sq_sqrt hD⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = F := ⟨√F, Real.sqrt_nonneg _, Real.sq_sqrt hF⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = G := ⟨√G, Real.sqrt_nonneg _, Real.sq_sqrt hG⟩
  rw [Real.sqrt_sq hp, Real.sqrt_sq hx] at h1
  rw [Real.sqrt_sq hq, Real.sqrt_sq hy] at h2
  have hA : μ * (p ^ 2 + q ^ 2) ≤ x * p + y * q := by
    nlinarith [mul_le_mul_of_nonneg_right hμm (sq_nonneg p), mul_le_mul_of_nonneg_right hμ1 (sq_nonneg q)]
  have hB : (x * p + y * q) ^ 2 ≤ (x ^ 2 + y ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (x * q - y * p)]
  rcases (add_nonneg (sq_nonneg p) (sq_nonneg q)).eq_or_lt with hS | hS
  · rw [← hS]; nlinarith [sq_nonneg x, sq_nonneg y]
  · have hC : (μ * (p ^ 2 + q ^ 2)) ^ 2 ≤ (x * p + y * q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    refine le_of_mul_le_mul_right ?_ hS
    nlinarith


section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜)
  {H h₁ h₂ h₃ h₄ h₅ h₆ : 𝒜.LocalFamily ℝ}
theorem integral_eq_const_mul_of_eqOn (c₁ : ℝ) (k₁ : 𝒜.IsContinuous h₁) (hH : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x = c₁ * h₁ a x) :
    G.integral H = c₁ * G.integral h₁ := by
  have := integral_eq_sum_mul_of_eqOn G ![c₁] ![h₁] (fun i => by fin_cases i <;> assumption) H
    (fun a x hx => by simpa [Fin.sum_univ_succ] using hH a x hx)
  simpa [Fin.sum_univ_succ] using this
theorem integral_eq_sum_two_of_eqOn (c₁ c₂ : ℝ) (k₁ : 𝒜.IsContinuous h₁) (k₂ : 𝒜.IsContinuous h₂)
    (hH : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x = c₁ * h₁ a x + c₂ * h₂ a x) :
    G.integral H = c₁ * G.integral h₁ + c₂ * G.integral h₂ := by
  have := integral_eq_sum_mul_of_eqOn G ![c₁, c₂] ![h₁, h₂] (fun i => by fin_cases i <;> assumption) H
    (fun a x hx => by simpa [Fin.sum_univ_succ] using hH a x hx)
  simpa [Fin.sum_univ_succ] using this
theorem integral_eq_sum_three_of_eqOn (c₁ c₂ c₃ : ℝ) (k₁ : 𝒜.IsContinuous h₁) (k₂ : 𝒜.IsContinuous h₂) (k₃ : 𝒜.IsContinuous h₃)
    (hH : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x = c₁ * h₁ a x + c₂ * h₂ a x + c₃ * h₃ a x) :
    G.integral H = c₁ * G.integral h₁ + c₂ * G.integral h₂ + c₃ * G.integral h₃ := by
  have := integral_eq_sum_mul_of_eqOn G ![c₁, c₂, c₃] ![h₁, h₂, h₃] (fun i => by fin_cases i <;> assumption) H
    (fun a x hx => by simpa [Fin.sum_univ_succ, add_assoc] using hH a x hx)
  simpa [Fin.sum_univ_succ, add_assoc] using this
theorem integral_eq_sum_four_of_eqOn (c₁ c₂ c₃ c₄ : ℝ) (k₁ : 𝒜.IsContinuous h₁) (k₂ : 𝒜.IsContinuous h₂) (k₃ : 𝒜.IsContinuous h₃)
    (k₄ : 𝒜.IsContinuous h₄) (hH : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x = c₁ * h₁ a x + c₂ * h₂ a x + c₃ * h₃ a x + c₄ * h₄ a x) :
    G.integral H = c₁ * G.integral h₁ + c₂ * G.integral h₂ + c₃ * G.integral h₃ + c₄ * G.integral h₄ := by
  have := integral_eq_sum_mul_of_eqOn G ![c₁, c₂, c₃, c₄] ![h₁, h₂, h₃, h₄] (fun i => by fin_cases i <;> assumption) H
    (fun a x hx => by simpa [Fin.sum_univ_succ, add_assoc] using hH a x hx)
  simpa [Fin.sum_univ_succ, add_assoc] using this
theorem integral_eq_sum_six_of_eqOn (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (k₁ : 𝒜.IsContinuous h₁) (k₂ : 𝒜.IsContinuous h₂) (k₃ : 𝒜.IsContinuous h₃)
    (k₄ : 𝒜.IsContinuous h₄) (k₅ : 𝒜.IsContinuous h₅) (k₆ : 𝒜.IsContinuous h₆) (hH : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      H a x = c₁ * h₁ a x + c₂ * h₂ a x + c₃ * h₃ a x + c₄ * h₄ a x + c₅ * h₅ a x + c₆ * h₆ a x) :
    G.integral H = c₁ * G.integral h₁ + c₂ * G.integral h₂ + c₃ * G.integral h₃ + c₄ * G.integral h₄ + c₅ * G.integral h₅ +
      c₆ * G.integral h₆ := by
  have := integral_eq_sum_mul_of_eqOn G ![c₁, c₂, c₃, c₄, c₅, c₆] ![h₁, h₂, h₃, h₄, h₅, h₆]
    (fun i => by fin_cases i <;> assumption) H
    (fun a x hx => by simpa [Fin.sum_univ_succ, add_assoc] using hH a x hx)
  simpa [Fin.sum_univ_succ, add_assoc] using this
end

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem sq_min_one_mul_l2NormSq_sub_le [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B0 : LiftedPrincipalBundle P 𝒜} (M0 : CompatibleMetric B0)
    {m : ℝ} (hm : 0 < m) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M0.IsConnection A)
    {f u a : 𝒜.LocalFamily (DeformationDomainFiber r s V)} {b : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hf : B0.positiveFieldCocycle.IsSmoothSection f) (hu : B0.positiveFieldCocycle.IsSmoothSection u)
    (ha : B0.positiveFieldCocycle.IsSmoothSection a) (hb : B0.negativeFieldCocycle.IsSmoothSection b)
    (heq : ∀ c, ∀ x ∈ 𝒜.chartTarget c, m • u c x + P.adjointChiralCodiffOperator (M0.frame c) (A c) (P.unperturbedDeformationOperator (M0.frame c) (A c) (u c)) x = f c x) :
    min m 1 ^ 2 * (M0.l2NormSq (u - a) + M0.l2NormSq (M0.localDeformationOperator A u - M0.localDeformationOperator A a)) ≤
      M0.l2NormSq (f - (m • a + M0.localDeformationAdjoint A b)) + M0.l2NormSq (b - M0.localDeformationOperator A a) := by
  obtain ⟨hWp, hWneg, -, -, -, -, -, -, hA'⟩ := (‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 B0 M0 hP
  obtain ⟨-, -, hdp, hdm, hadj⟩ := hA' A hA
  have hCp := (‹Fact HasSmoothSectionCalculus›).out M0.frameGeometry B0.positiveFieldCocycle B0.positiveFieldCocycle
  have hCm := (‹Fact HasSmoothSectionCalculus›).out M0.frameGeometry B0.negativeFieldCocycle B0.negativeFieldCocycle
  have hdpu := hdp u hu
  have hdpa := hdp a ha
  have hdmb := hdm b hb
  set G := M0.frameGeometry
  have c1 := isContinuous_inner_of_isSmoothSection G hWp hu hu
  have c2 := isContinuous_inner_of_isSmoothSection G hWp hu ha
  have c3 := isContinuous_inner_of_isSmoothSection G hWp ha ha
  have c4 := isContinuous_inner_of_isSmoothSection G hWneg hdpu hdpu
  have c5 := isContinuous_inner_of_isSmoothSection G hWneg hdpu hdpa
  have c6 := isContinuous_inner_of_isSmoothSection G hWneg hdpa hdpa
  have c7 := isContinuous_inner_of_isSmoothSection G hWp hf hu
  have c8 := isContinuous_inner_of_isSmoothSection G hWp hf ha
  have c9 := isContinuous_inner_of_isSmoothSection G hWp hdmb hu
  have c10 := isContinuous_inner_of_isSmoothSection G hWp hdmb ha
  have c11 := isContinuous_inner_of_isSmoothSection G hWneg hb hdpu
  have c12 := isContinuous_inner_of_isSmoothSection G hWneg hb hdpa
  have hDD : ∀ c, ∀ x ∈ 𝒜.chartTarget c, M0.localDeformationAdjoint A (M0.localDeformationOperator A u) c x = f c x - m • u c x := fun c x hx => by
    rw [← heq c x hx]; simp only [CompatibleMetric.localDeformationAdjoint, CompatibleMetric.localDeformationOperator]; abel
  have hF' : B0.positiveFieldCocycle.IsSmoothSection (f - (m • a + M0.localDeformationAdjoint A b)) :=
    hCp.isSmoothSection_sub hf (hCp.isSmoothSection_add (hCp.isSmoothSection_smul (f := fun _ _ => m) (fun _ _ _ _ => rfl) (fun _ => contDiffOn_const) ha) hdmb)
  have hW' : B0.positiveFieldCocycle.IsSmoothSection (u - a) := hCp.isSmoothSection_sub hu ha
  have hG' : B0.negativeFieldCocycle.IsSmoothSection (b - M0.localDeformationOperator A a) := hCm.isSmoothSection_sub hb hdpa
  have hD' : B0.negativeFieldCocycle.IsSmoothSection (M0.localDeformationOperator A u - M0.localDeformationOperator A a) := hCm.isSmoothSection_sub hdpu hdpa
  have e1 : M0.l2NormSq (u - a) = 1 * M0.l2Inner u u + (-2) * M0.l2Inner u a + 1 * M0.l2Inner a a :=
    integral_eq_sum_three_of_eqOn G _ _ _ c1 c2 c3 fun c x _ => by
      simp only [Pi.sub_apply]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (a c x) (u c x)]
      ring
  have e2 : M0.l2NormSq (M0.localDeformationOperator A u - M0.localDeformationOperator A a) = 1 * M0.l2Inner (M0.localDeformationOperator A u) (M0.localDeformationOperator A u) +
      (-2) * M0.l2Inner (M0.localDeformationOperator A u) (M0.localDeformationOperator A a) + 1 * M0.l2Inner (M0.localDeformationOperator A a) (M0.localDeformationOperator A a) :=
    integral_eq_sum_three_of_eqOn G _ _ _ c4 c5 c6 fun c x _ => by
      simp only [Pi.sub_apply]
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (M0.localDeformationOperator A a c x) (M0.localDeformationOperator A u c x)]
      ring
  have e3 : M0.l2Inner (f - (m • a + M0.localDeformationAdjoint A b)) (u - a) = 1 * M0.l2Inner f u + (-1) * M0.l2Inner f a +
      (-m) * M0.l2Inner u a + m * M0.l2Inner a a + (-1) * M0.l2Inner (M0.localDeformationAdjoint A b) u + 1 * M0.l2Inner (M0.localDeformationAdjoint A b) a :=
    integral_eq_sum_six_of_eqOn G _ _ _ _ _ _ c7 c8 c2 c3 c9 c10 fun c x _ => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, inner_sub_left, inner_sub_right,
        inner_add_left, real_inner_smul_left, real_inner_comm (a c x) (u c x)]
      ring
  have e4 : M0.l2Inner (b - M0.localDeformationOperator A a) (M0.localDeformationOperator A u - M0.localDeformationOperator A a) = 1 * M0.l2Inner b (M0.localDeformationOperator A u) +
      (-1) * M0.l2Inner b (M0.localDeformationOperator A a) + (-1) * M0.l2Inner (M0.localDeformationOperator A u) (M0.localDeformationOperator A a) +
      1 * M0.l2Inner (M0.localDeformationOperator A a) (M0.localDeformationOperator A a) :=
    integral_eq_sum_four_of_eqOn G _ _ _ _ c11 c12 c5 c6 fun c x _ => by
      simp only [Pi.sub_apply, inner_sub_left, inner_sub_right,
        real_inner_comm (M0.localDeformationOperator A a c x) (M0.localDeformationOperator A u c x)]
      ring
  have a1 : M0.l2Inner (M0.localDeformationOperator A u) (M0.localDeformationOperator A u) = 1 * M0.l2Inner f u + (-m) * M0.l2Inner u u :=
    (hadj u _ hu hdpu).trans (integral_eq_sum_two_of_eqOn G _ _ c7 c1 fun c x hx => by
      simp only [hDD c x hx, inner_sub_right, real_inner_smul_right, real_inner_comm (f c x) (u c x)]
      ring)
  have a2 : M0.l2Inner (M0.localDeformationOperator A a) (M0.localDeformationOperator A u) = 1 * M0.l2Inner f a + (-m) * M0.l2Inner u a :=
    (hadj a _ ha hdpu).trans (integral_eq_sum_two_of_eqOn G _ _ c8 c2 fun c x hx => by
      simp only [hDD c x hx, inner_sub_right, real_inner_smul_right, real_inner_comm (f c x) (a c x),
        real_inner_comm (u c x) (a c x)]
      ring)
  have s5 : M0.l2Inner (M0.localDeformationOperator A u) (M0.localDeformationOperator A a) = 1 * M0.l2Inner (M0.localDeformationOperator A a) (M0.localDeformationOperator A u) :=
    integral_eq_const_mul_of_eqOn G _ (isContinuous_inner_of_isSmoothSection G hWneg hdpa hdpu) fun c x _ => by rw [real_inner_comm]; ring
  have h3 := hadj u b hu hb
  have s11 : M0.l2Inner b (M0.localDeformationOperator A u) = 1 * M0.l2Inner (M0.localDeformationOperator A u) b :=
    integral_eq_const_mul_of_eqOn G _ (isContinuous_inner_of_isSmoothSection G hWneg hdpu hb) fun c x _ => by rw [real_inner_comm]; ring
  have s9 : M0.l2Inner u (M0.localDeformationAdjoint A b) = 1 * M0.l2Inner (M0.localDeformationAdjoint A b) u :=
    integral_eq_const_mul_of_eqOn G _ c9 fun c x _ => by rw [real_inner_comm]; ring
  have h4 := hadj a b ha hb
  have s12 : M0.l2Inner b (M0.localDeformationOperator A a) = 1 * M0.l2Inner (M0.localDeformationOperator A a) b :=
    integral_eq_const_mul_of_eqOn G _ (isContinuous_inner_of_isSmoothSection G hWneg hdpa hb) fun c x _ => by rw [real_inner_comm]; ring
  have s10 : M0.l2Inner a (M0.localDeformationAdjoint A b) = 1 * M0.l2Inner (M0.localDeformationAdjoint A b) a :=
    integral_eq_const_mul_of_eqOn G _ c10 fun c x _ => by rw [real_inner_comm]; ring
  have hE : m * M0.l2NormSq (u - a) + M0.l2NormSq (M0.localDeformationOperator A u - M0.localDeformationOperator A a) =
      M0.l2Inner (f - (m • a + M0.localDeformationAdjoint A b)) (u - a) + M0.l2Inner (b - M0.localDeformationOperator A a) (M0.localDeformationOperator A u - M0.localDeformationOperator A a) := by
    linear_combination m * e1 + e2 - e3 - e4 + a1 - s5 - a2 - s11 - h3 - s9 + s12 + h4 + s10
  exact sq_min_one_mul_add_le_of_le_sqrt_mul_sqrt hm (l2NormSq_nonneg _ _) (l2NormSq_nonneg _ _) (l2NormSq_nonneg _ _) (l2NormSq_nonneg _ _) hE
    (l2Inner_le_sqrt_mul_sqrt M0 hWp hF' hW') (l2Inner_le_sqrt_mul_sqrt M0 hWneg hG' hD')

end ShiftedInverseEnergyEstimate
end MonopoleEquations
