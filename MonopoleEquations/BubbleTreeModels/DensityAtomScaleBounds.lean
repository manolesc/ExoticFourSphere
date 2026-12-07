import MonopoleEquations.BubbleTreeModels.EnergySpreadScaleBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DensityAtomFamilyConvergence
open BubbleTreeContinuity
variable {r s k : ℕ} {V : Type}

theorem mul_sixteen_mul_div_lt_half {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) : M * (16 * (δ / (2 * (16 * M + 1)))) < δ / 2 := by
  have hpos : 0 < 2 * (16 * M + 1) := by positivity
  have : M * (16 * (δ / (2 * (16 * M + 1)))) = (16 * M * δ) / (2 * (16 * M + 1)) := by ring
  rw [this, div_lt_iff₀ hpos]; nlinarith

theorem exists_scale_lower_bound_of_energySpread_ge (δ Mt D : ℝ) (hδ : 0 < δ) (hD : 0 ≤ D) : ∃ η > 0, ∀ Cd sp : ℝ, 0 < sp → ∃ l0 > 0,
    ∀ (Λ : ChartPotentialData r s V k) (μ : Measure RealFourSpace) [IsFiniteMeasure μ] (F : Set RealFourSpace),
    (∀ φ, IsBoundedContinuous φ → Λ.energyFunctional φ = ∫ u, φ u ∂μ) → μ.real univ ≤ Mt → MeasurableSet F →
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → sp ≤ dist p q) →
    (∀ y ρ, 0 ≤ ρ → μ.real (closedBall y ρ \ F) ≤ Cd * ρ ^ 4 + η) →
    ∀ y l, 0 < l → (Λ.frame y).IsInvertible → ‖Λ.frame y‖ ≤ D → δ ≤ Λ.energySpread y l → l0 ≤ l := by
  set M := max Mt 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨δ / (2 * (16 * M + 1)), by positivity, fun Cd sp hsp => ?_⟩
  have e1 : ∀ᶠ l in 𝓝 (0 : ℝ), 4 * D * l < sp :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hsp)
  have e2 : ∀ᶠ l in 𝓝 (0 : ℝ), M * (16 * (max Cd 0 * (2 * D * l) ^ 4)) < δ / 2 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using half_pos hδ)
  obtain ⟨l0, h0, hl0⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨l0, h0, fun Λ μ _ F hν hM hF hsep hC y l hl hi hy hs => ?_⟩
  by_contra hlt
  obtain ⟨h1, h2⟩ := hl0 (y := l) (by rw [Real.dist_eq, sub_zero, abs_of_pos hl]; linarith)
  have hb : ∀ u, ‖Λ.rescaledCoord y l u‖ < 2 → dist u y ≤ 2 * D * l := fun u hu => by
    have : u - y = l • Λ.frame y (Λ.rescaledCoord y l u) := by
      rw [ChartPotentialData.rescaledCoord, map_smul, hi.self_apply_inverse, smul_inv_smul₀ hl.ne']
    rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg hl.le]
    have := (Λ.frame y).le_of_opNorm_le hy (Λ.rescaledCoord y l u)
    have h3 : D * ‖Λ.rescaledCoord y l u‖ ≤ D * 2 := mul_le_mul_of_nonneg_left hu.le hD
    nlinarith
  have hE : MeasurableSet (closedBall y (2 * D * l) \ F) := measurableSet_closedBall.diff hF
  have := weightedVariance_le_of_diam_le μ (continuous_rescaledCoord Λ y l) (S := F) hE le_rfl (fun u hu u' hu' a b => by
    by_cases huu : u = u'
    · simp [huu]
    · have := hsep u hu u' hu' huu
      have := dist_triangle_right u u' y
      linarith [hb u a, hb u' b]) (fun u hu => by
    by_cases hf : u ∈ F
    · exact .inl hf
    · exact .inr ⟨hb u hu, hf⟩)
  rw [← energySpread_eq_weightedVariance Λ hν] at this
  have hEle := hC y (2 * D * l) (by positivity)
  have hE0 : 0 ≤ μ.real (closedBall y (2 * D * l) \ F) := measureReal_nonneg
  have hUM : μ.real univ ≤ M := hM.trans (le_max_left _ _)
  have hE' : μ.real (closedBall y (2 * D * l) \ F) ≤
      max Cd 0 * (2 * D * l) ^ 4 + δ / (2 * (16 * M + 1)) :=
    hEle.trans (by gcongr; exact le_max_left _ _)
  have key : μ.real univ * (μ.real univ * 0 ^ 2 + 16 * μ.real (closedBall y (2 * D * l) \ F)) ≤
      M * (16 * (max Cd 0 * (2 * D * l) ^ 4 + δ / (2 * (16 * M + 1)))) := by
    have : μ.real univ * (μ.real univ * 0 ^ 2 + 16 * μ.real (closedBall y (2 * D * l) \ F)) =
        μ.real univ * (16 * μ.real (closedBall y (2 * D * l) \ F)) := by ring
    rw [this]
    exact mul_le_mul hUM (by linarith) (by positivity) hM0
  have := mul_sixteen_mul_div_lt_half hM0 hδ
  nlinarith

theorem exists_norm_and_scale_le_of_energySpread_ge (δ Mt : ℝ) (hδ : 0 < δ) : ∃ η > 0, ∀ ρ : ℝ, 0 ≤ ρ → ∃ R : ℝ,
    ∀ (Λ : ChartPotentialData r s V k) (μ : Measure RealFourSpace) [IsFiniteMeasure μ],
    (∀ φ, IsBoundedContinuous φ → Λ.energyFunctional φ = ∫ u, φ u ∂μ) → μ.real univ ≤ Mt → (∀ y v, ‖(Λ.frame y).inverse v‖ = ‖v‖) →
    μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ ≤ η →
    ∀ y l, 0 < l → δ ≤ Λ.energySpread y l → ‖y‖ ≤ R ∧ l ≤ R := by
  set M := max Mt 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨δ / (2 * (16 * M + 1)), by positivity, fun ρ hρ => ?_⟩
  have e2 : ∀ᶠ d in 𝓝 (0 : ℝ), M * (M * (2 * ρ * d) ^ 2) < δ / 2 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using half_pos hδ)
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually e2)
  set L' := max L 1 with hL'
  refine ⟨max L' (ρ + 2 * L'), fun Λ μ _ hν hM hi hη y l h0 hs => ?_⟩
  have hE : MeasurableSet (closedBall (0 : RealFourSpace) ρ)ᶜ := measurableSet_closedBall.compl
  have hUM : μ.real univ ≤ M := hM.trans (le_max_left _ _)
  have hU0 : 0 ≤ μ.real univ := measureReal_nonneg
  have hE0 : 0 ≤ μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ := measureReal_nonneg
  have hb := mul_sixteen_mul_div_lt_half hM0 hδ
  have bd : ∀ d : ℝ, μ.real univ * (μ.real univ * d ^ 2 + 16 * μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ) ≤
      M * (M * d ^ 2) + M * (16 * (δ / (2 * (16 * M + 1)))) := fun d => by
    have h1 : μ.real univ * (μ.real univ * d ^ 2) ≤ M * (M * d ^ 2) :=
      mul_le_mul hUM (mul_le_mul_of_nonneg_right hUM (sq_nonneg _)) (by positivity) hM0
    have h2 : μ.real univ * (16 * μ.real (closedBall (0 : RealFourSpace) ρ)ᶜ) ≤
        M * (16 * (δ / (2 * (16 * M + 1)))) :=
      mul_le_mul hUM (by linarith) (by positivity) hM0
    nlinarith
  have hl : l ≤ L' := by
    by_contra hlt
    have hlL : L ≤ l := (le_max_left _ _).trans (not_le.1 hlt).le
    have := weightedVariance_le_of_diam_le μ (continuous_rescaledCoord Λ y l) (S := closedBall 0 ρ) hE (d := 2 * ρ * l⁻¹) (by positivity)
      (fun u hu u' hu' _ _ => by
        rw [ChartPotentialData.rescaledCoord, ChartPotentialData.rescaledCoord, ← smul_sub, ← map_sub, norm_smul, hi, sub_sub_sub_cancel_right,
          Real.norm_of_nonneg (by positivity), mul_comm]
        have := norm_sub_le u u'
        rw [mem_closedBall_zero_iff] at hu hu'
        gcongr; linarith) (fun u _ => em _)
    rw [← energySpread_eq_weightedVariance Λ hν] at this
    linarith [hL l hlL, bd (2 * ρ * l⁻¹)]
  refine ⟨le_max_of_le_right ?_, le_max_of_le_left hl⟩
  by_contra hlt
  have := weightedVariance_le_of_diam_le μ (continuous_rescaledCoord Λ y l) (S := ∅) hE le_rfl (fun _ h => h.elim) (fun u hu => .inr fun hu' => by
    rw [ChartPotentialData.rescaledCoord, norm_smul, hi, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ h0] at hu
    rw [mem_closedBall_zero_iff] at hu'
    have := norm_sub_norm_le y u
    rw [norm_sub_rev] at this
    linarith)
  rw [← energySpread_eq_weightedVariance Λ hν] at this
  linarith [bd 0]

theorem isBoundedContinuous_one : IsBoundedContinuous fun _ : RealFourSpace => (1 : ℝ) := ⟨continuous_const, 1, fun _ => by simp⟩

theorem exists_finiteMeasure_density_add_atoms {n : ℕ} (f : RealFourSpace → ℝ) (hc : Continuous f) (hi : Integrable f) (h0 : ∀ u, 0 ≤ f u)
    (m : Fin n → ℝ) (hm : ∀ c, 0 ≤ m c) (a : Fin n → RealFourSpace) :
    ∃ μ : Measure RealFourSpace, IsFiniteMeasure μ ∧
      (∀ φ, IsBoundedContinuous φ → ∫ u, φ u ∂μ = (∫ u, φ u * f u) + ∑ c, m c * φ (a c)) ∧
      μ.real univ = (∫ u, f u) + ∑ c, m c ∧
      ∀ E, MeasurableSet E → (∀ c, m c ≠ 0 → a c ∉ E) → μ.real E = ∫ u in E, f u := by
  have : IsFiniteMeasure (volume.withDensity fun u => ENNReal.ofReal (f u)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  have : ∀ c, IsFiniteMeasure (ENNReal.ofReal (m c) • Measure.dirac (a c)) := fun c => ⟨by simp⟩
  set μ := (volume.withDensity fun u => ENNReal.ofReal (f u)) +
    ∑ c, ENNReal.ofReal (m c) • Measure.dirac (a c) with hμ
  have hint : ∀ φ, IsBoundedContinuous φ → ∫ u, φ u ∂μ = (∫ u, φ u * f u) + ∑ c, m c * φ (a c) := fun φ hφ => by
    rw [hμ, integral_add_measure (hφ.integrable _) (hφ.integrable _), integral_finsetSum_measure fun c _ => hφ.integrable _,
      integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp [ENNReal.toReal_ofReal (h0 u), mul_comm]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [integral_smul_measure, ENNReal.toReal_ofReal (hm c)]
  refine ⟨μ, inferInstance, hint, ?_, fun E hE hd => ?_⟩
  · have := hint _ isBoundedContinuous_one
    simpa using this
  · have h2 : (∑ c, ENNReal.ofReal (m c) • Measure.dirac (a c)) E = 0 := by
      rw [Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc0 : m c = 0
      · simp [hc0]
      · simp [Measure.dirac_apply' _ hE, hd c hc0]
    rw [measureReal_def, hμ, Measure.add_apply, h2, add_zero, withDensity_apply _ hE,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall h0),
      ENNReal.toReal_ofReal (setIntegral_nonneg hE fun u _ => h0 u)]

end DensityAtomFamilyConvergence
end MonopoleEquations
