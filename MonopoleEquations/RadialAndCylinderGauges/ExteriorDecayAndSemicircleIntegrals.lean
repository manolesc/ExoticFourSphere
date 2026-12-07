import MonopoleEquations.RadialAndCylinderGauges.ExteriorWeightedTailSums
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma le_one_add_of_sq_le {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (h : x ^ 2 ≤ X) : x ≤ 1 + X := by nlinarith

lemma allDerivsBoundedAwayFromOrigin_of_weightedL2 [Fact DiscSupInterpolationBounds] [FiniteDimensional ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hF : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsBoundedAwayFromOrigin f := by
  obtain ⟨K, hK0, hK⟩ := exists_sq_norm_mul_iteratedFDerivNorm_sq_le_tailSum hf hF
  intro j
  obtain ⟨C1, hC1⟩ := exists_bound_annulus_of_continuousOn (continuousOn_iteratedFDerivNorm isOpen_puncturedPlane hf j) (1 / 2) (3 / 4) (by norm_num)
  set M := ∑ i ∈ Finset.range 3, ∫ z, weightedDerivSqExterior f (j + i) z with hMdef
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => integral_nonneg fun z => weightedDerivSqExterior_nonneg f _ z
  refine ⟨max C1 (1 + 2 * K * M), fun z hz => ?_⟩
  by_cases h : ‖z‖ ≤ 3 / 4
  · exact (hC1 z hz h).trans (le_max_left _ _)
  · replace h := lt_of_not_ge h
    have e := hK j z h.le
    have t := mul_le_mul_of_nonneg_left (exteriorTailSum_le_sum_integral hF j (‖z‖ - 1 / 4)) hK0
    have hz2 : (1 / 2 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
    have d := sq_nonneg (iteratedFDerivNorm j f z)
    have : iteratedFDerivNorm j f z ^ 2 ≤ 2 * K * M := by nlinarith
    exact (le_one_add_of_sq_le (iteratedFDerivNorm_nonneg _ _ _) (by positivity) this).trans (le_max_right _ _)

lemma tendsto_cocompact_zero_of_allDerivsWeightedL2 [Fact DiscSupInterpolationBounds] [FiniteDimensional ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hF : AllDerivsWeightedL2AwayFromOrigin f) : Tendsto f (cocompact ℂ) (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_sq_norm_mul_iteratedFDerivNorm_sq_le_tailSum hf hF
  have hn : Tendsto (fun z : ℂ => ‖z‖ - 1 / 4) (cocompact ℂ) atTop :=
    (tendsto_atTop_add_const_right _ (-(1 / 4)) tendsto_norm_cocompact_atTop).congr fun z => by ring
  have hT : Tendsto (fun z : ℂ => K * exteriorTailSum f 0 (‖z‖ - 1 / 4)) (cocompact ℂ) (𝓝 0) := by
    have := ((tendsto_exteriorTailSum_atTop_zero hF 0).comp hn).const_mul K
    simpa only [mul_zero, Function.comp_apply] using this
  have h2 : Tendsto (fun z => ‖f z‖ ^ 2) (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun z => sq_nonneg _) ?_ hT
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)] with z hz
    have e := hK 0 z (by linarith)
    rw [iteratedFDerivNorm_zero] at e
    have : 1 ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖f z‖]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := h2.sqrt
  simpa [Real.sqrt_sq_eq_abs] using this

lemma norm_radius_mul_integral_semicircle_le {f : ℂ → A} {K : ℝ} (hK : ∀ (j : ℕ) (z₀ : ℂ), 3 / 4 ≤ ‖z₀‖ →
      ‖z₀‖ ^ 2 * iteratedFDerivNorm j f z₀ ^ 2 ≤ K * exteriorTailSum f j (‖z₀‖ - 1 / 4)) (r : ℝ) (hr : 1 ≤ r) :
    ‖r * ∫ θ in (0 : ℝ)..Real.pi, ‖f (r * Complex.exp (θ * Complex.I))‖‖ ≤
      Real.pi * Real.sqrt (K * exteriorTailSum f 0 (r - 1 / 4)) := by
  have pt : ∀ θ : ℝ, ‖f (r * Complex.exp (θ * Complex.I))‖ ≤ Real.sqrt (K * exteriorTailSum f 0 (r - 1 / 4)) / r := by
    intro θ
    have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have e := hK 0 _ (by rw [hn]; linarith)
    rw [hn, iteratedFDerivNorm_zero] at e
    rw [le_div_iff₀ (by linarith)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
    (f := fun θ : ℝ => ‖f (r * Complex.exp (θ * Complex.I))‖)
    (C := Real.sqrt (K * exteriorTailSum f 0 (r - 1 / 4)) / r) (fun θ _ => by rw [norm_norm]; exact pt θ)
  rw [norm_mul, Real.norm_eq_abs r, abs_of_pos (by linarith)]
  calc r * ‖∫ θ in (0 : ℝ)..Real.pi, ‖f (r * Complex.exp (θ * Complex.I))‖‖
      ≤ r * (Real.sqrt (K * exteriorTailSum f 0 (r - 1 / 4)) / r * |Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hint (by linarith)
    _ = Real.pi * Real.sqrt (K * exteriorTailSum f 0 (r - 1 / 4)) := by
        rw [sub_zero, abs_of_pos Real.pi_pos]; field_simp

lemma exists_radii_tendsto_semicircle_integral_zero [Fact DiscSupInterpolationBounds] [FiniteDimensional ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (hF : AllDerivsWeightedL2AwayFromOrigin f) : ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n => r n *
      ∫ θ in (0 : ℝ)..Real.pi, ‖f (r n * Complex.exp (θ * Complex.I))‖) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := exists_sq_norm_mul_iteratedFDerivNorm_sq_le_tailSum hf hF
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine ⟨fun n => (n : ℝ) + 1, h1, ?_⟩
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1 - 1 / 4) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-(1 / 4)) h1).congr fun n => by ring
  have hb : Tendsto (fun n : ℕ => Real.pi * Real.sqrt (K * exteriorTailSum f 0 ((n : ℝ) + 1 - 1 / 4))) atTop (𝓝 0) := by
    have := (((tendsto_exteriorTailSum_atTop_zero hF 0).comp hr).const_mul K).sqrt.const_mul Real.pi
    simpa only [mul_zero, Real.sqrt_zero, Function.comp_apply] using this
  refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hb
  exact norm_radius_mul_integral_semicircle_le hK ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

end ExteriorWeightedDerivBounds
end MonopoleEquations
