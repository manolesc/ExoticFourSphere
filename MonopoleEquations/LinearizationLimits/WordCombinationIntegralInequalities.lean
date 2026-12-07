import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationIntegralEstimates

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by
    show f a x * g a x = f b (𝒜.transition a b x) * g b (𝒜.transition a b x)
    rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_sum {ι : Type} (s : Finset ι) {f : ι → 𝒜.LocalFamily ℝ} (h : ∀ i ∈ s, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous (fun a x => ∑ i ∈ s, f i a x) :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i hi => (h i hi).1 a b x hx,
    fun a => continuousOn_finsetSum _ fun i hi => (h i hi).2 a⟩

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem isSmoothSection_sum_smul {κ : TransitionCocycle 𝒜 W} {N : ℕ} {v : Fin N → 𝒜.LocalFamily W} (hv : ∀ i, κ.IsSmoothSection (v i))
    (γ : Fin N → ℝ) : κ.IsSmoothSection (fun a x => ∑ i, γ i • v i a x) := by
  refine ⟨fun a => ContDiffOn.sum fun i _ => contDiffOn_const.smul ((hv i).1 a), fun a b x hx => ?_⟩
  show ∑ i, γ i • v i a x = κ a b x (∑ i, γ i • v i b (𝒜.transition a b x))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, (hv i).2 a b x hx]

end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem abs_apply_le_norm {N : ℕ} (γ : StandardInnerSpace N) (i : Fin N) : |γ i| ≤ ‖γ‖ := by
  have := PiLp.norm_apply_le γ i
  rwa [Real.norm_eq_abs] at this

theorem norm_sum_smul_le_norm_mul_sum_norm {N : ℕ} (γ : StandardInnerSpace N) (v : Fin N → W) :
    ‖∑ i, γ i • v i‖ ≤ ‖γ‖ * ∑ i, ‖v i‖ := by
  calc ‖∑ i, γ i • v i‖ ≤ ∑ i, ‖γ i • v i‖ := _root_.norm_sum_le _ _
    _ = ∑ i, |γ i| * ‖v i‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, ‖γ‖ * ‖v i‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (abs_apply_le_norm γ i) (norm_nonneg _)
    _ = ‖γ‖ * ∑ i, ‖v i‖ := by rw [Finset.mul_sum]

theorem norm_sum_smul_sq_le {N : ℕ} (γ : StandardInnerSpace N) (v : Fin N → W) :
    ‖∑ i, γ i • v i‖ ^ 2 ≤ ‖γ‖ ^ 2 * ((N : ℝ) * ∑ i, ‖v i‖ ^ 2) := by
  have h1 := norm_sum_smul_le_norm_mul_sum_norm γ v
  have h2 : (∑ i, ‖v i‖) ^ 2 ≤ (N : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => ‖v i‖)
    simpa using this
  calc ‖∑ i, γ i • v i‖ ^ 2 ≤ (‖γ‖ * ∑ i, ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖γ‖ ^ 2 * (∑ i, ‖v i‖) ^ 2 := by ring
    _ ≤ ‖γ‖ ^ 2 * ((N : ℝ) * ∑ i, ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem orthogonalSumMk_fst (u : W) (v : W) : (orthogonalSumMk u v).fst = u := rfl

theorem norm_orthogonalSumMk_zero {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (u : W) :
    ‖(orthogonalSumMk u (0 : W'))‖ = ‖u‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (orthogonalSumMk u (0 : W'))
  have h' : ‖(orthogonalSumMk u (0 : W'))‖ ^ 2 = ‖u‖ ^ 2 := by rw [h]; simp [orthogonalSumMk]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

theorem norm_fst_le_norm {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (u : OrthogonalSum W W') :
    ‖u.fst‖ ≤ ‖u‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 u
  have : ‖u.fst‖ ^ 2 ≤ ‖u‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ‖u.snd‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integralPropertiesHold_of_fact [h : Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := h.out G

theorem integral_sq_norm_nonneg [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) (f : 𝒜.LocalFamily W) : 0 ≤ G.integral fun a x => ‖f a x‖ ^ 2 :=
  (integralPropertiesHold_of_fact G).integral_nonneg fun _ _ _ => by positivity

theorem integral_le_const_mul_integral_one [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {f : 𝒜.LocalFamily ℝ} {K : ℝ} (hf : 𝒜.IsContinuous f)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x ≤ K) : G.integral f ≤ K * G.integral (fun _ _ => 1) := by
  have hG := integralPropertiesHold_of_fact G
  rw [← hG.integral_const_mul]
  exact hG.integral_mono hf (isContinuous_mul (isContinuous_const _) (isContinuous_const _)) fun a x hx => by
    simpa using h a x hx

theorem sq_integral_inner_le_mul [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily W} (hI : 𝒜.IsContinuous fun a x => ⟪f a x, g a x⟫)
    (hf : 𝒜.IsContinuous fun a x => ‖f a x‖) (hg : 𝒜.IsContinuous fun a x => ‖g a x‖) :
    (G.integral fun a x => ⟪f a x, g a x⟫) ^ 2 ≤
      (G.integral fun a x => ‖f a x‖ ^ 2) * G.integral fun a x => ‖g a x‖ ^ 2 := by
  have hG := integralPropertiesHold_of_fact G
  have h1 : (G.integral fun a x => ⟪f a x, g a x⟫) ≤ G.integral fun a x => ‖f a x‖ * ‖g a x‖ :=
    hG.integral_mono hI (isContinuous_mul hf hg) fun a x _ => real_inner_le_norm _ _
  have h2 : -(G.integral fun a x => ‖f a x‖ * ‖g a x‖) ≤ G.integral fun a x => ⟪f a x, g a x⟫ := by
    have e := hG.integral_const_mul (-1) fun a x => ‖f a x‖ * ‖g a x‖
    rw [neg_one_mul] at e
    rw [← e]
    exact hG.integral_mono (isContinuous_mul (isContinuous_const _) (isContinuous_mul hf hg)) hI fun a x _ => by
      have := abs_real_inner_le_norm (f a x) (g a x)
      have := neg_abs_le ⟪f a x, g a x⟫
      linarith
  have h3 := hG.integral_mul_sq_le_mul_integral_sq hf hg
  calc (G.integral fun a x => ⟪f a x, g a x⟫) ^ 2 ≤ (G.integral fun a x => ‖f a x‖ * ‖g a x‖) ^ 2 :=
        sq_le_sq' h2 h1
    _ ≤ _ := h3

end

end WordCombinationIntegralEstimates
end MonopoleEquations
