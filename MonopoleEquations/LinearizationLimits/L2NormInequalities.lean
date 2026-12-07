import MonopoleEquations.LinearizationLimits.MomentMapBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem integralProperties [h : Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := h.out G

theorem l2NormSq_nonneg [Fact IntegralPropertiesHold] (f : 𝒜.LocalFamily W) : 0 ≤ M.l2NormSq f :=
  (integralProperties M.frameGeometry).integral_nonneg fun _ _ _ => by positivity

theorem integralNormPowFour_nonneg [Fact IntegralPropertiesHold] (f : 𝒜.LocalFamily W) : 0 ≤ M.integralNormPowFour f :=
  (integralProperties M.frameGeometry).integral_nonneg fun _ _ _ => by positivity

theorem l2NormSq_zero [Fact IntegralPropertiesHold] : M.l2NormSq (0 : 𝒜.LocalFamily W) = 0 := by
  have := (integralProperties M.frameGeometry).integral_const_mul 0 (fun _ _ => (0 : ℝ))
  simp only [zero_mul] at this
  unfold CompatibleMetric.l2NormSq; simpa using this

theorem integral_mul_sq_le [Fact IntegralPropertiesHold] {F G : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F) (hG : 𝒜.IsContinuous G) :
    M.frameGeometry.integral (fun a x => F a x * G a x) ^ 2 ≤
      M.frameGeometry.integral (fun a x => F a x ^ 2) * M.frameGeometry.integral (fun a x => G a x ^ 2) :=
  (integralProperties M.frameGeometry).integral_mul_sq_le_mul_integral_sq hF hG

theorem abs_integral_le_of_abs_le [Fact IntegralPropertiesHold] {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |f a x| ≤ g a x) : |M.frameGeometry.integral f| ≤ M.frameGeometry.integral g := by
  have hG := integralProperties M.frameGeometry
  have h1 : M.frameGeometry.integral f ≤ M.frameGeometry.integral g := hG.integral_mono hf hg fun a x hx => (le_abs_self _).trans (h a x hx)
  have h2 : M.frameGeometry.integral (fun a x => -1 * f a x) ≤ M.frameGeometry.integral g :=
    hG.integral_mono (isContinuous_mul (isContinuous_const _) hf) hg fun a x hx => by
      have := h a x hx; have := neg_abs_le (f a x); linarith
  rw [hG.integral_const_mul] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

theorem l2Inner_sq_le [Fact IntegralPropertiesHold] {f g : 𝒜.LocalFamily W} (hf : 𝒜.IsContinuous fun a x => ‖f a x‖)
    (hg : 𝒜.IsContinuous fun a x => ‖g a x‖) (hfg : 𝒜.IsContinuous fun a x => ⟪f a x, g a x⟫) :
    M.l2Inner f g ^ 2 ≤ M.l2NormSq f * M.l2NormSq g := by
  have h1 := abs_integral_le_of_abs_le M hfg (isContinuous_mul hf hg) fun a x _ => abs_real_inner_le_norm (f a x) (g a x)
  have h2 := integral_mul_sq_le M hf hg
  have h4 : M.l2Inner f g ^ 2 ≤ M.frameGeometry.integral (fun a x => ‖f a x‖ * ‖g a x‖) ^ 2 := by
    unfold CompatibleMetric.l2Inner; exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact h4.trans h2

theorem abs_l2Inner_le [Fact IntegralPropertiesHold] {f g : 𝒜.LocalFamily W} (hf : 𝒜.IsContinuous fun a x => ‖f a x‖)
    (hg : 𝒜.IsContinuous fun a x => ‖g a x‖) (hfg : 𝒜.IsContinuous fun a x => ⟪f a x, g a x⟫) {δ : ℝ} (hδ : 0 < δ) :
    |M.l2Inner f g| ≤ δ * M.l2NormSq g + M.l2NormSq f / (4 * δ) :=
  abs_le_mul_add_div_of_sq_le_mul (l2NormSq_nonneg M f) (l2NormSq_nonneg M g) hδ (l2Inner_sq_le M hf hg hfg)

theorem integral_const_mul_sq [Fact IntegralPropertiesHold] (K : ℝ) (f : 𝒜.LocalFamily ℝ) :
    M.frameGeometry.integral (fun a x => (K * f a x) ^ 2) = K ^ 2 * M.frameGeometry.integral (fun a x => f a x ^ 2) := by
  rw [← (integralProperties M.frameGeometry).integral_const_mul]; congr 1; funext a x; ring

theorem l2NormSq_le_of_norm_le_sum_four [Fact IntegralPropertiesHold] {R : 𝒜.LocalFamily W} {f₁ f₂ f₃ f₄ : 𝒜.LocalFamily ℝ} (hR : 𝒜.IsContinuous fun a x => ‖R a x‖)
    (h₁ : 𝒜.IsContinuous f₁) (h₂ : 𝒜.IsContinuous f₂) (h₃ : 𝒜.IsContinuous f₃) (h₄ : 𝒜.IsContinuous f₄)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖R a x‖ ≤ f₁ a x + f₂ a x + f₃ a x + f₄ a x) :
    M.l2NormSq R ≤ 4 * (M.frameGeometry.integral (fun a x => f₁ a x ^ 2) + M.frameGeometry.integral (fun a x => f₂ a x ^ 2) +
      M.frameGeometry.integral (fun a x => f₃ a x ^ 2) + M.frameGeometry.integral (fun a x => f₄ a x ^ 2)) := by
  have hG := integralProperties M.frameGeometry
  have c1 := isContinuous_pow h₁ 2; have c2 := isContinuous_pow h₂ 2; have c3 := isContinuous_pow h₃ 2; have c4 := isContinuous_pow h₄ 2
  have e : M.frameGeometry.integral (fun a x => 4 * (((f₁ a x ^ 2 + f₂ a x ^ 2) + f₃ a x ^ 2) + f₄ a x ^ 2)) =
      4 * (M.frameGeometry.integral (fun a x => f₁ a x ^ 2) + M.frameGeometry.integral (fun a x => f₂ a x ^ 2) +
        M.frameGeometry.integral (fun a x => f₃ a x ^ 2) + M.frameGeometry.integral (fun a x => f₄ a x ^ 2)) := by
    rw [hG.integral_const_mul, hG.integral_add (isContinuous_add (isContinuous_add c1 c2) c3) c4,
      hG.integral_add (isContinuous_add c1 c2) c3, hG.integral_add c1 c2]
  rw [← e]
  unfold CompatibleMetric.l2NormSq
  refine hG.integral_mono (isContinuous_pow hR 2) (isContinuous_mul (isContinuous_const _)
    (isContinuous_add (isContinuous_add (isContinuous_add c1 c2) c3) c4)) fun a x hx => ?_
  have h0 : 0 ≤ ‖R a x‖ := norm_nonneg _
  have hh := h a x hx
  have hs : ‖R a x‖ ^ 2 ≤ (f₁ a x + f₂ a x + f₃ a x + f₄ a x) ^ 2 := pow_le_pow_left₀ h0 hh 2
  nlinarith [sq_nonneg (f₁ a x - f₂ a x), sq_nonneg (f₁ a x - f₃ a x), sq_nonneg (f₁ a x - f₄ a x),
    sq_nonneg (f₂ a x - f₃ a x), sq_nonneg (f₂ a x - f₄ a x), sq_nonneg (f₃ a x - f₄ a x)]

theorem l2NormSq_mono [Fact IntegralPropertiesHold] {f : 𝒜.LocalFamily W} {g : 𝒜.LocalFamily W'} (hf : 𝒜.IsContinuous fun a x => ‖f a x‖)
    (hg : 𝒜.IsContinuous fun a x => ‖g a x‖) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖f a x‖ ≤ ‖g a x‖) : M.l2NormSq f ≤ M.l2NormSq g :=
  (integralProperties M.frameGeometry).integral_mono (isContinuous_pow hf 2) (isContinuous_pow hg 2) fun a x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (h a x hx) 2

theorem l2NormSq_congr_norm [Fact IntegralPropertiesHold] {f : 𝒜.LocalFamily W} {g : 𝒜.LocalFamily W'}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖f a x‖ = ‖g a x‖) : M.l2NormSq f = M.l2NormSq g :=
  (integralProperties M.frameGeometry).integral_congr fun a x hx => by simp only [h a x hx]

theorem integral_mul_mul_pow_four_le [Fact IntegralPropertiesHold] {F D Z : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F) (hD : 𝒜.IsContinuous D) (hZ : 𝒜.IsContinuous Z) :
    M.frameGeometry.integral (fun a x => F a x * (D a x * Z a x)) ^ 4 ≤
      M.frameGeometry.integral (fun a x => F a x ^ 2) ^ 2 * M.frameGeometry.integral (fun a x => D a x ^ 4) *
        M.frameGeometry.integral (fun a x => Z a x ^ 4) := by
  have hG := integralProperties M.frameGeometry
  have h1 := hG.integral_mul_sq_le_mul_integral_sq hF (isContinuous_mul hD hZ)
  have h2 := hG.integral_mul_sq_le_mul_integral_sq (isContinuous_pow hD 2) (isContinuous_pow hZ 2)
  have e1 : (fun a x => (D a x * Z a x) ^ 2) = fun a x => D a x ^ 2 * Z a x ^ 2 := by
    funext a x; ring
  have e2 : (fun a x => (D a x ^ 2) ^ 2) = fun a x => D a x ^ 4 := by funext a x; ring
  have e3 : (fun a x => (Z a x ^ 2) ^ 2) = fun a x => Z a x ^ 4 := by funext a x; ring
  simp only [e1] at h1
  simp only [e2, e3] at h2
  set I := M.frameGeometry.integral (fun a x => F a x * (D a x * Z a x))
  set J := M.frameGeometry.integral (fun a x => D a x ^ 2 * Z a x ^ 2)
  set F2 := M.frameGeometry.integral (fun a x => F a x ^ 2)
  have hF2 : 0 ≤ F2 := hG.integral_nonneg fun _ _ _ => by positivity
  have hJ : 0 ≤ J := hG.integral_nonneg fun _ _ _ => by positivity
  have h3 : (I ^ 2) ^ 2 ≤ (F2 * J) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc I ^ 4 = (I ^ 2) ^ 2 := by ring
    _ ≤ (F2 * J) ^ 2 := h3
    _ = F2 ^ 2 * J ^ 2 := by ring
    _ ≤ F2 ^ 2 * (M.frameGeometry.integral (fun a x => D a x ^ 4) * M.frameGeometry.integral (fun a x => Z a x ^ 4)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end

end CokernelEstimates
end MonopoleEquations
