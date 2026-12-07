import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueDerivBound

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by
    show f a x * g a x = f b (𝒜.transition a b x) * g b (𝒜.transition a b x)
    rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by
    show f a x + g a x = f b (𝒜.transition a b x) + g b (𝒜.transition a b x)
    rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_pow {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (n : ℕ) : 𝒜.IsContinuous (fun a x => f a x ^ n) :=
  ⟨fun a b x hx => by
    show f a x ^ n = f b (𝒜.transition a b x) ^ n
    rw [hf.1 a b x hx], fun a => (hf.2 a).pow n⟩

theorem isContinuous_norm_of_isSmoothSection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    (hκ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, ‖κ a b x v‖ = ‖v‖) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    𝒜.IsContinuous (fun a x => ‖u a x‖) :=
  ⟨fun a b x hx => by
    show ‖u a x‖ = ‖u b (𝒜.transition a b x)‖
    rw [hu.2 a b x hx, hκ a b x hx], fun a => (hu.1 a).continuousOn.norm⟩

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem integralPropertiesHold_of_fact [h : Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := h.out G

theorem l2NormSq_nonneg [Fact IntegralPropertiesHold] (f : 𝒜.LocalFamily W) : 0 ≤ M.l2NormSq f :=
  (integralPropertiesHold_of_fact M.frameGeometry).integral_nonneg fun _ _ _ => by positivity

theorem integralNormPowFour_nonneg [Fact IntegralPropertiesHold] (f : 𝒜.LocalFamily W) : 0 ≤ M.integralNormPowFour f :=
  (integralPropertiesHold_of_fact M.frameGeometry).integral_nonneg fun _ _ _ => by positivity

theorem l2NormSq_le_of_norm_le_mul [Fact IntegralPropertiesHold] {f : 𝒜.LocalFamily W} {g : 𝒜.LocalFamily W'} {K : ℝ}
    (hf : 𝒜.IsContinuous fun a x => ‖f a x‖) (hg : 𝒜.IsContinuous fun a x => ‖g a x‖) (hK : 0 ≤ K)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖f a x‖ ≤ K * ‖g a x‖) : M.l2NormSq f ≤ K ^ 2 * M.l2NormSq g := by
  have hG := integralPropertiesHold_of_fact M.frameGeometry
  unfold CompatibleMetric.l2NormSq
  rw [← hG.integral_const_mul]
  refine hG.integral_mono (isContinuous_pow hf 2) (isContinuous_mul (isContinuous_const _) (isContinuous_pow hg 2)) fun a x hx => ?_
  have h0 : 0 ≤ ‖f a x‖ := norm_nonneg _
  calc ‖f a x‖ ^ 2 ≤ (K * ‖g a x‖) ^ 2 := pow_le_pow_left₀ h0 (h a x hx) 2
    _ = K ^ 2 * ‖g a x‖ ^ 2 := by ring

theorem l2NormSq_le_of_norm_le_const [Fact IntegralPropertiesHold] {f : 𝒜.LocalFamily W} {K : ℝ} (hf : 𝒜.IsContinuous fun a x => ‖f a x‖)
    (hK : 0 ≤ K) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖f a x‖ ≤ K) :
    M.l2NormSq f ≤ K ^ 2 * M.frameGeometry.integral (fun _ _ => 1) := by
  have hG := integralPropertiesHold_of_fact M.frameGeometry
  unfold CompatibleMetric.l2NormSq
  rw [← hG.integral_const_mul]
  refine hG.integral_mono (isContinuous_pow hf 2) (isContinuous_mul (isContinuous_const _) (isContinuous_const _)) fun a x hx => ?_
  have h0 : 0 ≤ ‖f a x‖ := norm_nonneg _
  calc ‖f a x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ h0 (h a x hx) 2
    _ = K ^ 2 * 1 := by ring

theorem l2NormSq_le_three_mul_of_norm_le_add [Fact IntegralPropertiesHold] {R F G H : 𝒜.LocalFamily W}
    (hR : 𝒜.IsContinuous fun a x => ‖R a x‖) (hF : 𝒜.IsContinuous fun a x => ‖F a x‖)
    (hG' : 𝒜.IsContinuous fun a x => ‖G a x‖) (hH : 𝒜.IsContinuous fun a x => ‖H a x‖)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖R a x‖ ≤ ‖F a x‖ + ‖G a x‖ + ‖H a x‖) :
    M.l2NormSq R ≤ 3 * (M.l2NormSq F + M.l2NormSq G + M.l2NormSq H) := by
  have hG := integralPropertiesHold_of_fact M.frameGeometry
  have e : M.frameGeometry.integral (fun a x => 3 * ((‖F a x‖ ^ 2 + ‖G a x‖ ^ 2) + ‖H a x‖ ^ 2)) =
      3 * (M.l2NormSq F + M.l2NormSq G + M.l2NormSq H) := by
    rw [hG.integral_const_mul, hG.integral_add (isContinuous_add (isContinuous_pow hF 2) (isContinuous_pow hG' 2)) (isContinuous_pow hH 2),
      hG.integral_add (isContinuous_pow hF 2) (isContinuous_pow hG' 2)]
    rfl
  rw [← e]
  unfold CompatibleMetric.l2NormSq
  refine hG.integral_mono (isContinuous_pow hR 2) (isContinuous_mul (isContinuous_const _)
    (isContinuous_add (isContinuous_add (isContinuous_pow hF 2) (isContinuous_pow hG' 2)) (isContinuous_pow hH 2))) fun a x hx => ?_
  have h0 : 0 ≤ ‖R a x‖ := norm_nonneg _
  have h1 := pow_le_pow_left₀ h0 (h a x hx) 2
  nlinarith [sq_nonneg (‖F a x‖ - ‖G a x‖), sq_nonneg (‖F a x‖ - ‖H a x‖),
    sq_nonneg (‖G a x‖ - ‖H a x‖)]

theorem l2NormSq_le_two_mul_of_norm_le_mul_add [Fact IntegralPropertiesHold] {R : 𝒜.LocalFamily W} {F G : 𝒜.LocalFamily W'} {K : ℝ}
    (hR : 𝒜.IsContinuous fun a x => ‖R a x‖) (hF : 𝒜.IsContinuous fun a x => ‖F a x‖)
    (hG' : 𝒜.IsContinuous fun a x => ‖G a x‖) (hK : 0 ≤ K)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖R a x‖ ≤ K * (‖F a x‖ + ‖G a x‖)) :
    M.l2NormSq R ≤ 2 * K ^ 2 * (M.l2NormSq F + M.l2NormSq G) := by
  have hG := integralPropertiesHold_of_fact M.frameGeometry
  have e : M.frameGeometry.integral (fun a x => 2 * K ^ 2 * (‖F a x‖ ^ 2 + ‖G a x‖ ^ 2)) =
      2 * K ^ 2 * (M.l2NormSq F + M.l2NormSq G) := by
    rw [hG.integral_const_mul, hG.integral_add (isContinuous_pow hF 2) (isContinuous_pow hG' 2)]
    rfl
  rw [← e]
  unfold CompatibleMetric.l2NormSq
  refine hG.integral_mono (isContinuous_pow hR 2) (isContinuous_mul (isContinuous_const _)
    (isContinuous_add (isContinuous_pow hF 2) (isContinuous_pow hG' 2))) fun a x hx => ?_
  have h0 : 0 ≤ ‖R a x‖ := norm_nonneg _
  have h1 := pow_le_pow_left₀ h0 (h a x hx) 2
  have h2 : (K * (‖F a x‖ + ‖G a x‖)) ^ 2 ≤ 2 * K ^ 2 * (‖F a x‖ ^ 2 + ‖G a x‖ ^ 2) := by
    have : (‖F a x‖ + ‖G a x‖) ^ 2 ≤ 2 * (‖F a x‖ ^ 2 + ‖G a x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖F a x‖ - ‖G a x‖)]
    calc (K * (‖F a x‖ + ‖G a x‖)) ^ 2 = K ^ 2 * (‖F a x‖ + ‖G a x‖) ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * (‖F a x‖ ^ 2 + ‖G a x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  linarith

theorem integral_mul_mul_pow_four_le [Fact IntegralPropertiesHold] {F D Z : 𝒜.LocalFamily ℝ} (hF : 𝒜.IsContinuous F) (hD : 𝒜.IsContinuous D) (hZ : 𝒜.IsContinuous Z) :
    M.frameGeometry.integral (fun a x => F a x * (D a x * Z a x)) ^ 4 ≤
      M.frameGeometry.integral (fun a x => F a x ^ 2) ^ 2 * M.frameGeometry.integral (fun a x => D a x ^ 4) *
        M.frameGeometry.integral (fun a x => Z a x ^ 4) := by
  have hG := integralPropertiesHold_of_fact M.frameGeometry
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

end WordValueDerivBound
end MonopoleEquations
