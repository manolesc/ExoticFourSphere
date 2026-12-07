import MonopoleEquations.ControlledCharts.ComplexPairCoordinateProjections
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

def WeightedJetBound (g : RealFourSpace → ℝ) (x : RealFourSpace) (N : RealFourSpace → ℝ) (c0 c1 c2 : ℝ) : Prop :=
  IsSmoothNear g x ∧ |g x| ≤ c0 ∧ (∀ v, |fderiv ℝ g x v| ≤ c1 * N v) ∧ ∀ v, |⟪complexSecondDeriv g x v, v⟫| ≤ c2 * N v ^ 2

def ScaledJetBound (g : RealFourSpace → ℝ) (x : RealFourSpace) (N : RealFourSpace → ℝ) (W c : ℝ) : Prop := WeightedJetBound g x N c (c * W) (c * W ^ 2)

theorem abs_mul_le_mul_of_abs_le {p q P Q : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) : |p * q| ≤ P * Q := by
  rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) (le_trans (abs_nonneg _) hp)

theorem differentiableAt_of_isSmoothNear {g : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsSmoothNear g x) : DifferentiableAt ℝ g x :=
  h.self_of_nhds.differentiableAt (by simp)

theorem WeightedJetBound.mono {g : RealFourSpace → ℝ} {x : RealFourSpace} {N : RealFourSpace → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (hN0 : ∀ v, 0 ≤ N v)
    (h : WeightedJetBound g x N a0 a1 a2) (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) : WeightedJetBound g x N b0 b1 b2 :=
  ⟨h.1, le_trans h.2.1 h0, fun v => le_trans (h.2.2.1 v) (mul_le_mul_of_nonneg_right h1 (hN0 v)),
    fun v => le_trans (h.2.2.2 v) (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))⟩

section
variable [Fact ComplexSecondDerivCalculus]

theorem WeightedJetBound.mul {f g : RealFourSpace → ℝ} {x : RealFourSpace} {N : RealFourSpace → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ}
    (hN : ∀ v, N (complexStructure v) = N v) (hf : WeightedJetBound f x N a0 a1 a2) (hg : WeightedJetBound g x N b0 b1 b2) :
    WeightedJetBound (fun y => f y * g y) x N (a0 * b0) (a0 * b1 + a1 * b0) (a0 * b2 + a2 * b0 + 2 * (a1 * b1)) := by
  obtain ⟨sf, f0, f1, f2⟩ := hf
  obtain ⟨sg, g0, g1, g2⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [sf, sg] with y h1 h2; exact h1.mul h2
  · exact abs_mul_le_mul_of_abs_le f0 g0
  · intro v
    rw [fderiv_fun_mul (differentiableAt_of_isSmoothNear sf) (differentiableAt_of_isSmoothNear sg)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have e1 := abs_mul_le_mul_of_abs_le f0 (g1 v); have e2 := abs_mul_le_mul_of_abs_le g0 (f1 v)
    calc |f x * fderiv ℝ g x v + g x * fderiv ℝ f x v|
        ≤ |f x * fderiv ℝ g x v| + |g x * fderiv ℝ f x v| := abs_add_le _ _
      _ ≤ a0 * (b1 * N v) + b0 * (a1 * N v) := add_le_add e1 e2
      _ = _ := by ring
  · intro v
    rw [(Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_mul sf sg]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
      real_inner_smul_left]
    rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply]
    have e1 := abs_mul_le_mul_of_abs_le f0 (g2 v); have e2 := abs_mul_le_mul_of_abs_le g0 (f2 v)
    have m1 := abs_mul_le_mul_of_abs_le (f1 v) (g1 v); have m2 := abs_mul_le_mul_of_abs_le (f1 (complexStructure v)) (g1 (complexStructure v))
    rw [hN] at m2
    have ee : f x * ⟪complexSecondDeriv g x v, v⟫ + g x * ⟪complexSecondDeriv f x v, v⟫ + 2 * ((fderiv ℝ f x v * fderiv ℝ g x v +
        fderiv ℝ g x v * fderiv ℝ f x v + fderiv ℝ f x (complexStructure v) * fderiv ℝ g x (complexStructure v) +
        fderiv ℝ g x (complexStructure v) * fderiv ℝ f x (complexStructure v)) / 4) =
        f x * ⟪complexSecondDeriv g x v, v⟫ + g x * ⟪complexSecondDeriv f x v, v⟫ + (fderiv ℝ f x v * fderiv ℝ g x v +
        fderiv ℝ f x (complexStructure v) * fderiv ℝ g x (complexStructure v)) := by ring
    rw [ee]
    calc _ ≤ |f x * ⟪complexSecondDeriv g x v, v⟫ + g x * ⟪complexSecondDeriv f x v, v⟫| + |fderiv ℝ f x v * fderiv ℝ g x v +
          fderiv ℝ f x (complexStructure v) * fderiv ℝ g x (complexStructure v)| := abs_add_le _ _
      _ ≤ (|f x * ⟪complexSecondDeriv g x v, v⟫| + |g x * ⟪complexSecondDeriv f x v, v⟫|) + (|fderiv ℝ f x v * fderiv ℝ g x v| +
          |fderiv ℝ f x (complexStructure v) * fderiv ℝ g x (complexStructure v)|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (a0 * (b2 * N v ^ 2) + b0 * (a2 * N v ^ 2)) + (a1 * N v * (b1 * N v) + a1 * N v * (b1 * N v)) :=
          add_le_add (add_le_add e1 e2) (add_le_add m1 m2)
      _ = _ := by ring

theorem WeightedJetBound.add {f g : RealFourSpace → ℝ} {x : RealFourSpace} {N : RealFourSpace → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ}
    (hf : WeightedJetBound f x N a0 a1 a2) (hg : WeightedJetBound g x N b0 b1 b2) :
    WeightedJetBound (fun y => f y + g y) x N (a0 + b0) (a1 + b1) (a2 + b2) := by
  obtain ⟨sf, f0, f1, f2⟩ := hf
  obtain ⟨sg, g0, g1, g2⟩ := hg
  refine ⟨?_, le_trans (abs_add_le _ _) (add_le_add f0 g0), fun v => ?_, fun v => ?_⟩
  · filter_upwards [sf, sg] with y h1 h2; exact h1.add h2
  · rw [fderiv_fun_add (differentiableAt_of_isSmoothNear sf) (differentiableAt_of_isSmoothNear sg), ContinuousLinearMap.add_apply, add_mul]
    exact le_trans (abs_add_le _ _) (add_le_add (f1 v) (g1 v))
  · rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub sf sg).1, ContinuousLinearMap.add_apply, inner_add_left, add_mul]
    exact le_trans (abs_add_le _ _) (add_le_add (f2 v) (g2 v))

theorem WeightedJetBound.sub {f g : RealFourSpace → ℝ} {x : RealFourSpace} {N : RealFourSpace → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ}
    (hf : WeightedJetBound f x N a0 a1 a2) (hg : WeightedJetBound g x N b0 b1 b2) :
    WeightedJetBound (fun y => f y - g y) x N (a0 + b0) (a1 + b1) (a2 + b2) := by
  obtain ⟨sf, f0, f1, f2⟩ := hf
  obtain ⟨sg, g0, g1, g2⟩ := hg
  refine ⟨?_, le_trans (abs_sub _ _) (add_le_add f0 g0), fun v => ?_, fun v => ?_⟩
  · filter_upwards [sf, sg] with y h1 h2; exact h1.sub h2
  · rw [fderiv_fun_sub (differentiableAt_of_isSmoothNear sf) (differentiableAt_of_isSmoothNear sg), ContinuousLinearMap.sub_apply, add_mul]
    exact le_trans (abs_sub _ _) (add_le_add (f1 v) (g1 v))
  · rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub sf sg).2, ContinuousLinearMap.sub_apply, inner_sub_left, add_mul]
    exact le_trans (abs_sub _ _) (add_le_add (f2 v) (g2 v))

theorem ScaledJetBound.mul {f g : RealFourSpace → ℝ} {x : RealFourSpace} {N : RealFourSpace → ℝ} {W α β : ℝ} (hW : 0 ≤ W) (hN0 : ∀ v, 0 ≤ N v)
    (hN : ∀ v, N (complexStructure v) = N v) (hf : ScaledJetBound f x N W α) (hg : ScaledJetBound g x N W β) :
    ScaledJetBound (fun y => f y * g y) x N W (4 * (α * β)) := by
  have hα : 0 ≤ α := le_trans (abs_nonneg _) hf.2.1
  have hβ : 0 ≤ β := le_trans (abs_nonneg _) hg.2.1
  have hab := mul_nonneg hα hβ
  refine (WeightedJetBound.mul hN hf hg).mono hN0 ?_ ?_ ?_
  · nlinarith
  · nlinarith [mul_nonneg hab hW]
  · nlinarith [mul_nonneg hab (sq_nonneg W)]

theorem ScaledJetBound.mono {g : RealFourSpace → ℝ} {x : RealFourSpace} {N : RealFourSpace → ℝ} {W W' α β : ℝ} (hN0 : ∀ v, 0 ≤ N v)
    (h : ScaledJetBound g x N W α) (hα : α ≤ β) (hW : W ≤ W') (hW0 : 0 ≤ W) : ScaledJetBound g x N W' β := by
  have h0 : 0 ≤ α := le_trans (abs_nonneg _) h.2.1
  refine WeightedJetBound.mono hN0 h hα ?_ ?_
  · exact mul_le_mul hα hW hW0 (le_trans h0 hα)
  · exact mul_le_mul hα (pow_le_pow_left₀ hW0 hW 2) (sq_nonneg _) (le_trans h0 hα)
end

end MonopoleEquations.CornerOverlapCorrection
