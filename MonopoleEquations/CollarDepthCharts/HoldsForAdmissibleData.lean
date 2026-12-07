import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
open Filter
namespace MonopoleEquations.BubbleGluing

theorem HoldsForAdmissibleData.and {P Q : DeformationData → ℝ → Prop} (hP : HoldsForAdmissibleData P) (hQ : HoldsForAdmissibleData Q) :
    HoldsForAdmissibleData fun a C' => ∃ C₁ C₂, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ C₁ ≤ C' ∧ C₂ ≤ C' ∧ P a C₁ ∧ Q a C₂ := by
  intro c κ CB Ks C C₁
  obtain ⟨A, hA, h1⟩ := hP c κ CB Ks C C₁
  obtain ⟨B, hB, h2⟩ := hQ c κ CB Ks C C₁
  refine ⟨max A B, le_max_of_le_left hA, fun R C₀ η θ => ?_⟩
  filter_upwards [h1 R C₀ η θ, h2 R C₀ η θ] with R₁ g1 g2
  filter_upwards [g1, g2] with L k1 k2 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  exact ⟨A, B, hA, hB, le_max_left _ _, le_max_right _ _, k1 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok,
    k2 a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok⟩

theorem HoldsForAdmissibleData.and_const {P Q : DeformationData → Prop} (hP : HoldsForAdmissibleData fun a _ => P a) (hQ : HoldsForAdmissibleData fun a _ => Q a) :
    HoldsForAdmissibleData fun a _ => P a ∧ Q a := by
  intro c κ CB Ks C C₁
  obtain ⟨A, hA, h⟩ := (hP.and hQ) c κ CB Ks C C₁
  refine ⟨A, hA, fun R C₀ η θ => ?_⟩
  filter_upwards [h R C₀ η θ] with R₁ g
  filter_upwards [g] with L k a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  obtain ⟨_, _, _, _, _, _, p, q⟩ := k a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  exact ⟨p, q⟩

theorem HoldsForAdmissibleData.mono {P Q : DeformationData → ℝ → Prop} (hP : HoldsForAdmissibleData P)
    (h : ∀ a C' C₁, 1 ≤ C' → a.IsAdmissible C₁ → P a C' → Q a C') : HoldsForAdmissibleData Q := by
  intro c κ CB Ks C C₁
  obtain ⟨A, hA, h1⟩ := hP c κ CB Ks C C₁
  refine ⟨A, hA, fun R C₀ η θ => ?_⟩
  filter_upwards [h1 R C₀ η θ] with R₁ g
  filter_upwards [g] with L k a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  exact h a A C₁ hA ok (k a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok)

theorem HoldsForAdmissibleData.of_eventually_large {N : ConstantChoice → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ c κ CB Ks C C₁ R C₀ η θ, ∀ᶠ R₁ in atTop, ∀ᶠ L in atTop, N c κ CB Ks C C₁ R C₀ η θ R₁ L) :
    HoldsForAdmissibleData fun a _ => ∃ C₁, a.IsAdmissible C₁ ∧ N a.constantData.constants a.constantData.kappa a.boundConstant a.scaleConstant a.constant C₁ a.capRadius a.baseConstant a.eta a.theta a.radiusOffset a.depth := by
  intro c κ CB Ks C C₁
  refine ⟨1, le_rfl, fun R C₀ η θ => ?_⟩
  filter_upwards [h c κ CB Ks C C₁ R C₀ η θ] with R₁ g
  filter_upwards [g] with L k a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  exact ⟨C₁, ok, k⟩

end MonopoleEquations.BubbleGluing
