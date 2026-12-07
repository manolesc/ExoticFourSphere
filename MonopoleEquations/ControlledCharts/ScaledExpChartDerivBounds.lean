import MonopoleEquations.ControlledCharts.ExpChartOnDivisorDerivBounds
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExpChartDerivBounds
open MonopoleEquations.BubbleGluing

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {K : Set ℂ} {β₀ δ : ℝ}

theorem isCompact_closedBallProdCthickening (hK : IsCompact K) : IsCompact (closedBallProdCthickening K β₀ δ) :=
  (isCompact_closedBall 0 δ).prod hK.cthickening

theorem exists_isSmoothNear_on_closedBallProdCthickening (Ψ : ComplexTwoSpace → A) (hK : IsCompact K) (hΨ : ∀ w ∈ cthickening β₀ K, IsSmoothNear Ψ (0, w)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ y ∈ closedBallProdCthickening K β₀ δ, IsSmoothNear Ψ y := by
  have hc : IsCompact (({0} : Set ℂ) ×ˢ cthickening β₀ K) := isCompact_singleton.prod hK.cthickening
  have ho : IsOpen {q : ComplexTwoSpace | IsSmoothNear Ψ q} := by
    show IsOpen {q : ComplexTwoSpace | ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ Ψ y}
    exact isOpen_setOf_eventually_nhds
  have hs : ({0} : Set ℂ) ×ˢ cthickening β₀ K ⊆ {q : ComplexTwoSpace | IsSmoothNear Ψ q} := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact hΨ w hw
  obtain ⟨r, hr, hsub⟩ := hc.exists_thickening_subset_open ho hs
  refine ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  apply hsub
  rw [mem_thickening_iff]
  refine ⟨(0, w), ⟨mem_singleton _, hw⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]
  have := mem_closedBall_zero_iff.1 hz
  linarith [min_le_left (r / 2) 1]

variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions]

theorem hasUniformDerivBounds_sub_expChart (Ψ : ComplexTwoSpace → A) (hK : IsCompact K) (hδ : δ ≤ 1) (hKK : ∀ y ∈ closedBallProdCthickening K β₀ δ, IsSmoothNear Ψ y) :
    HasUniformDerivBounds 20 chartDomain normMulExp (fun (i : ExpChartParams K β₀ δ) x => Ψ (expChart i x) - Ψ (expChartOnDivisor i x)) :=
  hasUniformDerivBounds_comp_sub_comp 20 chartDomain normMulExp (closedBallProdCthickening K β₀ δ) Ψ expChart expChartOnDivisor (isCompact_closedBallProdCthickening hK) hKK (hasUniformDerivBounds_expChart hK hδ 20) mapsTo_expChart (hasUniformDerivBounds_expChartOnDivisor hK 20) mapsTo_expChartOnDivisor (hasUniformDerivBounds_expChart_sub_expChartOnDivisor 20)

theorem hasUniformDerivBounds_sub_expChart_scaleFactor_smul (Ψ : ComplexTwoSpace → A) (hK : IsCompact K) (hδ : δ ≤ 1) (hKK : ∀ y ∈ closedBallProdCthickening K β₀ δ, IsSmoothNear Ψ y) :
    HasUniformDerivBounds 20 limitChartDomain (fun (i : ExpChartParams K β₀ δ) => scaleFactor i ^ 20 * normMulExp i)
      (fun i ξ => Ψ (expChart i (scaleFactor i • ξ)) - Ψ (expChartOnDivisor i (scaleFactor i • ξ))) := by
  obtain ⟨hsm, C, hC0, hC⟩ := hasUniformDerivBounds_sub_expChart Ψ hK hδ hKK
  have hmem : ∀ (i : ExpChartParams K β₀ δ) (ξ : RealFourSpace), ξ ∈ limitChartDomain i → scaleFactor i • ξ ∈ chartDomain i := fun i ξ hξ => by
    have h1 := mem_ball_zero_iff.1 hξ
    have h2 := one_le_scaleFactor i
    rw [chartDomain, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  refine ⟨fun i ξ hξ => isSmoothNear_comp_smul (f := fun x => Ψ (expChart i x) - Ψ (expChartOnDivisor i x)) (hsm i _ (hmem i ξ hξ)), C, hC0,
    fun i ξ hξ j hj => ?_⟩
  have h1 := norm_iteratedFDeriv_comp_smul_le (fun x => Ψ (expChart i x) - Ψ (expChartOnDivisor i x)) (c := scaleFactor i) (by linarith [one_le_scaleFactor i]) ξ j
  have h2 := hC i _ (hmem i ξ hξ) j hj
  have h3 : scaleFactor i ^ j ≤ scaleFactor i ^ 20 := pow_le_pow_right₀ (one_le_scaleFactor i) hj
  calc _ ≤ scaleFactor i ^ j * ‖iteratedFDeriv ℝ j (fun x => Ψ (expChart i x) - Ψ (expChartOnDivisor i x)) (scaleFactor i • ξ)‖ := h1
    _ ≤ scaleFactor i ^ 20 * (C * normMulExp i) := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
    _ = C * (scaleFactor i ^ 20 * normMulExp i) := by ring

theorem hasUniformDerivBounds_comp_scaledExpChart (Ψ : ComplexTwoSpace → A) (hK : IsCompact K) (hδ : δ ≤ 1) (hKK : ∀ y ∈ closedBallProdCthickening K β₀ δ, IsSmoothNear Ψ y) :
    HasUniformDerivBounds 20 limitChartDomain (fun (i : ExpChartParams K β₀ δ) => 1 + scaleFactor i ^ 20 * normMulExp i) (fun i => Ψ ∘ scaledExpChart i.1.1 i.1.2.1 i.1.2.2 ∘ realFourSpaceToComplexPair) := by
  have hE := hasUniformDerivBounds_comp 20 limitChartDomain (closedBallProdCthickening K β₀ δ) Ψ limitChartOnDivisor (isCompact_closedBallProdCthickening hK) hKK (hasUniformDerivBounds_limitChartOnDivisor hK 20) mapsTo_limitChartOnDivisor
  have hw : ∀ i : ExpChartParams K β₀ δ, 0 ≤ scaleFactor i ^ 20 * normMulExp i := fun i => mul_nonneg (by positivity) (normMulExp_nonneg i)
  have h1 := hasUniformDerivBounds_mono (w' := fun (i : ExpChartParams K β₀ δ) => 1 + scaleFactor i ^ 20 * normMulExp i) hE le_rfl (fun _ => subset_rfl)
    ⟨1, zero_le_one, fun i _ => by simp only [Pi.one_apply, one_mul]; linarith [hw i]⟩
  have h2 := hasUniformDerivBounds_mono (w' := fun (i : ExpChartParams K β₀ δ) => 1 + scaleFactor i ^ 20 * normMulExp i) (hasUniformDerivBounds_sub_expChart_scaleFactor_smul Ψ hK hδ hKK) le_rfl
    (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by linarith [hw i]⟩
  exact hasUniformDerivBounds_congr (hasUniformDerivBounds_add h1 h2) fun i x _ => Filter.Eventually.of_forall fun y => comp_scaledExpChart_eq_add_sub Ψ i y

theorem hasUniformDerivBounds_comp_scaledExpChart_of_eq_zero (Ψ : ComplexTwoSpace → A) (hK : IsCompact K) (hδ : δ ≤ 1) (hKK : ∀ y ∈ closedBallProdCthickening K β₀ δ, IsSmoothNear Ψ y)
    (hv : ∀ w ∈ cthickening β₀ K, Ψ (0, w) = 0) :
    HasUniformDerivBounds 20 limitChartDomain (fun (i : ExpChartParams K β₀ δ) => scaleFactor i ^ 20 * normMulExp i) (fun i => Ψ ∘ scaledExpChart i.1.1 i.1.2.1 i.1.2.2 ∘ realFourSpaceToComplexPair) :=
  hasUniformDerivBounds_congr (hasUniformDerivBounds_sub_expChart_scaleFactor_smul Ψ hK hδ hKK) fun i x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [comp_scaledExpChart_eq_add_sub Ψ i y, show Ψ (limitChartOnDivisor i y) = 0 from hv _ (mapsTo_limitChartOnDivisor i hy).2, zero_add]
end
end MonopoleEquations.ExpChartDerivBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ExpChartDerivBounds

theorem expChartDerivBound_of_closure [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] : ExpChartDerivBound := by
  intro A _ _ K β₀ Ψ hK hβ hΨ
  obtain ⟨δ, hδ0, hδ1, hKK⟩ := exists_isSmoothNear_on_closedBallProdCthickening Ψ hK hΨ
  obtain ⟨hsm, C1, hC1, hb1⟩ := hasUniformDerivBounds_comp_scaledExpChart (β₀ := β₀) Ψ hK hδ1 hKK
  have hvan : ∃ C2 : ℝ, 0 ≤ C2 ∧ ((∀ w ∈ cthickening β₀ K, Ψ (0, w) = 0) → ∀ (i : ExpChartParams K β₀ δ),
      ∀ ξ ∈ ball (0 : RealFourSpace) 2, ∀ j ≤ 20,
        ‖iteratedFDeriv ℝ j (Ψ ∘ scaledExpChart i.1.1 i.1.2.1 i.1.2.2 ∘ realFourSpaceToComplexPair) ξ‖ ≤ C2 * (scaleFactor i ^ 20 * normMulExp i)) := by
    by_cases hv : ∀ w ∈ cthickening β₀ K, Ψ (0, w) = 0
    · obtain ⟨-, C2, hC2, hb2⟩ := hasUniformDerivBounds_comp_scaledExpChart_of_eq_zero Ψ hK hδ1 hKK hv
      exact ⟨C2, hC2, fun _ i ξ hξ j hj => hb2 i ξ hξ j hj⟩
    · exact ⟨0, le_rfl, fun h => absurd h hv⟩
  obtain ⟨C2, hC2, hb2⟩ := hvan
  refine ⟨δ, max C1 C2, hδ0, le_max_of_le_left hC1, fun p α β hp hα hβ hβ1 hβ2 hx => ?_⟩
  let i : ExpChartParams K β₀ δ := ⟨(p, α, β), hp, hα, hβ, hβ1, hβ2, hx⟩
  have hW : scaleFactor i ^ 20 * normMulExp i = (1 + α) ^ 20 * ‖p.1‖ * Real.exp (2 * α) := by
    show (1 + α) ^ 20 * (‖p.1‖ * Real.exp (2 * α)) = _
    ring
  have hW0 : 0 ≤ scaleFactor i ^ 20 * normMulExp i := mul_nonneg (by positivity) (normMulExp_nonneg i)
  refine ⟨fun ξ hξ => ⟨hsm i ξ hξ, fun j hj => ?_⟩, fun hv ξ hξ => ⟨hsm i ξ hξ, fun j hj => ?_⟩⟩
  · calc _ ≤ C1 * (1 + scaleFactor i ^ 20 * normMulExp i) := hb1 i ξ hξ j hj
      _ ≤ max C1 C2 * (1 + scaleFactor i ^ 20 * normMulExp i) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      _ = _ := by rw [hW]
  · calc _ ≤ C2 * (scaleFactor i ^ 20 * normMulExp i) := hb2 hv i ξ hξ j hj
      _ ≤ max C1 C2 * (scaleFactor i ^ 20 * normMulExp i) := mul_le_mul_of_nonneg_right (le_max_right _ _) hW0
      _ = _ := by rw [hW]

instance instFactUniformDerivBoundsExp [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] :
    Fact ExpChartDerivBound := ⟨expChartDerivBound_of_closure⟩

end MonopoleEquations.BubbleGluing
