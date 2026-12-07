import MonopoleEquations.ControlledCharts.RescaledChartCompactBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem complexPairToRealFourSpace_add_smul [Fact OrthogonalComplexStructureFacts] (a b : ComplexTwoSpace) (r : ℝ) : complexPairToRealFourSpace (a + r • b) = complexPairToRealFourSpace a + r • complexPairToRealFourSpace b := by
  obtain ⟨e, he, -⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← he]; simp [map_add, map_smul]

theorem realMapOfComplexPairMap_rescaledChart [Fact OrthogonalComplexStructureFacts] (u : ComplexTwoSpace) (ρ : ℝ) : realMapOfComplexPairMap (rescaledChart u ρ) = fun y => complexPairToRealFourSpace u + ρ • y := by
  funext y
  simp only [realMapOfComplexPairMap, Function.comp, rescaledChart_eq_add_smul, complexPairToRealFourSpace_add_smul, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem fderiv_realMapOfComplexPairMap_rescaledChart [Fact OrthogonalComplexStructureFacts] (u : ComplexTwoSpace) (ρ : ℝ) (x : RealFourSpace) :
    fderiv ℝ (realMapOfComplexPairMap (rescaledChart u ρ)) x = ρ • ContinuousLinearMap.id ℝ RealFourSpace := by
  rw [realMapOfComplexPairMap_rescaledChart]
  exact (((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ρ).const_add (complexPairToRealFourSpace u)).fderiv

theorem complexSecondDeriv_coercive_of_iteratedFDeriv_sub_le [Fact ComplexSecondDerivCalculus] {G0 Gt : RealFourSpace → ℝ} {x : RealFourSpace} (h0s : IsSmoothNear G0 x) (hts : IsSmoothNear Gt x) {a b : ℝ}
    (h0 : ∀ v, a * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv G0 x v, v⟫)
    (hd : ‖iteratedFDeriv ℝ 2 (fun y => Gt y - G0 y) x‖ ≤ b) :
    ∀ v, (a - b) * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv Gt x v, v⟫ := by
  have hsd : IsSmoothNear (fun y => Gt y - G0 y) x := by
    filter_upwards [h0s, hts] with y h1 h2; exact h2.sub h1
  have hl := ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub hts h0s).2
  have hn := (Fact.out : ComplexSecondDerivCalculus).norm_complexSecondDeriv_le hsd
  intro v
  have e1 : ⟪complexSecondDeriv Gt x v, v⟫ = ⟪complexSecondDeriv G0 x v, v⟫ + ⟪complexSecondDeriv (fun y => Gt y - G0 y) x v, v⟫ := by
    rw [hl]; simp only [ContinuousLinearMap.coe_sub', Pi.sub_apply, inner_sub_left]; ring
  have e2 : |⟪complexSecondDeriv (fun y => Gt y - G0 y) x v, v⟫| ≤ b * ‖v‖ ^ 2 := by
    calc |⟪complexSecondDeriv (fun y => Gt y - G0 y) x v, v⟫| ≤ ‖complexSecondDeriv (fun y => Gt y - G0 y) x v‖ * ‖v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖complexSecondDeriv (fun y => Gt y - G0 y) x‖ * ‖v‖ * ‖v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ b * ‖v‖ * ‖v‖ := by gcongr; exact hn.trans hd
      _ = b * ‖v‖ ^ 2 := by ring
  have := (abs_le.1 e2).1
  nlinarith [h0 v]

theorem complexSecondDeriv_pullbackPotential_rescaledChart_coercive [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] (u : ComplexTwoSpace) {ρ : ℝ} (hρ : ρ ≠ 0) (w : ComplexTwoSpace → ℝ) (x : RealFourSpace)
    (hsm : IsSmoothNear w (rescaledChart u ρ (realFourSpaceToComplexPair x))) (c0 : ℝ)
    (h : ∀ v, c0 * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (w ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (rescaledChart u ρ (realFourSpaceToComplexPair x))) v, v⟫) :
    ∀ v, ρ ^ 2 * c0 * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback w (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) x v, v⟫ := by
  have hl := ((Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential w (rescaledChart u ρ) 1 (realFourSpaceToComplexPair x) (isHolomorphicWithSignAt_rescaledChart u hρ _) hsm).2.1
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair, fderiv_realMapOfComplexPairMap_rescaledChart] at hl
  intro v
  rw [hl]
  have e : ⟪adjointConj (ρ • ContinuousLinearMap.id ℝ RealFourSpace) (complexSecondDeriv (w ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (rescaledChart u ρ (realFourSpaceToComplexPair x)))) v, v⟫ =
      ρ ^ 2 * ⟪complexSecondDeriv (w ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (rescaledChart u ρ (realFourSpaceToComplexPair x))) v, v⟫ := by
    simp only [adjointConj, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [real_inner_smul_left, real_inner_smul_right]; ring
  rw [e]
  have := h v
  have h2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  nlinarith

end MonopoleEquations.RescaledHolomorphicChart
