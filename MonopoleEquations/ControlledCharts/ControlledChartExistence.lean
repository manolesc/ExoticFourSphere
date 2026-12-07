import MonopoleEquations.ControlledCharts.ControlledChartBoundedDepth
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem exists_controlledChart_boundedDepth [Fact PotentialZeroPosDef] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact FaceSymmetryProperties] [Fact OrthogonalComplexStructureFacts]
    [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] : ExistsControlledChartBoundedDepth := by
  have hMp : IsOpen genericLocus := (@Fact.out FaceSymmetryProperties _).isOpen_genericLocus_and_potentials_smooth.1
  filter_upwards [@Fact.out PotentialZeroPosDef _, @Fact.out PotentialsSmooth _, @Fact.out TubeDepthProperties _, @Fact.out DepthFunctionProperties _]
    with c h0 hP hL hD
  intro S
  exact RescaledHolomorphicChart.exists_isControlledHolomorphicChart_of_depth_le c hMp hD.2.2.1 (fun D u hu => ⟨((hL D).1 u hu).1, ((hL D).1 u hu).2.1⟩)
    (hL .vertical).2.2 (fun t ht u hu => (hP.2.1 t ht).2.2.2 u hu) h0 S

instance instFactExistsControlledChartBoundedDepth
    [Fact PotentialZeroPosDef] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] [Fact FaceSymmetryProperties] [Fact OrthogonalComplexStructureFacts]
    [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] : Fact ExistsControlledChartBoundedDepth := ⟨exists_controlledChart_boundedDepth⟩

theorem isControlledHolomorphicChart_mono {c : ConstantChoice} {L : ℝ} {u : ComplexTwoSpace} {Φ : ComplexTwoSpace → ComplexTwoSpace} {C ε C' ε' : ℝ} (h : IsControlledHolomorphicChart c L u Φ C ε)
    (hC : 1 ≤ C) (hCle : C ≤ C') (hε : ε ≤ ε') (hP : 0 ≤ ∏ D, (c.lengthOffset + c.depth D u)) :
    IsControlledHolomorphicChart c L u Φ C' ε' := by
  have hinv : C'⁻¹ ≤ C⁻¹ := inv_anti₀ (by linarith) hCle
  obtain ⟨n, hn, hnC⟩ := h.multiplicity_bounded
  refine ⟨h.map_zero, h.analyticAt_complexDerivDet_ne_zero, fun x hx => ⟨(h.pullbackPotential_deriv_bounded x hx).1, fun j hj => ((h.pullbackPotential_deriv_bounded x hx).2 j hj).trans hCle⟩,
    fun x hx v => le_trans (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) (h.complexSecondDeriv_coercive x hx v),
    fun D x hx => ⟨(h.depth_deriv_bounded D x hx).1, (h.depth_deriv_bounded D x hx).2.1, fun j hj => ((h.depth_deriv_bounded D x hx).2.2 j hj).trans hCle⟩,
    ⟨n, hn, hnC.trans (mul_le_mul_of_nonneg_right hCle hP)⟩, fun x hx => ?_⟩
  obtain ⟨a, b, d, e⟩ := h.data_close_to_pullbackPotential x hx
  exact ⟨a, b, d, fun j hj => ⟨(e j hj).1.trans hε, (e j hj).2.1.trans hε, (e j hj).2.2.trans hε⟩⟩

theorem exists_chart_everywhere [Fact ExistsControlledChartBoundedDepth] [Fact ExistsControlledChartDeepFace] [Fact ExistsChartDeepInTwoFaces] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] : ExistsChartEverywhere := by
  filter_upwards [@Fact.out ExistsControlledChartBoundedDepth _, @Fact.out ExistsControlledChartDeepFace _, @Fact.out ExistsChartDeepInTwoFaces _, @Fact.out TubeDepthProperties _,
    @Fact.out DepthFunctionProperties _] with c h0 h1 h2 hL hD
  obtain ⟨S2, C2, hC2, hc2⟩ := h2
  obtain ⟨S', C1, hC1, hc1⟩ := h1 S2
  obtain ⟨C0, hC0, hc0⟩ := h0 (max S' S2)
  set C := max C0 (max C1 C2) with hC
  refine ⟨C, le_max_of_le_left hC0, ?_⟩
  filter_upwards [hc0, hc1, hc2] with L hL0 hL1 hL2
  intro u hu
  have huM : u ∈ genericLocus := hu.1
  have hA : 1 ≤ c.lengthOffset := hD.2.2.1
  have hP : 0 ≤ ∏ D, (c.lengthOffset + c.depth D u) :=
    Finset.prod_nonneg fun D _ => by linarith [((hL D).1 u huM).2.1]
  have hE : 0 ≤ C * Real.exp (-(errorZoneDepth L / 4)) := by
    have : 0 ≤ C := le_trans zero_le_one (le_max_of_le_left hC0)
    positivity
  by_cases hall : ∀ D, c.depth D u ≤ max S' S2
  · obtain ⟨Φ, hΦ⟩ := hL0 u huM hall
    exact ⟨Φ, isControlledHolomorphicChart_mono hΦ hC0 (le_max_left _ _) hE hP⟩
  · simp only [not_forall, not_le] at hall
    obtain ⟨D, hD'⟩ := hall
    by_cases hnb : ∀ j, c.depth (neighborFace D j) u ≤ S2
    · obtain ⟨Φ, hΦ⟩ := hL1 D u hu (lt_of_le_of_lt (le_max_left _ _) hD') hnb
      refine ⟨Φ, isControlledHolomorphicChart_mono hΦ hC1 (le_max_of_le_right (le_max_left _ _)) ?_ hP⟩
      exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (Real.exp_pos _).le
    · simp only [not_forall, not_le] at hnb
      obtain ⟨j, hj⟩ := hnb
      obtain ⟨Φ, hΦ⟩ := hL2 D j u hu (lt_of_le_of_lt (le_max_right _ _) hD') hj
      exact ⟨Φ, isControlledHolomorphicChart_mono hΦ hC2 (le_max_of_le_right (le_max_right _ _)) hE hP⟩

instance instFactExistsChartEverywhere
    [Fact ExistsControlledChartBoundedDepth] [Fact ExistsControlledChartDeepFace] [Fact ExistsChartDeepInTwoFaces] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] : Fact ExistsChartEverywhere :=
  ⟨exists_chart_everywhere⟩

end MonopoleEquations.BubbleGluing
