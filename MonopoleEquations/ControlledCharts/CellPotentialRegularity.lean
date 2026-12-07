import MonopoleEquations.ControlledCharts.MonomialChartDeckTranslation
import MonopoleEquations.ControlledCharts.ExpAnnulusVolumeBound
import MonopoleEquations.ControlledCharts.CellPotentialPositiveDefinite
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

theorem continuous_realFourSpaceToComplexPair [hLO : Fact OrthogonalComplexStructureFacts] : Continuous realFourSpaceToComplexPair := by
  obtain ⟨Le, -, hLs⟩ := hLO.out.exists_continuousLinearEquiv_complexPair
  rw [← hLs]; exact Le.symm.continuous

theorem complexSecondDeriv_mem_posDefOperators [hLev : Fact ComplexSecondDerivCalculus] {u : RealFourSpace → ℝ} {x : RealFourSpace} {C : ℝ} (hC : 0 < C) (hs : IsSmoothNear u x)
    (h : ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv u x v, v⟫) : complexSecondDeriv u x ∈ posDefOperators := by
  refine ⟨(hLev.out.complexSecondDeriv_selfAdjoint_complexLinear hs).1, fun v hv => ?_⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : 0 < C⁻¹ * ‖v‖ ^ 2 := by positivity
  exact this.trans_le (h v)

set_option maxHeartbeats 1000000 in
theorem isQuasiChart_cellPotential [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties]
    [Fact CarriesFrameFunctionProperties] [Fact MultiplicityCalculus] [hPS : Fact PotentialFrameConnectionForm] [hKP : Fact PotentialFrameParallelComplexStructure] [hKL : Fact CurvatureConditionIsLocal]
    (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hr : 0 < c.radius) (hr' : c.radius ≤ 1 / 10 ^ 6) (hL1 : 1 ≤ g.depth) (hLA : c.lengthOffset ≤ g.depth)
    (C1 C : ℝ) (hC1p : 1 ≤ C1) (hfam : ∀ t l₁ l₂, AdmissibleToricParams c.lengthOffset t l₁ l₂ →
      (∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (toricPotential c.lengthOffset c.radius t l₁ l₂) x ∧
        ∀ v, C1⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (toricPotential c.lengthOffset c.radius t l₁ l₂) x v, v⟫) ∧
      FrameBoundedOn (potentialFrame (toricPotential c.lengthOffset c.radius t l₁ l₂)) (ball 0 1) 12 C1 ∧
      IteratedFDerivBoundedOn (fun y => Real.log ((potentialFrame (toricPotential c.lengthOffset c.radius t l₁ l₂)).volumeDensity y) - toricPotential c.lengthOffset c.radius t l₁ l₂ y -
        2 * Real.log (c.radius ^ 2 / 2)) (ball 0 1) 12 C1)
    (hC1 : C1 ≤ C) (h9 : 9 ≤ C) (κ : ComplexTwoSpace) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0) (hka : g.scaledLogNormRadius κ ≤ 35) :
    IsQuasiChart (realFourSpaceToComplexPair ⁻¹' g.endDomain) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair)) (fun _ : Empty => 0) True (complexPairToRealFourSpace κ) C 0
      (C * g.depth ^ 2) := by
  have hLpos : 0 < g.depth := by linarith
  obtain ⟨b1, b2⟩ := abs_logNorm_le_of_scaledLogNormRadius_le g hLpos κ 35 hka
  have b1' : |logNorm κ.1| ≤ g.depth / 25 := by linarith
  have b2' : |logNorm κ.2| ≤ g.depth / 25 := by linarith
  have hadm := admissibleToricParams_cellDepths c g hA hLpos κ b1' b2'
  obtain ⟨p0, p1⟩ := add_pos_of_admissibleToricParams _ _ _ _ hA hadm
  obtain ⟨hpt, hFB, hFun⟩ := hfam _ _ _ hadm
  have c0le : cellDepths g κ 0 ≤ g.depth := by rw [cellDepths_zero]; linarith [(abs_le.mp b2').1]
  have c1le : cellDepths g κ 1 ≤ g.depth := by rw [cellDepths_one]; linarith [(abs_le.mp b2').2, (abs_le.mp b1').1]
  set a := c.radius * (c.lengthOffset + cellDepths g κ 0) with ha_def
  set b := c.radius * (c.lengthOffset + cellDepths g κ 1) with hb_def
  have ha : 0 < a := mul_pos hr p0
  have hb : 0 < b := mul_pos hr p1
  have ha' : a ≤ g.depth / 1000 := by
    rw [ha_def]; have : c.lengthOffset + cellDepths g κ 0 ≤ 2 * g.depth := by linarith
    nlinarith
  have hb' : b ≤ g.depth / 1000 := by
    rw [hb_def]; have : c.lengthOffset + cellDepths g κ 1 ≤ 2 * g.depth := by linarith
    nlinarith
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have maps : ∀ x ∈ ball (0 : RealFourSpace) 1, monomialChart a b κ (realFourSpaceToComplexPair x) ∈ g.endDomain := by
    intro x hx
    have x0 := abs_le.mp (abs_apply_lt_one_of_mem_ball x hx 0).le
    have x2 := abs_le.mp (abs_apply_lt_one_of_mem_ball x hx 2).le
    refine ⟨monomialChart_fst_ne_zero a b κ h1 _, monomialChart_snd_ne_zero a b κ h2 _, scaledLogNormRadius_lt_of_abs_logNorm_lt g hLpos _ ?_ ?_⟩
    · rw [logNorm_monomialChart_fst a b κ h1 x, abs_lt]
      constructor <;> nlinarith
    · rw [logNorm_monomialChart_snd a b κ h2 x, abs_lt]
      constructor <;> nlinarith
  have hfun : volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair =
      fun y => toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) y + 2 * Real.log (c.radius ^ 2 / 2) := by
    funext y; exact pullbackPotential_cellPotential_monomialChart_eq c g hr κ h1 h2 p0 p1 y
  have hcar : ∀ x ∈ ball (0 : RealFourSpace) 1, CarriesFrameFunctionAt (potentialFrame (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair)) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair))
      (potentialLogVolume (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair)) (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap (monomialChart a b κ)) 1 x := by
    intro x hx
    have := carriesFrameFunctionAt_monomialChart c g hA hr hr' hLpos a b ha hb κ h1 h2 (realFourSpaceToComplexPair x) (maps x hx)
    rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
  have hC1pos : 0 < C1 := by linarith
  have hfeq : ∀ x ∈ ball (0 : RealFourSpace) 1, (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (monomialChart a b κ)) =ᶠ[𝓝 x]
      fun y => Real.log ((potentialFrame (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair)).volumeDensity y) - (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair) y + 0 := by
    intro x hx
    filter_upwards [(hcar x hx).2] with y hy
    rw [Function.comp_apply, ← hy.2.2, add_zero]; rfl
  have hKL' : CurvatureConditionIsLocal := hKL.out
  unfold CurvatureConditionIsLocal at hKL'
  refine ⟨realMapOfComplexPairMap (monomialChart a b κ), potentialFrame (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_zero, monomialChart_zero]
  · exact fun x hx => (hcar x hx).1.self_of_nhds.contDiffWithinAt
  · intro x hx
    show realFourSpaceToComplexPair (realMapOfComplexPairMap (monomialChart a b κ) x) ∈ g.endDomain
    rw [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact maps x hx
  · rw [hfun, potentialFrame_add_const]
    exact (hPS.out _ (ball 0 1) isOpen_ball (fun x hx => (hpt x hx).1.self_of_nhds.contDiffWithinAt)
      (fun x hx => complexSecondDeriv_mem_posDefOperators hC1pos (hpt x hx).1 (hpt x hx).2)).1
  · exact fun x hx => (hcar x hx).2.self_of_nhds.1
  · rw [hfun, potentialFrame_add_const]; exact frameBoundedOn_mono hFB hC1
  · intro x hx j hj
    have heq : (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap (monomialChart a b κ)) =ᶠ[𝓝 x]
        fun y => Real.log ((potentialFrame (toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1))).volumeDensity y) -
          toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1) y - 2 * Real.log (c.radius ^ 2 / 2) := by
      filter_upwards [hfeq x hx] with y hy
      rw [hy, hfun, potentialFrame_add_const]; ring
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq j).self_of_nhds]
    exact iteratedFDerivBoundedOn_mono hFun hC1 x hx j hj
  · have hs0 : IsSmoothNear (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair) 0 := by
      rw [hfun]
      exact (hpt 0 (mem_ball_self one_pos)).1.mono (fun y hy =>
        ContDiffAt.add (f := toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g κ 0) (cellDepths g κ 1)) hy contDiffAt_const)
    have hp0 : complexSecondDeriv (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair) 0 ∈ posDefOperators := by
      rw [hfun, complexSecondDeriv_add_const]
      exact complexSecondDeriv_mem_posDefOperators hC1pos (hpt 0 (mem_ball_self one_pos)).1 (hpt 0 (mem_ball_self one_pos)).2
    have hK := hKP.out (volumeFormPullback (cellPotential c g) (monomialChart a b κ) ∘ realFourSpaceToComplexPair) 0 0 hs0 hp0
    exact (hKL' 0 EventuallyEq.rfl (hfeq 0 (mem_ball_self one_pos))).2 hK
  · obtain ⟨N, hN, hNb⟩ := exists_multiplicityLe_monomialChart a b ha hb κ h1 h2
    refine ⟨N, hN, hNb.trans ?_⟩
    have hpi := Real.pi_gt_three
    have q1 : a / π ≤ g.depth := by
      rw [div_le_iff₀ Real.pi_pos]; nlinarith
    have q2 : (a + b) / (2 * π) ≤ g.depth := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have q3 : 0 ≤ a / π := by positivity
    have q4 : 0 ≤ (a + b) / (2 * π) := by positivity
    calc (2 * (a / π) + 1) * (2 * ((a + b) / (2 * π)) + 1) ≤ (2 * g.depth + 1) * (2 * g.depth + 1) := by
          apply mul_le_mul <;> linarith
      _ ≤ 9 * g.depth ^ 2 := by nlinarith
      _ ≤ C * g.depth ^ 2 := by nlinarith [sq_nonneg g.depth]
  · intro e; cases e

theorem potentialLogVolume_cellPotential_le [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties]
    [Fact CarriesFrameFunctionProperties] (c : ConstantChoice) (g : GluingData) (hA : 1 ≤ c.lengthOffset) (hr : 0 < c.radius) (hr' : c.radius ≤ 1 / 10 ^ 6) (hL : 0 < g.depth)
    (C1 : ℝ) (hfam : ∀ t l₁ l₂, AdmissibleToricParams c.lengthOffset t l₁ l₂ →
      (∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (toricPotential c.lengthOffset c.radius t l₁ l₂) x ∧
        ∀ v, C1⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (toricPotential c.lengthOffset c.radius t l₁ l₂) x v, v⟫) ∧
      FrameBoundedOn (potentialFrame (toricPotential c.lengthOffset c.radius t l₁ l₂)) (ball 0 1) 12 C1 ∧
      IteratedFDerivBoundedOn (fun y => Real.log ((potentialFrame (toricPotential c.lengthOffset c.radius t l₁ l₂)).volumeDensity y) - toricPotential c.lengthOffset c.radius t l₁ l₂ y -
        2 * Real.log (c.radius ^ 2 / 2)) (ball 0 1) 12 C1) :
    ∀ x ∈ realFourSpaceToComplexPair ⁻¹' g.endDomain, potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair) x ≤ C1 := by
  intro x hx
  have hκ : realFourSpaceToComplexPair x ∈ g.endDomain := hx
  obtain ⟨b1, b2⟩ := abs_logNorm_lt_of_mem_endDomain g hL _ hκ
  have hadm := admissibleToricParams_cellDepths c g hA hL _ b1.le b2.le
  obtain ⟨p0, p1⟩ := add_pos_of_admissibleToricParams _ _ _ _ hA hadm
  obtain ⟨-, -, hFun⟩ := hfam _ _ _ hadm
  have ha : 0 < c.radius * (c.lengthOffset + cellDepths g (realFourSpaceToComplexPair x) 0) := mul_pos hr p0
  have hb : 0 < c.radius * (c.lengthOffset + cellDepths g (realFourSpaceToComplexPair x) 1) := mul_pos hr p1
  have hcar := carriesFrameFunctionAt_monomialChart c g hA hr hr' hL _ _ ha hb (realFourSpaceToComplexPair x) hκ.1 hκ.2.1 0 (by rw [monomialChart_zero]; exact hκ)
  have e := hcar.2.self_of_nhds.2.2
  have hfun : volumeFormPullback (cellPotential c g) (monomialChart (c.radius * (c.lengthOffset + cellDepths g (realFourSpaceToComplexPair x) 0)) (c.radius * (c.lengthOffset + cellDepths g (realFourSpaceToComplexPair x) 1)) (realFourSpaceToComplexPair x)) ∘ realFourSpaceToComplexPair =
      fun y => toricPotential c.lengthOffset c.radius (scaleParameter c g.depth) (cellDepths g (realFourSpaceToComplexPair x) 0) (cellDepths g (realFourSpaceToComplexPair x) 1) y + 2 * Real.log (c.radius ^ 2 / 2) := by
    funext y; exact pullbackPotential_cellPotential_monomialChart_eq c g hr (realFourSpaceToComplexPair x) hκ.1 hκ.2.1 p0 p1 y
  rw [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, monomialChart_zero, complexPairToRealFourSpace_realFourSpaceToComplexPair] at e
  rw [← e, hfun, complexPairToRealFourSpace_zero]
  have hb0 := hFun 0 (mem_ball_self one_pos) 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb0
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hb0)
  simp only [potentialLogVolume, potentialFrame_add_const]
  ring

end CellToricPotential

namespace BubbleGluing
open CellToricPotential

theorem cellPotentialRegularity_holds [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties]
    [Fact CarriesFrameFunctionProperties] [Fact MultiplicityCalculus] [hPS : Fact PotentialFrameConnectionForm] [Fact PotentialFrameParallelComplexStructure] [Fact CurvatureConditionIsLocal] [Fact LIntegralProductFormulas] [Fact OrthogonalComplexStructureFacts]
    [hDB : Fact DepthFunctionProperties] : CellPotentialRegularity := by
  unfold CellPotentialRegularity
  filter_upwards [hDB.out] with c hc
  obtain ⟨-, -, hA, hr, hr', -⟩ := hc
  obtain ⟨C1, hC1, hfam⟩ := exists_uniform_bounds_potentialFrame_toricPotential c.lengthOffset c.radius (2 * Real.log (c.radius ^ 2 / 2)) hA hr hr'
  obtain ⟨Kb, hvol⟩ := exists_lintegral_volumeDensity_endDomain_le c hA
  refine ⟨max (max C1 9) (Real.exp (C1 + Kb) * 4), le_trans (by norm_num) (le_max_of_le_left (le_max_right _ _)),
    ?_⟩
  filter_upwards [eventually_ge_atTop (max c.lengthOffset 1)] with L hL g _ hgL
  subst hgL
  have hL1 : 1 ≤ g.depth := le_trans (le_max_right _ _) hL
  have hLA : c.lengthOffset ≤ g.depth := le_trans (le_max_left _ _) hL
  have hLpos : 0 < g.depth := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hPS.out (cellPotential c g ∘ realFourSpaceToComplexPair) (realFourSpaceToComplexPair ⁻¹' g.endDomain) ((isOpen_endDomain g hLpos).preimage continuous_realFourSpaceToComplexPair)
      (fun x hx => (contDiffAt_comp_realFourSpaceToComplexPair (contDiffAt_cellPotential_of_mem_endDomain c g hA hLpos _ hx)).contDiffWithinAt) (fun x hx => ?_)).1
    have := complexSecondDeriv_cellPotential_mem_posDef_of_mem_endDomain c g hA hr hr' hLpos _ hx
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
    exact this.1
  · intro κ hκ
    exact ⟨isSmoothNear_cellPotential_of_mem_endDomain c g hA hLpos κ hκ, complexSecondDeriv_cellPotential_mem_posDef_of_mem_endDomain c g hA hr hr' hLpos κ hκ⟩
  · intro κ h1 h2 hka
    exact isQuasiChart_cellPotential c g hA hr hr' hL1 hLA C1 _ hC1 hfam (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_left (le_max_right _ _)) κ h1 h2 hka
  · exact (hvol g C1 hL1 (potentialLogVolume_cellPotential_le c g hA hr hr' hLpos C1 hfam)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

instance instFactCellPotentialEstimate
    [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact FrameBoundsOfUniformBounds] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties]
    [Fact CarriesFrameFunctionProperties] [Fact MultiplicityCalculus] [Fact PotentialFrameConnectionForm] [Fact PotentialFrameParallelComplexStructure] [Fact CurvatureConditionIsLocal] [Fact LIntegralProductFormulas] [Fact OrthogonalComplexStructureFacts]
    [Fact DepthFunctionProperties] : Fact CellPotentialRegularity := ⟨cellPotentialRegularity_holds⟩

end BubbleGluing
end MonopoleEquations
