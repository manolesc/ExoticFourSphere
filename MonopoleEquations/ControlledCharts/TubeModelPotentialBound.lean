import MonopoleEquations.ControlledCharts.PullbackPotentialUniformBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions]
  [Fact ProfileFunctionProperties]

theorem exists_scale_tubeModelPotential_bound (c : ConstantChoice) (hc : AdmissibleConstants c) : ∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, w ≠ 0 ∧ w ≠ 1) →
    ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ 1 ∧ (∀ w ∈ cthickening (4 * β₀) K, w ≠ 0 ∧ w ≠ 1) ∧ ∀ β, 0 < β → β ≤ β₀ →
    ∃ S C t₀ : ℝ, 1 ≤ C ∧ 0 < t₀ ∧ ∀ (D : TubeFace) (t : ℝ) (p : ComplexTwoSpace), 0 ≤ t → t ≤ t₀ → p ∈ c.deepLocus D → p.2 ∈ K →
      S ≤ tubeLogWeight c.initialDepth D p → tubeChart c.parameters D p ∈ c.potentialDomain t →
      let Φ := scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β
      IsSmoothWithDerivBound 18 (ball 0 2) (volumeFormPullback (c.tubeModelPotential t D) Φ ∘ realFourSpaceToComplexPair) C ∧
      IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x))) - Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) C ∧
      (∀ j, IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (Φ (realFourSpaceToComplexPair x)).2)) C) ∧
      ∀ x ∈ ball (0 : RealFourSpace) 2, (∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.tubeModelPotential t D) Φ ∘ realFourSpaceToComplexPair) x v, v⟫) ∧
        Φ (realFourSpaceToComplexPair x) ∈ c.deepLocus D ∧ tubeChart c.parameters D (Φ (realFourSpaceToComplexPair x)) ∈ c.enlargedRegion t ∧ c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x)) ∧
        ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (Φ (realFourSpaceToComplexPair x)))) x‖ ≤ 1 / (2 * 10 ^ 5) ∧
        ∀ j, ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (Φ (realFourSpaceToComplexPair x)).2)) x‖ ≤ 1 / (2 * 10 ^ 5) := by
  intro K hK hK0
  set U : Set ℂ := {0}ᶜ ∩ {1}ᶜ with hUdef
  have hU : IsOpen U := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hmem : ∀ w, w ∈ U ↔ w ≠ 0 ∧ w ≠ 1 := fun w => by simp [hUdef]
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU fun w hw => (hmem w).2 (hK0 w hw)
  set K1 := cthickening δ K
  have hK1 : IsCompact K1 := hK.cthickening
  have hK1U : ∀ w ∈ K1, w ≠ 0 ∧ w ≠ 1 := fun w hw => (hmem w).1 (hδU hw)
  obtain ⟨Mlb, hM0, hM⟩ := exists_abs_le_of_isCompact_of_continuousAt (κ := TubeFace × Fin 3) K1 hK1
    (fun dj w => ‖fderiv ℝ (c.neighbourDepth dj.1 dj.2) w‖) fun dj w hw =>
      (((hc.isSmoothNear_rampedDepthCorrection dj.1 c.initialDepth hc.one_le_initialDepth w (hK1U w hw).1 (hK1U w hw).2).2 dj.2).self_of_nhds.continuousAt_fderiv
        (by simp)).norm
  have hMlb : ∀ d j, ∀ w ∈ K1, ‖fderiv ℝ (c.neighbourDepth d j) w‖ ≤ Mlb := fun d j w hw => by
    have := hM (d, j) w hw; rwa [abs_norm] at this
  have hA := hc.one_le_lengthOffset
  set β₀ := min (min 1 (δ / 4)) (c.lengthOffset / (2 * 10 ^ 5 * (Mlb + 1))) with hβ₀def
  have hβ₀ : 0 < β₀ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hβ₀1 : β₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ₀δ : β₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨β₀, hβ₀, hβ₀1, fun w hw => hK1U w (cthickening_mono (by linarith) K hw), fun β hβ hββ₀ => ?_⟩
  have hmaps : ∀ w0 ∈ K, ∀ x ∈ ball (0 : RealFourSpace) 2, w0 + β * (realFourSpaceToComplexPair x).2 ∈ K1 := fun w0 hw0 x hx => by
    refine mem_cthickening_of_dist_le _ w0 δ K hw0 ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
    have h1 := norm_snd_realFourSpaceToComplexPair_le x; have h2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx
    have : β * ‖(realFourSpaceToComplexPair x).2‖ ≤ β * 2 := mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  exact exists_uniform_bounds_pullbackPotential c hc K K1 hK hK1 hK1U β hβ (hββ₀.trans hβ₀1) hmaps Mlb hMlb
    (mul_div_le_one_div_of_le β β₀ Mlb c.lengthOffset hA hM0 hβ hββ₀ (min_le_right _ _))

end

theorem eventually_admissibleConstants [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PotentialsSmooth] [Fact BasePotentialStrictlySubharmonic] : ∀ᶠ c in constantChoiceFilter, AdmissibleConstants c := by
  have hs1 : ∀ᶠ c in constantChoiceFilter, 1 ≤ c.initialDepth := by
    rw [eventually_constantChoiceFilter_iff]
    refine Filter.Eventually.of_forall fun k => ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s1 hs1
    exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
      Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ =>
        Filter.Eventually.of_forall fun _ => hs1
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), (Fact.out : PotentialsSmooth), (Fact.out : BasePotentialStrictlySubharmonic), hs1]
    with c hD hL hP hB h1
  obtain ⟨hpk, -, hA, hr0, hr1, -, -, -, -, hF⟩ := hD
  exact ⟨hA, hr0, hr1, h1, hpk, fun D => (hF D).1, fun D p a b d e => ((hF D).2.1 p a b d e).1,
    fun D => (hL D).2.1, hP.2.2.1, hB⟩

end MonopoleEquations.ScaledChartPotentialBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ScaledChartPotentialBounds

theorem tubeModelPotentialBound_holds [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp]
    [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PotentialsSmooth] [Fact BasePotentialStrictlySubharmonic] : TubeModelPotentialBound := by
  filter_upwards [eventually_admissibleConstants] with c hc
  exact exists_scale_tubeModelPotential_bound c hc

instance instFactTubeModelPotentialBound
    [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp]
    [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PotentialsSmooth] [Fact BasePotentialStrictlySubharmonic] : Fact TubeModelPotentialBound :=
  ⟨tubeModelPotentialBound_holds⟩

end MonopoleEquations.BubbleGluing
