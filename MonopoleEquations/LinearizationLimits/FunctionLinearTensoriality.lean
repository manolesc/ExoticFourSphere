import MonopoleEquations.LinearizationLimits.FunctionLinearMapIsPointwise
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FunctionLinearTensoriality

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem isSmooth_pointwiseMapOfSections (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) {Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections} (hQ : IsFunctionLinear Q)
    (S : Fin 𝒜.numCharts → RealFourSpace → W → 𝒜.LocalFamily W) (hS : ∀ a x w, S a x w ∈ κ.smoothSections)
    (hSe : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ∀ᶠ y in 𝓝 x, S a x w a y = w) : 𝒜.IsSmooth (pointwiseMapOfSections Q S hS) := by
  intro a x0 hx0
  set e := stdOrthonormalBasis ℝ W with he
  have hUo := (hA 𝒜).isOpen_chartTarget a
  let σ : Fin _ → κ.smoothSections := fun i => ⟨S a x0 (e i), hS a x0 _⟩
  let G : RealFourSpace → W →L[ℝ] W := fun y => ∑ i, (innerSL ℝ (e i)).smulRight ((Q (σ i)).1 a y)
  have hG : ContDiffOn ℝ ∞ G (𝒜.chartTarget a) := by
    refine ContDiffOn.sum fun i _ => contDiffOn_const.smulRight ?_
    exact (mem_smoothSections_iff.1 (Q (σ i)).2).1.1 a
  have hEq : pointwiseMapOfSections Q S hS a =ᶠ[𝓝 x0] G := by
    filter_upwards [hUo.mem_nhds hx0, eventually_all.2 fun i => hSe a x0 hx0 (e i)] with y hyU hyS
    ext w
    have h1 : ∀ i, pointwiseMapOfSections Q S hS a y (e i) = (Q (σ i)).1 a y := fun i => by
      rw [apply_eq_pointwiseMapOfSections hA hE hQ S hS hSe (σ i) a hyU]
      show _ = pointwiseMapOfSections Q S hS a y (S a x0 (e i) a y)
      rw [hyS i]
    conv_lhs => rw [← e.sum_repr' w]
    simp only [map_sum, map_smul, h1, G, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  exact ((hG.contDiffAt (hUo.mem_nhds hx0)).congr_of_eventuallyEq hEq).contDiffWithinAt

theorem pointwiseMapOfSections_comp_cocycle_comm (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) {Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections} (hQ : IsFunctionLinear Q)
    (S : Fin 𝒜.numCharts → RealFourSpace → W → 𝒜.LocalFamily W) (hS : ∀ a x w, S a x w ∈ κ.smoothSections)
    (hSe : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ∀ᶠ y in 𝓝 x, S a x w a y = w) (a b : Fin 𝒜.numCharts) {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) :
    pointwiseMapOfSections Q S hS a x ∘L κ a b x = κ a b x ∘L pointwiseMapOfSections Q S hS b (𝒜.transition a b x) := by
  have hxa : x ∈ 𝒜.chartTarget a := (hA 𝒜).overlap_subset a b hx
  have hyb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (hA 𝒜).overlap_subset b a ((hA 𝒜).transition_mem_overlap a b x hx)
  ext w
  let σ : κ.smoothSections := ⟨S b (𝒜.transition a b x) w, hS _ _ _⟩
  have hσb : σ.1 b (𝒜.transition a b x) = w := (hSe b _ hyb w).self_of_nhds
  have hσa : σ.1 a x = κ a b x w := by
    rw [(mem_smoothSections_iff.1 σ.2).1.2 a b x hx, hσb]
  have h1 := apply_eq_pointwiseMapOfSections hA hE hQ S hS hSe σ a hxa
  have h2 := apply_eq_pointwiseMapOfSections hA hE hQ S hS hSe σ b hyb
  have h3 := (mem_smoothSections_iff.1 (Q σ).2).1.2 a b x hx
  rw [hσa] at h1
  rw [hσb] at h2
  simp only [ContinuousLinearMap.comp_apply]
  rw [← h1, h3, h2]

end FunctionLinearTensoriality

open FunctionLinearTensoriality in
theorem functionLinearEndomorphismIsBundleMap_holds [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] : FunctionLinearEndomorphismIsBundleMap := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ
  have hA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have hE : ExtensionByZeroProperties := @Fact.out ExtensionByZeroProperties _
  refine ⟨fun a x hx => ⟨fun w => exists_mem_smoothSections_eventually_eq hA hE hκ a hx w, fun L => exists_contMDiff_localize_eventually_eq_linear hA hE a hx L⟩,
    fun f hf u hu => localize_smul_mem_smoothSections hA hf hu, fun Q hQ => ?_⟩
  have hex : ∀ a x w, ∃ u, u ∈ κ.smoothSections ∧ (x ∈ 𝒜.chartTarget a → ∀ᶠ y in 𝓝 x, u a y = w) := fun a x w => by
    by_cases hx : x ∈ 𝒜.chartTarget a
    · obtain ⟨u, hu, h⟩ := exists_mem_smoothSections_eventually_eq hA hE hκ a hx w
      exact ⟨u, hu, fun _ => h⟩
    · exact ⟨0, κ.smoothSections.zero_mem, fun h => absurd h hx⟩
  choose S hS hSe using hex
  exact ⟨pointwiseMapOfSections Q S hS, isSmooth_pointwiseMapOfSections hA hE hQ S hS (fun a x hx w => hSe a x w hx),
    fun u a x hx => apply_eq_pointwiseMapOfSections hA hE hQ S hS (fun a x hx w => hSe a x w hx) u a hx,
    fun a b x hx => pointwiseMapOfSections_comp_cocycle_comm hA hE hQ S hS (fun a x hx w => hSe a x w hx) a b hx⟩

instance instFactFunctionLinearEndomorphismIsBundleMap [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] : Fact FunctionLinearEndomorphismIsBundleMap :=
  ⟨functionLinearEndomorphismIsBundleMap_holds⟩

end MonopoleEquations
