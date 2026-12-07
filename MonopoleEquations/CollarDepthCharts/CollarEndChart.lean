import MonopoleEquations.CollarDepthCharts.CollarGeometryDefinitions
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def truncatedSlab (N : ℝ) : Set RealFourSpace := {x | |x 0| < N ∧ -(TubeModelGeometry.invTubeRadius / 2) < x 2 ∧ x 2 < N}

structure CollarEndChart {c : ConstantChoice} {g : GluingData} {X : ExtendedCollar g} {C₀ C R η : ℝ} (G : CollarGeometry c g X C₀ C R η) (θ : ℝ) where
  outerRadius : ℝ
  innerRadius : ℝ
  levelProfile : ℝ → ℝ
  chart : RealFourSpace → RealFourSpace
  radii_large : θ⁻¹ + 20 ≤ innerRadius ∧ innerRadius + 10 ≤ outerRadius
  prong_params_small : G.prongLength 1 ≤ θ ∧ G.prongEpsilon 1 ≤ θ ∧ G.prongLength 1 * G.prongEpsilon 1 ≤ θ * G.weight 1 ∧ G.volumeBound 1 ≤ C * (G.prongLength 1 * G.prongEpsilon 1)
  levelProfile_monotone : Monotone levelProfile
  levelProfile_values : levelProfile (θ⁻¹ + 15) = G.prongLevel ∧ levelProfile 0 = G.prongLevel ∧ 0 ≤ levelProfile innerRadius ∧ levelProfile (innerRadius + 2) ≤ 2
  chart_eq_collarChart : ∀ y ∈ prongChartDomain, chart y = X.collarChart y
  isDeckRelated_chart_angleShift : ∀ y ∈ truncatedSlab outerRadius, ∀ a b : ℤ, IsDeckRelated g (chart y) (chart (TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y))
  isDeckOrFoldRelated_chart_negPlaneInvolution : ∀ y ∈ truncatedSlab outerRadius, TubeModelGeometry.negPlaneInvolution y ∈ truncatedSlab outerRadius → IsDeckOrFoldRelated g (chart y) (chart (TubeModelGeometry.negPlaneInvolution y))
  eq_angleShift_of_isDeckOrFoldRelated : ∀ y ∈ truncatedSlab outerRadius, ∀ y' ∈ truncatedSlab outerRadius, IsDeckOrFoldRelated g (chart y) (chart y') → ∃ a b : ℤ,
    y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y)
  carriesFrameFunctionAt_of_three_lt : ∀ y ∈ truncatedSlab outerRadius, 3 < evenCoordsNorm y → chart y ∈ G.chartDomain ∧ ∃ sg,
    CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (G.prongLength 1) (G.prongEpsilon 1)) (G.frame 1) (fun _ => G.prongPotential 1) (G.potential 1) chart sg y ∧
      G.levelFunction 1 (chart y) = levelProfile (evenCoordsNorm y) ∧ G.cutoff 1 (chart y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)
  exists_preimage_of_levelFunction_le : R + 1 < G.modelChartLevel 1 ∧ ∀ x ∈ G.chartDomain, G.levelFunction 1 x ≤ R + 1 → ∃ y ∈ truncatedSlab outerRadius, evenCoordsNorm y ≤ outerRadius - 5 ∧ IsDeckOrFoldRelated g (chart y) x

def ExistsCollarWithEndChart : Prop := ∀ᶠ c in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ C₀ R η θ : ℝ, 0 ≤ R → 0 < η → 0 < θ → ∀ᶠ L in atTop,
  ∃ g : GluingData, g.params = c.parameters ∧ g.depth = L ∧ ∃ (X : ExtendedCollar g) (G : CollarGeometry c g X C₀ C R η), Nonempty (CollarEndChart G θ)

end MonopoleEquations.BubbleGluing
