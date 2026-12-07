import MonopoleEquations.BubbleTreeModels.NondescendantSeparation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeSeparation
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem eventually_rescalingMap_ne_of_ne [Fact LeftRightMulIsDoubleCover] (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) (R : ℝ)
    {v w : Fin T.numVertices} (hvw : v ≠ w) (hv : T.basePoint v ∈ (𝒜.chart a).source) (hw : T.basePoint w ∈ (𝒜.chart a).source) :
    ∀ᶠ n in l, ∀ μ : ℝ, ∀ Y ∈ closedBall (0 : RealFourSpace) R, ∀ Y' ∈ closedBall (0 : RealFourSpace) R,
      μ / lam v n ∈ Icc R⁻¹ R → μ / lam w n ∈ Icc R⁻¹ R → 0 < R →
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y ≠
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y' := by
  by_cases hpt : T.basePoint v = T.basePoint w
  · by_cases b1 : T.DescendsFrom v w
    · filter_upwards [eventually_scales_incomparable_of_descendsFrom H R hvw b1 hv] with n h μ Y _ Y' _ h1 h2 hR
      exact (h μ h1 h2 hR).elim
    by_cases b2 : T.DescendsFrom w v
    · filter_upwards [eventually_scales_incomparable_of_descendsFrom H R (Ne.symm hvw) b2 hw] with n h μ Y _ Y' _ h1 h2 hR
      exact (h μ h2 h1 hR).elim
    filter_upwards [eventually_rescalingMap_ne_of_not_descendsFrom H R hpt b1 b2 hv] with n h μ Y hY Y' hY' _ _ _
    exact h Y hY Y' hY'
  · filter_upwards [eventually_rescalingMap_ne_of_basePoint_ne H R hpt hv hw] with n h μ Y hY Y' hY' _ _ _
    exact h Y hY Y' hY'

end BubbleTreeSeparation

theorem vertexRegionsEventuallyDisjoint [Fact LeftRightMulIsDoubleCover] : VertexRegionsEventuallyDisjoint := by
  unfold VertexRegionsEventuallyDisjoint ForallDeformationPathWithSetup
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 _ p ε₀ k C ι l z χ T S g m lam ch zv gv H a R v w hvw hv hw
  exact BubbleTreeSeparation.eventually_rescalingMap_ne_of_ne H a R hvw hv hw

instance instFactBubblesApart [Fact LeftRightMulIsDoubleCover] : Fact VertexRegionsEventuallyDisjoint := ⟨vertexRegionsEventuallyDisjoint⟩

end MonopoleEquations
