import MonopoleEquations.LinearizationLimits.RealPartTransition
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Filter
noncomputable section
namespace MonopoleEquations.SmallStabilizerLogarithm
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem realPart_apply_eq_realPart_apply [Fact CurvatureGaugeCovariant] [ConnectedSpace X] {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V}
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hc : M.IsSmoothConfiguration c) (hg : B.IsGaugeTransformation g) (hA : 𝒜.EqOnTargets c.potential (M.applyGauge g c).potential)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) (a' : Fin 𝒜.numCharts) (x' : RealFourSpace) (hx' : x' ∈ 𝒜.chartTarget a') :
    realPart (g a x) = realPart (g a' x') := by
  let F : X → GaugeAmbientAlgebra r s := fun p => realPart (g (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p))
  have hT : ∀ a, ∀ x ∈ 𝒜.chartTarget a, realPart (g a x) = F ((𝒜.chart a).symm x) := by
    intro a x hx
    have hp : (𝒜.chart a).symm x ∈ (𝒜.chart (𝒜.chartIndex ((𝒜.chart a).symm x))).source := (𝒜.exists_mem_chart_source _).choose_spec
    exact realPart_apply_transition hg a _ x ⟨hx, hp⟩
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    have hp : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
    set a := 𝒜.chartIndex p
    have h1 : ∀ᶠ q in 𝓝 p, realPart (g a (𝒜.chart a q)) = realPart (g a (𝒜.chart a p)) :=
      ((𝒜.chart a).continuousAt hp).eventually (eventually_realPart_apply_eq hc hg hA a _ ((𝒜.chart a).map_source hp))
    filter_upwards [h1, (𝒜.chart a).open_source.mem_nhds hp] with q hq hqs
    have e1 := hT a _ ((𝒜.chart a).map_source hqs)
    rw [(𝒜.chart a).left_inv hqs] at e1
    rw [← e1, hq]
  rw [hT a x hx, hT a' x' hx']
  exact hF.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)

def cutoffInfinitesimalGauge (c : GaugeFactor r s → ℝ) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s) :=
  𝒜.indicatorTarget fun a x => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal c * g a x)

theorem cutoffInfinitesimalGauge_apply_of_mem (c : GaugeFactor r s → ℝ) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    cutoffInfinitesimalGauge c g a x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal c * g a x) := by
  simp only [cutoffInfinitesimalGauge, FiniteAtlas.indicatorTarget]; exact Set.indicator_of_mem hx _

theorem mem_chartTarget_of_mem_overlap (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a ∧ 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  ⟨hx.1, (𝒜.chart b).map_source hx.2⟩

theorem cutoffInfinitesimalGauge_mem_smoothSections {B : LiftedPrincipalBundle P 𝒜} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (c : GaugeFactor r s → ℝ) :
    cutoffInfinitesimalGauge c g ∈ B.adjointCocycle.smoothSections := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => by simp only [cutoffInfinitesimalGauge, FiniteAtlas.indicatorTarget]; exact Set.indicator_of_notMem hx _⟩
  · have h : ContDiffOn ℝ ∞ (fun x => (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) (centralOfReal c)) (g a x))
        (𝒜.chartTarget a) := (ContinuousLinearMap.contDiff _).comp_contDiffOn (hg.smooth a)
    exact h.congr fun x hx => cutoffInfinitesimalGauge_apply_of_mem c g a x hx
  · obtain ⟨hxa, hxb⟩ := mem_chartTarget_of_mem_overlap a b x hx
    rw [cutoffInfinitesimalGauge_apply_of_mem c g a x hxa, cutoffInfinitesimalGauge_apply_of_mem c g b _ hxb]
    obtain ⟨hK, e⟩ := apply_eq_gaugePart_mul_mul_star hg a b x hx
    show _ = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) _
    rw [e, ← ofGaugeAlgebra_unitary_conj hK, ← mul_assoc, ← mul_assoc, centralOfReal_mul_eq_mul_centralOfReal, mul_assoc (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)]

theorem bracket_apply (ξ ζ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ ζ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ - InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem covariantDeriv_cutoffInfinitesimalGauge_eq_zero [Fact CurvatureGaugeCovariant] {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hc : M.IsSmoothConfiguration c) (hg : B.IsGaugeTransformation g) (hA : 𝒜.EqOnTargets c.potential (M.applyGauge g c).potential) (cf : GaugeFactor r s → ℝ)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (cutoffInfinitesimalGauge cf g a) x = 0 := by
  let Φ0 : GaugeAmbientAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) (centralOfReal cf)
  have hev : cutoffInfinitesimalGauge cf g a =ᶠ[𝓝 x] fun y => Φ0 (g a y) := by
    filter_upwards [(isOpen_chartTarget a).mem_nhds hx] with y hy
    exact cutoffInfinitesimalGauge_apply_of_mem cf g a y hy
  have hdiff : DifferentiableAt ℝ (g a) x :=
    ((hg.smooth a).differentiableOn (by simp)).differentiableAt ((isOpen_chartTarget a).mem_nhds hx)
  have hfd : fderiv ℝ (cutoffInfinitesimalGauge cf g a) x = Φ0 ∘L fderiv ℝ (g a) x := by
    rw [hev.fderiv_eq, fderiv_comp' x Φ0.differentiableAt hdiff, ContinuousLinearMap.fderiv]
  ext1 i
  show (M.frame a).directionalDeriv i (cutoffInfinitesimalGauge cf g a) x + adjointConnection (c.potential a) x i (cutoffInfinitesimalGauge cf g a x) = (0 : InfinitesimalGaugeAlgebra r s)
  have hd : (M.frame a).directionalDeriv i (cutoffInfinitesimalGauge cf g a) x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal cf * (M.frame a).directionalDeriv i (g a) x) := by
    simp only [Frame.directionalDeriv]; rw [hfd]; rfl
  rw [hd, directionalDeriv_eq_mul_sub_mul_of_stabilizes hc hg hA a x hx i, cutoffInfinitesimalGauge_apply_of_mem cf g a x hx, adjointConnection, bracket_apply, toGaugeAlgebra_ofGaugeAlgebra, ← map_add]
  set Â := InfinitesimalGaugeAlgebra.toGaugeAlgebra (c.potential a x i)
  set W := centralOfReal cf * g a x
  have h1 : Â * realPart W = realPart W * Â := (realPart_mul_eq_mul_realPart _ _).symm
  have h2 : Â * centralOfReal cf = centralOfReal cf * Â := (centralOfReal_mul_eq_mul_centralOfReal cf Â).symm
  have : centralOfReal cf * (g a x * Â - Â * g a x) + (Â * (W - realPart W) - (W - realPart W) * Â) = 0 := by
    simp only [W, mul_sub, sub_mul, h1, ← mul_assoc, h2]; abel
  rw [this, map_zero]

end MonopoleEquations.SmallStabilizerLogarithm
