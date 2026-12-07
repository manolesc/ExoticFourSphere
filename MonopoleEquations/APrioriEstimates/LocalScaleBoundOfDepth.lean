import MonopoleEquations.APrioriEstimates.LocalScaleBoundOnBall
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations.ChartIndependentLocalBounds

theorem exists_localScaleQuantity_le_of_le_depth [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwistedConnectionCovariance] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ℝ → ConformalStructureData B} {Ω : Set X}
    (hp : IsSmoothStructureFamily S) (hok : ∀ s, (S s).Admissible Ω) (T : ℝ) (hT : -1 < T) :
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | T ≤ (S s).depth p} a,
      1 + ‖quarterComplexGradient ((S s).metric.frame a) (𝒜.localize (S s).conformalFactor a) x‖ ^ 2 + ‖((S s).metric.frame a).connectionFormJKPart x‖ ^ 2 +
        ‖quarterTwistSelfDualCurvature ((S s).metric.frame a) (𝒜.localize (S s).conformalFactor a) x‖ ≤ L := by
  have hmem : ∀ p, p ∈ (𝒜.chart (𝒜.chartIndex p)).source := fun p => (𝒜.exists_mem_chart_source p).choose_spec
  have hloc : ∀ p, ∃ r > 0, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball (𝒜.chart (𝒜.chartIndex p) p) r,
      localScaleQuantity (S s) (𝒜.chartIndex p) y ≤ M := fun p =>
    exists_localScaleQuantity_le_on_ball hp hok (𝒜.chartIndex p) _ ((𝒜.chart (𝒜.chartIndex p)).map_source (hmem p))
  choose r hr M hM using hloc
  let N : X → Set X := fun p => (𝒜.chart (𝒜.chartIndex p)).source ∩ 𝒜.chart (𝒜.chartIndex p) ⁻¹' ball (𝒜.chart (𝒜.chartIndex p) p) (r p)
  have hN : ∀ p, N p ∈ 𝓝 p := fun p =>
    ((𝒜.chart (𝒜.chartIndex p)).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hmem p, mem_ball_self (hr p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover N (fun p _ => hN p)
  refine ⟨∑ q ∈ t, |M q|, fun s hs a x hx => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht.2 (mem_univ ((𝒜.chart a).symm x)))
  have hxab : x ∈ 𝒜.overlap a (𝒜.chartIndex q) := ⟨hx.1, hpq.1⟩
  have hτ : -1 < (S s).depth ((𝒜.chart a).symm x) := lt_of_lt_of_le hT hx.2
  have h1 := localScaleQuantity_transition (hok s) a (𝒜.chartIndex q) x hxab hτ
  have h2 := hM q s hs (𝒜.transition a (𝒜.chartIndex q) x) hpq.2
  have h3 : |M q| ≤ ∑ q ∈ t, |M q| :=
    Finset.single_le_sum (f := fun q => |M q|) (fun _ _ => abs_nonneg _) hq
  have h4 : localScaleQuantity (S s) a x ≤ ∑ q ∈ t, |M q| := by
    rw [h1]; exact h2.trans ((le_abs_self _).trans h3)
  exact h4

end MonopoleEquations.ChartIndependentLocalBounds
