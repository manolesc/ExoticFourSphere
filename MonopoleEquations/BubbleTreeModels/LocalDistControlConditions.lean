import MonopoleEquations.BubbleTreeModels.MomentDistEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def treeAt {B : LiftedPrincipalBundle P 𝒜} (N k : ℕ) {d n : ℕ} (B₀ : B.EquivalentOffFinite) (par : Fin n → Option (Fin n)) (ch : Fin n → Fin 𝒜.numCharts)
    (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V N) (pt : StandardInnerSpace d → Fin n → X) (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s)
    (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V N) (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V) (x : StandardInnerSpace d) : BubbleTree B N k :=
  ⟨B₀, z x, n, par, pt x, ch, fun _ => (1, 1), att x, vx x, fun _ => 1, χ0 x, χv x⟩

def WeightSupportLocallyUniformlyCompact : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ)
  (k : ℕ) (C : ChartCutoffs 𝒜) (d : ℕ) (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) (par : Fin n → Option (Fin n))
  (ch : Fin n → Fin 𝒜.numCharts) (g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords) (pt : StandardInnerSpace d → Fin n → X)
  (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s) (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V), 0 < ε₀ → DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv →
  (∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) →
  (∀ x₀ ∈ D, ∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as : Fin σ.numNodes → Option (Fin n),
  ∃ U ∈ 𝓝[D] x₀, ∃ K : Set (σ.ParameterSpace r s), IsCompact K ∧ (∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) ∧
    ∀ x ∈ U, ∀ θ : σ.ParameterSpace r s, (∀ i, 0 < (θ.2 i).2.1) →
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → θ ∈ K)

def WeightLocallyDistControlled : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ)
  (k : ℕ) (C : ChartCutoffs 𝒜) (d : ℕ) (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) (par : Fin n → Option (Fin n))
  (ch : Fin n → Fin 𝒜.numCharts) (g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords) (pt : StandardInnerSpace d → Fin n → X)
  (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s) (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V), 0 < ε₀ → DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv →
  (∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) →
  (∀ x₀ ∈ D, ∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as : Fin σ.numNodes → Option (Fin n),
  ∀ K : Set (σ.ParameterSpace r s), IsCompact K → (∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) → ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ,
    ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K, |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ -
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weightDensity 𝒟.metric C σ as θ ε₀| ≤ L * dist x x')

def MomentCoordinateLocallyDistBounded : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ)
  (k : ℕ) (C : ChartCutoffs 𝒜) (d : ℕ) (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) (par : Fin n → Option (Fin n))
  (ch : Fin n → Fin 𝒜.numCharts) (g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords) (pt : StandardInnerSpace d → Fin n → X)
  (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s) (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V), 0 < ε₀ → DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv →
  (∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) →
  (∀ x₀ ∈ D, ∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as : Fin σ.numNodes → Option (Fin n),
  ∀ c : FrameInvariantCoordinate σ r s V, c.IsAdmissible → ∀ K : Set (σ.ParameterSpace r s), IsCompact K → (∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) →
    ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K,
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalCoordinate 𝒟.metric C σ as θ c -
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').evalCoordinate 𝒟.metric C σ as θ c| ≤ L * dist x x')

def SampleFunctionalLocallyDistControlled : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ)
  (k : ℕ) (C : ChartCutoffs 𝒜) (d : ℕ) (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) (par : Fin n → Option (Fin n))
  (ch : Fin n → Fin 𝒜.numCharts) (g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords) (pt : StandardInnerSpace d → Fin n → X)
  (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s) (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V), 0 < ε₀ → DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv →
  (∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) →
  (∀ x₀ ∈ D, ∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as : Fin σ.numNodes → Option (Fin n),
  ∀ (j : Fin k) (c : LinearCoordinate σ V p.numWords), c.IsAdmissible → ∀ K : Set (σ.ParameterSpace r s), IsCompact K →
    (∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) → ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K,
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j c -
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').evalSampleFunctional 𝒟.metric C σ as θ j c| ≤ L * dist x x')

def SectionCoordsLocallyDistControlled : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ)
  (k : ℕ) (C : ChartCutoffs 𝒜) (d : ℕ) (D : Set (StandardInnerSpace d)) (B₀ : B.EquivalentOffFinite) (n : ℕ) (par : Fin n → Option (Fin n))
  (ch : Fin n → Fin 𝒜.numCharts) (g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords) (pt : StandardInnerSpace d → Fin n → X)
  (att : StandardInnerSpace d → Fin n → RealFourSpace) (vx : StandardInnerSpace d → Fin n → TwoChartConnection r s) (χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V), 0 < ε₀ → DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv →
  (∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) →
  (∀ x₀ ∈ D,
  ∃ L, ∃ U ∈ 𝓝[D] x₀, LipschitzOnWith L (fun y => (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).stabilizedSectionCoords 𝒟.metric) U)

def bubbleParameterMeasure (H : InvariantProbabilityMeasures r s) : Measure (BubbleParameters r s) := volume.prod ((volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))
instance instIsProbabilityMeasureGaugeGroupMeasure (H : InvariantProbabilityMeasures r s) : IsProbabilityMeasure H.gaugeGroupMeasure := H.gaugeGroupMeasure_isInvariant_isProbability.2
instance instIsProbabilityMeasureUnitQuaternionMeasure (H : InvariantProbabilityMeasures r s) : IsProbabilityMeasure H.unitQuaternionMeasure := H.unitQuaternionMeasure_isInvariant_isProbability.2
instance instSigmaFiniteProdVolumeGaugeGroupMeasure (H : InvariantProbabilityMeasures r s) :
    SigmaFinite ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := Measure.prod.instSigmaFinite
instance instSigmaFiniteBubbleParameterMeasure (H : InvariantProbabilityMeasures r s) : SigmaFinite (bubbleParameterMeasure H) :=
  haveI : SigmaFinite (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := Measure.prod.instSigmaFinite
  haveI : SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) :=
    Measure.prod.instSigmaFinite
  Measure.prod.instSigmaFinite
theorem parameterMeasure_eq_prod (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) : σ.parameterMeasure H =
    (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure).prod (Measure.pi fun _ : Fin σ.numNodes => bubbleParameterMeasure H) :=
  rfl
instance instIsFiniteMeasureOnCompactsParameterMeasure (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) :
    IsFiniteMeasureOnCompacts (σ.parameterMeasure H) := by
  haveI : IsFiniteMeasureOnCompacts (bubbleParameterMeasure H) := by unfold bubbleParameterMeasure; infer_instance
  haveI : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin σ.numNodes => bubbleParameterMeasure H) :=
    Measure.pi.isFiniteMeasureOnCompacts _
  haveI : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) :=
    Measure.pi.isFiniteMeasureOnCompacts _
  rw [parameterMeasure_eq_prod]
  exact Measure.prod.instIsFiniteMeasureOnCompacts _ _

theorem ae_scale_pos (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) : ∀ᵐ θ ∂σ.parameterMeasure H, ∀ i, 0 < (θ.2 i).2.1 := by
  refine eventually_all.2 fun i => ?_
  have q : Measure.QuasiMeasurePreserving (fun θ : σ.ParameterSpace r s => (θ.2 i).2.1) (σ.parameterMeasure H) (volume.restrict (Ioi 0)) :=
    Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin σ.numNodes => bubbleParameterMeasure H) i).comp
        Measure.quasiMeasurePreserving_snd))
  exact q.ae (ae_restrict_mem measurableSet_Ioi)

theorem isOpen_setOf_scale_pos (σ : BubbleTreeShape 𝒜) : IsOpen {θ : σ.ParameterSpace r s | ∀ i, 0 < (θ.2 i).2.1} := by
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)

end MonopoleEquations.MomentDistControlledDependence
