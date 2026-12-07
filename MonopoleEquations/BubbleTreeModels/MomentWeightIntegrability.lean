import MonopoleEquations.BubbleTreeModels.LocalDistControlConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem norm_samples_le_sum_of_abs_evalSampleFunctional_le {k : ℕ} {B' : LiftedPrincipalBundle P 𝒜} {N : ℕ} (T : BubbleTree B' N k) (M : ℝ → CompatibleMetric B') (C : ChartCutoffs 𝒜)
    (α : MomentFunctionalIndex 𝒜 r s V N) (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) (θ : α.shape.ParameterSpace r s) (bc : Fin α.numSampleFunctionals → ℝ)
    (h : ∀ j l, |T.evalSampleFunctional M C α.shape as θ j (α.sampleFunctional l)| ≤ bc l) :
    ‖T.samples M C α as θ‖ ≤ ∑ q : Fin k × Fin α.numSampleFunctionals, bc q.2 :=
  (norm_le_sum_abs_coord _).trans (Finset.sum_le_sum fun q _ => h q.1 q.2)

theorem integrable_weight_smul_moments (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) (hTC : ContinuousWeightDensityOnTree) (hCB : SampleFunctionalsBounded) (hH : ExistsInvariantMeasuresAndCutoffs) (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ}
    (hε : 0 < ε₀) {k : ℕ} (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (T : BubbleTree B p.numWords k) (hT : T.IsAdmissible 𝒟 ε₀)
    (α : MomentFunctionalIndex 𝒜 r s V p.numWords) (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) {K : Set (α.shape.ParameterSpace r s)} (hK : IsCompact K)
    (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1)
    (hKs : ∀ θ : α.shape.ParameterSpace r s, (∀ i, 0 < (θ.2 i).2.1) → T.weightDensity 𝒟.metric C α.shape as θ ε₀ ≠ 0 → θ ∈ K) :
    Integrable (fun θ => T.weight 𝒟.metric C ε₀ α as θ • FrameSamples.moments α.momentOrder (T.samples 𝒟.metric C α as θ)) (α.shape.parameterMeasure H) := by
  haveI := (hH.1 r s).2.2
  haveI := (hH.1 1 0).2.2
  obtain ⟨-, hwc, -, hcc⟩ := hTC r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C T hε hT α.shape α.well_formed.1 as
  have hΨ := α.well_formed.2.2.1
  set f := fun θ => T.weight 𝒟.metric C ε₀ α as θ • FrameSamples.moments α.momentOrder (T.samples 𝒟.metric C α as θ) with hf
  have cont : ContinuousOn f {θ : α.shape.ParameterSpace r s | ∀ i, 0 < (θ.2 i).2.1} := by
    intro θ0 h0
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hc : θ0 ∈ closure {θ : α.shape.ParameterSpace r s | (∀ i, 0 < (θ.2 i).2.1) ∧ T.weightDensity 𝒟.metric C α.shape as θ ε₀ ≠ 0}
    · obtain ⟨hco, hcol⟩ := hcc θ0 h0 hc
      have h1 : ContinuousAt (fun θ => T.weightDensity 𝒟.metric C α.shape as θ ε₀) θ0 :=
        hwc.continuousAt ((isOpen_setOf_scale_pos _).mem_nhds h0)
      have h2 : ContinuousAt (fun θ => α.testFunction (WithLp.toLp 2 fun j => T.evalCoordinate 𝒟.metric C α.shape as θ (α.coordinate j))) θ0 :=
        hΨ.1.continuous.continuousAt.comp ((PiLp.continuous_toLp 2 _).continuousAt.comp
          (continuousAt_pi.2 fun j => hco _ (α.well_formed.2.1 j)))
      have h3 : ContinuousAt (fun θ => FrameSamples.moments α.momentOrder (T.samples 𝒟.metric C α as θ)) θ0 :=
        (contDiff_moments _ _ _).continuous.continuousAt.comp ((PiLp.continuous_toLp 2 _).continuousAt.comp
          (continuousAt_pi.2 fun q => hcol q.1 _ (α.well_formed.2.2.2.2 q.2)))
      exact (h1.mul h2).smul h3
    · have hn : ∀ᶠ θ in 𝓝 θ0, f θ = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc, (isOpen_setOf_scale_pos α.shape).mem_nhds h0] with θ h1 h2
        have : T.weightDensity 𝒟.metric C α.shape as θ ε₀ = 0 := by
          by_contra hw; exact h1 (subset_closure ⟨h2, hw⟩)
        simp [hf, BubbleTree.weight, this]
      exact (continuousAt_const (y := (0 : MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder))).congr (hn.mono fun θ h => h.symm)
  have hm : AEStronglyMeasurable f (α.shape.parameterMeasure H) := by
    have := cont.aestronglyMeasurable (μ := α.shape.parameterMeasure H) (isOpen_setOf_scale_pos _).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (s := {θ : α.shape.ParameterSpace r s | ∀ i, 0 < (θ.2 i).2.1}) (ae_scale_pos H α.shape)] at this
  obtain ⟨Mw, hMw⟩ := hK.exists_bound_of_continuousOn (hwc.mono hKp)
  obtain ⟨CΨ, hC0, -, hΨb⟩ := exists_abs_sub_le_and_abs_le_of_isSmoothTestFunction hΨ
  choose bc hbc using fun l : Fin α.numSampleFunctionals => hCB r s V X P 𝒜 B hB 𝒟 hS p C α.shape (α.sampleFunctional l) |T.configuration.time| (α.well_formed.2.2.2.2 l)
  obtain ⟨Bp, hBp0, hBp⟩ := exists_norm_moments_le k α.numSampleFunctionals α.momentOrder (∑ q : Fin k × Fin α.numSampleFunctionals, bc q.2)
  have hi : Integrable (K.indicator fun _ => |Mw| * CΨ * Bp) (α.shape.parameterMeasure H) :=
    (integrableOn_const (C := |Mw| * CΨ * Bp) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine hi.mono' hm ?_
  filter_upwards [ae_scale_pos H α.shape] with θ hθ
  by_cases hw : T.weightDensity 𝒟.metric C α.shape as θ ε₀ = 0
  · simp only [hf, BubbleTree.weight, hw, zero_mul, zero_smul, norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  · have hθK := hKs θ hθ hw
    rw [indicator_of_mem hθK]
    simp only [hf, BubbleTree.weight]
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have e1 : |T.weightDensity 𝒟.metric C α.shape as θ ε₀| ≤ |Mw| := by
      have := hMw θ hθK
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have e3 := hBp _ (norm_samples_le_sum_of_abs_evalSampleFunctional_le T 𝒟.metric C α as θ bc fun j l => hbc l ε₀ k T hT le_rfl as θ j hθ hw)
    have e2 := hΨb (WithLp.toLp 2 fun j => T.evalCoordinate 𝒟.metric C α.shape as θ (α.coordinate j))
    exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) (abs_nonneg _)) e3 (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) hC0)

end MonopoleEquations.MomentDistControlledDependence
