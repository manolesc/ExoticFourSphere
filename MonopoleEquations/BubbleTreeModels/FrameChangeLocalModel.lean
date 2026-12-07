import MonopoleEquations.BubbleTreeModels.FrameChangeKernelLinearity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLinearity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}

section
variable (T : BubbleTree B N k) (g : StandardInnerSpaceEnd k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices))
theorem localModel_changeFrame_potential : ((T.changeFrame g).localModel M C a o).potential = (T.localModel M C a o).potential := by cases o <;> rfl
theorem localModel_changeFrame_frame : ((T.changeFrame g).localModel M C a o).frame = (T.localModel M C a o).frame := by cases o <;> rfl
theorem localModel_changeFrame_innerCutoff : ((T.changeFrame g).localModel M C a o).innerCutoff = (T.localModel M C a o).innerCutoff := by cases o <;> rfl
theorem localModel_changeFrame_outerCutoff : ((T.changeFrame g).localModel M C a o).outerCutoff = (T.localModel M C a o).outerCutoff := by cases o <;> rfl
theorem localModel_changeFrame_energyFunctional : ((T.changeFrame g).localModel M C a o).energyFunctional = (T.localModel M C a o).energyFunctional := by cases o <;> rfl
end

variable (T : BubbleTree B N k) (g : StandardInnerSpaceEnd k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
  (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)

theorem pinv_changeFrame (i : Fin σ.numNodes) : (T.changeFrame g).parentInverseChart M C σ as θ i = T.parentInverseChart M C σ as θ i := by
  unfold BubbleTree.parentInverseChart
  (try simp only [ChartPotentialData.linearPart, localModel_changeFrame_frame])
  (try rfl)

theorem neckEnergy_changeFrame (i : Fin σ.numNodes) : (T.changeFrame g).neckEnergy M C σ as θ i = T.neckEnergy M C σ as θ i := by
  have hν : ∀ (a : Fin 𝒜.numCharts) (o : Option (Fin (T.changeFrame g).numVertices)),
      ((T.changeFrame g).localModel M C a o).energyFunctional = (T.localModel M C a o).energyFunctional :=
    fun a o => localModel_changeFrame_energyFunctional T g M C a o
  have hfr : ∀ (a : Fin 𝒜.numCharts) (o : Option (Fin (T.changeFrame g).numVertices)),
      ((T.changeFrame g).localModel M C a o).frame = (T.localModel M C a o).frame :=
    fun a o => localModel_changeFrame_frame T g M C a o
  (try simp only [BubbleTree.neckEnergy, ChartPotentialData.localMass, ChartPotentialData.rescaledCoord, localModel_changeFrame_energyFunctional, localModel_changeFrame_frame, hν, hfr]) <;> rfl

theorem shapeWeight_changeFrame (ε₀ : ℝ) : (T.changeFrame g).weightDensity M C σ as θ ε₀ = T.weightDensity M C σ as θ ε₀ := by
  simp only [BubbleTree.weightDensity, ChartPotentialData.energySpread, ChartPotentialData.localMass, ChartPotentialData.rescaledCoord, localModel_changeFrame_innerCutoff, localModel_changeFrame_frame, localModel_changeFrame_energyFunctional, pinv_changeFrame, neckEnergy_changeFrame] <;> rfl

theorem link_changeFrame (i : Fin σ.numNodes) (z : RealFourSpace) : (T.changeFrame g).neckGaugeTransition M C σ as θ i z = T.neckGaugeTransition M C σ as θ i z := by
  have hA : ∀ (a : Fin 𝒜.numCharts) (o : Option (Fin (T.changeFrame g).numVertices)),
      ((T.changeFrame g).localModel M C a o).potential = (T.localModel M C a o).potential :=
    fun a o => localModel_changeFrame_potential T g M C a o
  have hrt : ∀ (a : Fin 𝒜.numCharts) (o : Option (Fin (T.changeFrame g).numVertices)),
      ((T.changeFrame g).localModel M C a o).outerCutoff = (T.localModel M C a o).outerCutoff :=
    fun a o => localModel_changeFrame_outerCutoff T g M C a o
  have hfr : ∀ (a : Fin 𝒜.numCharts) (o : Option (Fin (T.changeFrame g).numVertices)),
      ((T.changeFrame g).localModel M C a o).frame = (T.localModel M C a o).frame :=
    fun a o => localModel_changeFrame_frame T g M C a o
  unfold BubbleTree.neckGaugeTransition
  have hc : (T.changeFrame g).neckCrossingVertex σ as i = T.neckCrossingVertex σ as i := rfl
  rw [hc]
  split <;> (try simp only [ChartPotentialData.affineChart, ChartPotentialData.linearPart, ChartPotentialData.radialGauge, localModel_changeFrame_outerCutoff, localModel_changeFrame_frame, localModel_changeFrame_potential, hA, hrt, hfr]) <;> rfl

theorem evalCoordinate_changeFrame (c : FrameInvariantCoordinate σ r s V) : (T.changeFrame g).evalCoordinate M C σ as θ c = T.evalCoordinate M C σ as θ c := by
  cases c with
  | chartPairing a φ ℓ => rfl
  | vertexPairing i φ ℓ => simp only [BubbleTree.evalCoordinate, ChartPotentialData.holonomyPairing, ChartPotentialData.radialGauge, ChartPotentialData.affineChart, ChartPotentialData.linearPart, localModel_changeFrame_outerCutoff, localModel_changeFrame_potential, localModel_changeFrame_frame] <;> rfl
  | baseCoord a m => rfl
  | transition a b φ ℓ => rfl
  | fieldPairing a φ v => rfl
  | scaleRatio i => rfl
  | position i m => simp only [BubbleTree.evalCoordinate, pinv_changeFrame] <;> rfl
  | gluingPairing i φ ℓ => simp only [BubbleTree.evalCoordinate, link_changeFrame] <;> rfl

theorem weight_changeFrame (ε₀ : ℝ) (α : MomentFunctionalIndex 𝒜 r s V N) (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) (θ : α.shape.ParameterSpace r s) :
    (T.changeFrame g).weight M C ε₀ α as θ = T.weight M C ε₀ α as θ := by
  simp only [BubbleTree.weight, shapeWeight_changeFrame, evalCoordinate_changeFrame] <;> rfl

theorem momentFunctional_changeFrame [Fact SegmentTransportProperties] [Fact ExistsMomentRepresentation] [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
    {ε₀ : ℝ} (hP : P.IsQuaternionicUnitary) (hst : 𝒜.HasConvexCharts) {T : BubbleTree B p.numWords k} (hT : T.IsAdmissible 𝒟 ε₀) {g : StandardInnerSpaceEnd k}
    (hg : g ∈ unitary (StandardInnerSpaceEnd k)) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (α : MomentFunctionalIndex 𝒜 r s V p.numWords) :
    (T.changeFrame g).momentFunctional 𝒟.metric C H ε₀ α = MomentSpaceUpToOrder.act g (T.momentFunctional 𝒟.metric C H ε₀ α) := by
  obtain ⟨R, hR1, hR2⟩ := (@Fact.out ExistsMomentRepresentation _) k α.numSampleFunctionals α.momentOrder
  let L : MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder →ₗᵢ[ℝ] MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder :=
    { toLinearMap := (MomentSpaceUpToOrder.act g).toLinearMap
      norm_map' := fun e => by simpa [hR1] using R.norm_map_of_mem_unitary g hg e }
  have hpt : ∀ as θ, (T.changeFrame g).weight 𝒟.metric C ε₀ α as θ • FrameSamples.moments α.momentOrder ((T.changeFrame g).samples 𝒟.metric C α as θ) =
      L (T.weight 𝒟.metric C ε₀ α as θ • FrameSamples.moments α.momentOrder (T.samples 𝒟.metric C α as θ)) := by
    intro as θ
    rw [show (T.changeFrame g).weight 𝒟.metric C ε₀ α as θ = T.weight 𝒟.metric C ε₀ α as θ from
      weight_changeFrame T g 𝒟.metric C ε₀ α as θ]
    by_cases h0 : T.weight 𝒟.metric C ε₀ α as θ = 0
    · simp [h0]
    · have hwt : T.weightDensity 𝒟.metric C α.shape as θ ε₀ ≠ 0 := left_ne_zero_of_mul h0
      have hs : (T.changeFrame g).samples 𝒟.metric C α as θ = FrameSamples.act g (T.samples 𝒟.metric C α as θ) := by
        ext q
        simp only [BubbleTree.samples, FrameSamples.act, PiLp.toLp_apply]
        exact evalSampleFunctional_reframe_eq_sum hP hst T hT g 𝒟.metric C α.shape as θ hwt q.1 (α.sampleFunctional q.2) (α.well_formed.2.2.2.2 q.2)
      rw [hs, hR2, hR1]
      simp [L, map_smul]
  unfold BubbleTree.momentFunctional
  simp only [hpt, LinearIsometry.integral_comp_comm, ← map_sum]
  rfl

end FrameChangeLinearity
end MonopoleEquations
