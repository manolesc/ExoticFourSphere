import MonopoleEquations.NeckSplicingLimits.AntiSelfDualEnergyDensity
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open EnergyDensityConvergence

theorem bubbleTreeEnergyConvergence_holds [Fact BubbleTreeCombinatorics] [Fact VertexScaleWeakLimit] [Fact SubtreeMassConcentration] [Fact RootLimitAtomConvergence] [Fact RescalingNaturality]
    [Fact CoordinatePotentialComparison] [Fact NeckEstimates] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact EnergyDensityProperties]
    [Fact GaugeConnectionIdentities] : BubbleTreeEnergyConvergence := by
  unfold BubbleTreeEnergyConvergence ForallDeformationPathWithSetup
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hT
  obtain ⟨hAT, hSC, hV, -, -⟩ := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv hT
  have hUo : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => ((𝒟.metric T.configuration.time).frame_isSmoothOn a).isOpen
  have hsm : ∀ a, ∀ᶠ n in (l : Filter ι), (frameSeq 𝒟 z a n).IsSmoothOn (𝒜.chartTarget a) ∧
      ContDiffOn ℝ ∞ (potentialSeq z a n) (𝒜.chartTarget a) :=
    fun a => hT.eventually_time_mem_and_isSmoothConfiguration.mono fun n h => ⟨(𝒟.metric (z n).time).frame_isSmoothOn a, h.2.isConnection.smooth a⟩
  have hcont : ∀ v, ∃ ρ > 0, ball (T.chartBasePoint v) ρ ⊆ 𝒜.chartTarget (T.chartIndex v) ∧ ∀ᶠ n in (l : Filter ι),
      ContinuousOn (antiSelfDualEnergyDensity (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n)) (ball (T.chartBasePoint v) ρ) ∧
      ContinuousOn (frameSeq 𝒟 z (T.chartIndex v) n).volumeDensity (ball (T.chartBasePoint v) ρ) := by
    intro v
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp (hUo (T.chartIndex v)) _ (hV v).2.1
    exact ⟨ρ, hρ, hρU, (hsm (T.chartIndex v)).mono fun n h =>
      ⟨(continuousOn_antiSelfDualEnergyDensity h.1 h.2).mono hρU, (continuousOn_volumeDensity h.1).mono hρU⟩⟩
  have hpar : ∀ v, (∀ n, 0 < parentScale T.parent lam v n) ∧ ∀ᶠ n in (l : Filter ι), parentScale T.parent lam v n ≤ 1 := by
    intro v
    cases hv : T.parent v with
    | none => simp [parentScale, hv]
    | some u =>
      simp only [parentScale, hv, Option.elim]
      exact ⟨(hT.isBlowUpSequenceAt u).scale_pos, ((hT.isBlowUpSequenceAt u).tendsto_scale_zero.eventually (ge_mem_nhds one_pos))⟩
  have hAD : ForestDensityProfiles (l : Filter ι) T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv)
      (fun v n => antiSelfDualEnergyDensity (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n)) (fun v => (T.bubble v).energyDensity) := by
    refine ⟨fun v w h => ?_, fun v => ?_, fun v K hK hKc => ?_, fun v => ?_, fun v => ?_⟩
    · have := (hT.parent_lt_and_basePoint_eq v w h).2.2
      simp only [this]
    · obtain ⟨ρ, hρ, -, h⟩ := hcont v
      exact ⟨ρ, hρ, h.mono fun n h => h.1⟩
    · exact tendstoUniformlyOn_rescaled_antiSelfDualEnergyDensity P hS.isAdmissible l (𝒜.chartTarget (T.chartIndex v)) (frameSeq 𝒟 z (T.chartIndex v)) ((𝒟.metric T.configuration.time).frame (T.chartIndex v))
        (potentialSeq z (T.chartIndex v)) (zv v) (lam v) (T.spinFrame v) (T.chartBasePoint v) (gv v) (T.childAttachPoints v) (T.bubble v).potential
        ((𝒟.metric T.configuration.time).frame_isSmoothOn (T.chartIndex v)) (hV v).2.1 (hSC (T.chartIndex v)) (hsm (T.chartIndex v)) (hT.isBlowUpSequenceAt v)
        (hV v).1.isClosed (hT.tendstoRescaledPotentialAwayFrom v) K hK hKc
    · exact ((Fact.out : EnergyDensityProperties) r s V P (fun _ => 0) hS.isAdmissible (T.bubble v) (hT.bubble_isSmoothAntiSelfDual v)).2.2.2.2.2.2.1
    · obtain ⟨ρ, hρ, -, hc⟩ := hcont v
      refine ((Fact.out : NeckEstimates) ι l _ (zv v) (lam v) (parentScale T.parent lam v)
        (Eventually.of_forall fun n => ⟨(hT.isBlowUpSequenceAt v).scale_pos n, (hpar v).1 n⟩) (hT.neckPointwiseDecay_fieldStrength v)).2.1 _ _
        (T.chartBasePoint v) (‖antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)‖ ^ 2) ρ hρ (hT.neckPointwiseDecay_fieldStrength v) (hT.isBlowUpSequenceAt v).tendsto_center ?_
      filter_upwards [(hpar v).2, hc] with n h1 h2
      exact ⟨h1, h2.1, fun x _ => ⟨norm_nonneg _, norm_nonneg _, antiSelfDualEnergyDensity_le _ _ _⟩⟩
  refine ⟨hAD, fun v φ hφ hφs => ?_, fun v hv => ?_⟩
  · exact (Fact.out : VertexScaleWeakLimit) ι (Fin T.numVertices) l T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv) (T.limitRescalingLinear 𝒟) hAT _ _
      hAD v φ hφ hφs
  · have hTB := ((Fact.out : SubtreeMassConcentration) ι (Fin T.numVertices) l T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv) (T.limitRescalingLinear 𝒟)
      hAT _ _ hAD v).2 hv
    obtain ⟨ρ, hρ, hρU, hc⟩ := hcont v
    have hdv := (hV v).2.2
    have hd : ((𝒟.metric T.configuration.time).frame (T.chartIndex v) (T.chartBasePoint v)).det ≠ 0 := by
      intro h0
      simp [Frame.volumeDensity, h0] at hdv
    have hw := abs_volumeDensity_sub_le_of_tendstoUniformlyOn (half_pos hρ)
      ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (𝒜.chartTarget (T.chartIndex v)) _ _).1 l (hSC (T.chartIndex v))).2.2.2.1
        (closedBall (T.chartBasePoint v) (ρ / 2)) ((closedBall_subset_ball (half_lt_self hρ)).trans hρU)
        (isCompact_closedBall _ _)).1
      (((𝒟.metric T.configuration.time).frame_isSmoothOn (T.chartIndex v)).contDiffOn.continuousOn.continuousAt
        ((hUo (T.chartIndex v)).mem_nhds (hV v).2.1)) hd
    have hB2 := massConcentratesAt_mul hρ (fun n x => by unfold antiSelfDualEnergyDensity; positivity) hc hw hTB
    have hRA := ((Fact.out : RootLimitAtomConvergence) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric ι l (fun _ => ⟨B, hB⟩)
      (fun n => (z n).time) (fun n => (z n).configuration) T.bundle T.configuration.time T.configuration.configuration S g hT.tendstoModGaugeOffFinite hT.eventually_time_mem_and_isSmoothConfiguration m hT.energyConcentration (T.basePoint v)
      ((hT.mem_iff_exists_basePoint _).mpr ⟨v, rfl⟩) (T.chartIndex v) (hT.basePoint_mem_source v).1).2.massConcentratesAt
    have hRA' : MassConcentratesAt (l : Filter ι) (fun n x => antiSelfDualEnergyDensity (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n) x *
        (frameSeq 𝒟 z (T.chartIndex v) n).volumeDensity x) (fun _ => T.chartBasePoint v) (fun _ => 1)
        (8 * Real.pi ^ 2 * ((∑ f, m (T.basePoint v) f : ℕ) : ℝ)) := hRA
    have hEq : |(T.limitRescalingLinear 𝒟 v).det| * T.subtreeEnergy v * ((𝒟.metric T.configuration.time).frame (T.chartIndex v)).volumeDensity (T.chartBasePoint v) =
        8 * Real.pi ^ 2 * ((∑ f, m (T.basePoint v) f : ℕ) : ℝ) := massConcentratesAt_unique hB2 hRA'
    have h1 : T.subtreeEnergy v = 8 * Real.pi ^ 2 * ((∑ f, m (T.basePoint v) f : ℕ) : ℝ) := by
      rw [← hEq]
      calc T.subtreeEnergy v = T.subtreeEnergy v * (|(T.limitRescalingLinear 𝒟 v).det| * ((𝒟.metric T.configuration.time).frame (T.chartIndex v)).volumeDensity (T.chartBasePoint v)) := by
            rw [hdv, mul_one]
        _ = _ := by ring
    rw [h1, Nat.cast_sum, Finset.mul_sum]

instance instFactBubbleTreeEnergyIdentity
    [Fact BubbleTreeCombinatorics] [Fact VertexScaleWeakLimit] [Fact SubtreeMassConcentration] [Fact RootLimitAtomConvergence] [Fact RescalingNaturality]
    [Fact CoordinatePotentialComparison] [Fact NeckEstimates] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact EnergyDensityProperties]
    [Fact GaugeConnectionIdentities] : Fact BubbleTreeEnergyConvergence := ⟨bubbleTreeEnergyConvergence_holds⟩

end MonopoleEquations
