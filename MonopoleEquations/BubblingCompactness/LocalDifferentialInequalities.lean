import MonopoleEquations.BubblingCompactness.SelfDualCurvatureWeightBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open LocalCurvatureEstimates

set_option maxHeartbeats 800000 in
theorem localDifferentialInequalitySystem_holds [Fact LocalEnergyBoundsAlongPath] [Fact FieldSpinorJetDensityInequalities] [Fact SumCovariantDerivSqWeightOfOperatorSquareWeight] [Fact HasWeightWordSource] [Fact HasWeightMonotoneAndBoundedSections]
    [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact RepresentationBracketIdentities] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold]
    [Fact ExistsDiagonalRepresentation] : LocalDifferentialInequalitySystem := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B 𝒟 hP p κ hp hx Lp Lm Gp Sp Sneg hW n wd ρN hρ hρN hwd a x hxa
  obtain ⟨R, hR, hR1, hRU, K, E, hK⟩ := (Fact.out : LocalEnergyBoundsAlongPath) r s V X P 𝒜 B 𝒟 hP κ a x hxa
  have hbU : ball x R ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hRU
  let ι : Type := {q : B.EquivalentOffFinite × StabilizedConfiguration 𝒜 r s V p.numWords // BoundedStabilizedSolution 𝒟 p κ q.1 q.2}
  let B' : ι → B.EquivalentOffFinite := fun q => q.1.1
  let z : ι → StabilizedConfiguration 𝒜 r s V p.numWords := fun q => q.1.2
  have hz : ∀ q, BoundedStabilizedSolution 𝒟 p κ (B' q) (z q) := fun q => q.2
  have hsm : ∀ q : ι, ((𝒟.metric (z q).time).frame a).IsSmoothOn (ball x R) := fun q =>
    ⟨isOpen_ball, ((𝒟.metric _).frame_isSmoothOn a).contDiffOn.mono hbU, fun y hy => ((𝒟.metric _).frame_isSmoothOn a).isInvertible y (hbU hy)⟩
  have hF : UniformlyBoundedFrames ⊤ (fun _ : ι => ball x R) fun q => (𝒟.metric (z q).time).frame a := fun k =>
    ⟨K k, eventually_top.2 fun q => ⟨hsm q, ((hK _ (hz q).2.1).1 k).1⟩⟩
  have hA : ∀ q, ContDiffOn ℝ ∞ ((z q).configuration.potential a) (ball x R) :=
    fun q => ((hz q).1.isSmoothConfiguration.isConnection.smooth a).mono hbU
  have hwd' := fun b => (hwd (wd b)).1 ⟨b, rfl⟩
  have hψ := fun q => contDiffOn_wordValues_and_norm_le (a := a) hP hp (hz q) hwd'
  obtain ⟨⟨w1, w2, -⟩, hB⟩ := (Fact.out : FieldSpinorJetDensityInequalities) r s ι _ ρN (fun _ => ball x R)
    (fun q => (𝒟.metric (z q).time).frame a) (fun q => (z q).configuration.potential a)
    (fun q => ((B' q).metric 𝒟.metric (z q).time).wordValues p.shift (z q).configuration wd a) hsm hρ hF
    fun q => ⟨hA q, (hψ q).1.mono hbU⟩
  set F := fieldSpinorScaleFamily ρN (fun _ => ball x R) (fun q => (𝒟.metric (z q).time).frame a) (fun q => (z q).configuration.potential a)
    (fun q => ((B' q).metric 𝒟.metric (z q).time).wordValues p.shift (z q).configuration wd a) hsm with hFdef
  have h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t := fun _ _ _ _ h => h.1
  have hb : ∀ b, F.HasWeight (fun q => associatedConnection Lp ((z q).configuration.potential a))
      (fun q => ((B' q).metric 𝒟.metric (z q).time).wordValue p.shift (z q).configuration (wd b) a) 1 1 := fun b =>
    hasWeight_map (piLpProj _ b) (fun q => contDiffOn_associatedConnection Lp (hA q)) (fun q y i v => (hρN _ v b).symm) w2
  have hv : ∀ w, (w = .field ∨ ∃ i, w ∈ (p.word i).subwords) → F.HasWeight (fun q => associatedConnection Lp ((z q).configuration.potential a))
      (fun q => ((B' q).metric 𝒟.metric (z q).time).wordValue p.shift (z q).configuration w a) 1 1 := fun w hw => by
    obtain ⟨b, rfl⟩ := (hwd w).2 hw
    exact hb b
  have hself := ((Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP).2.2.1
  have hη : ∀ k, UniformContDiffBound ⊤ F.domain k fun q => 𝒟.perturbation (z q).time a := fun k =>
    ⟨K k, eventually_top.2 fun q => ⟨isOpen_ball, ((𝒟.isSmoothSection_perturbation _).1 a).mono hbU,
      ((hK _ (hz q).2.1).1 k).2⟩⟩
  have w3 := hasWeight_selfDualFieldStrength (F := F) hP hx hW hz h1 hF (fun _ => hbU) (hv _ (.inl rfl))
    (fun i => hv _ (.inr ⟨i, hself _⟩)) (fun q => (hK _ (hz q).2.1).2.1) hη
  have w4 : F.HasWeight (fun q => associatedConnection ρN ((z q).configuration.potential a)) (fun q => sumCovariantDerivSq ((𝒟.metric (z q).time).frame a)
      (associatedConnection ρN ((z q).configuration.potential a)) (((B' q).metric 𝒟.metric (z q).time).wordValues p.shift (z q).configuration wd a)) 3 2 := by
    refine hasWeight_tuple_of_forall (F := F) hρN hA fun b => hasWeight_congr ((Fact.out : SumCovariantDerivSqWeightOfOperatorSquareWeight) r s V P 0 hP Lp Lm Gp Sp Sneg hW
      ι F (fun q => (z q).configuration.potential a) h1 hF hA w1 _ (hb b) (hasWeight_adjointChiralCodiffOperator_deformationOperator (F := F) hP hp hW hz h1 hF
        (isCompact_closedBall x R) hRU (fun _ => ball_subset_closedBall)
        (fun i w hw => hv w (.inr ⟨i, hw⟩)) _ (hwd' b))) fun q y hy => ?_
    exact secondOrderCovariantOperator_tuple_apply hW.isSmoothOrthogonalAction_domain hW.isSkewAdjointRepresentation_domain hρN (hsm q) (hA q) ((hψ q).1.mono hbU) hy b
  obtain ⟨C, hC⟩ := hB w3 w4
  have hκ0 : 1 ≤ 1 + n * κ ^ 2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨κ₁, hκ₁⟩ := hC _ hκ0
  refine ⟨R, hR, hR1, hRU, C, K, max (max (1 + n * κ ^ 2) κ) (max E κ₁),
    hκ0.trans ((le_max_left _ _).trans (le_max_left _ _)), fun B₀ z₀ h₀ => ?_⟩
  let q : ι := ⟨(B₀, z₀), h₀⟩
  obtain ⟨b1, b2⟩ := hκ₁ q (ball x R) isOpen_ball subset_rfl fun y hy => (hψ q).2 y (hbU hy)
  obtain ⟨k1, -, k3⟩ := hK _ h₀.2.1
  obtain ⟨e1, e2⟩ := k3 B₀ z₀.configuration.potential h₀.1.isSmoothConfiguration.isConnection h₀.2.2.2.2.2.2.1 h₀.2.2.2.2.2.1
  refine ⟨fun k => (k1 k).1, (hψ q).1.mono hbU,
    fun N => estimateSystem_mono (b1 N) ((le_max_left _ _).trans (le_max_left _ _)), e1,
    e2.trans ((le_max_left _ _).trans (le_max_right _ _)), fun y hy =>
    ⟨((hψ q).2 y (hbU hy)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans (le_max_left _ _), (b2 y hy).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

instance instFactThickeningLocalEstimates
    [Fact LocalEnergyBoundsAlongPath] [Fact FieldSpinorJetDensityInequalities] [Fact SumCovariantDerivSqWeightOfOperatorSquareWeight] [Fact HasWeightWordSource] [Fact HasWeightMonotoneAndBoundedSections]
    [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact RepresentationBracketIdentities] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold]
    [Fact ExistsDiagonalRepresentation] : Fact LocalDifferentialInequalitySystem := ⟨localDifferentialInequalitySystem_holds⟩

end MonopoleEquations
