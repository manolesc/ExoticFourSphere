import MonopoleEquations.ThinTubeGluing.ConjugatedConfiguration
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SeedOrbitConjugation
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem fieldSpace_ext {u w : FieldSpace} (h1 : u.fst = w.fst) (h2 : u.snd = w.snd) : u = w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem fieldGaugeTransform_one (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : fieldGaugeTransform e (fun _ => 1) c x = c x := by
  refine fieldSpace_ext ?_ ?_
  · exact gaugeTransform_one e (potentialPart c) x
  · exact groupAction_one _

theorem one_mem_ineffectiveKernel : (1 : GaugeAmbientAlgebra 2 2) ∈ DeckPeriodicTubeSolutions.ineffectiveKernel := ⟨one_mem _, MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_one⟩

theorem toBranchedFrame_snd (y : Fin 4 → ℝ) (u : ℂ) : (toBranchedFrame y hyperbolicProductSeed u).snd =
    bifundamentalDoubletFirstRep.quaternionMul (branchedFrameChange y u).1 (bifundamentalDoubletFirstRep.groupAction (branchedFrameChange y u).2.2 firstRepBasePointAtOne) := by
  simp only [toBranchedFrame, toBranchedFrameVariation, WithLp.add_snd]
  rw [show (WithLp.snd (WithLp.toLp 2 ((WithLp.toLp 2 ![(-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) •
    torusVector ((3 / 2 : ℝ) • y), 0, (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusVector ((3 / 2 : ℝ) • y), 0] : CotangentTensor GaugeAlgebra),
    (0 : MatterSpace))) : MatterSpace) = 0 from rfl, add_zero]
  rfl

theorem involution_branchedFrameChange_snd_snd (y : Fin 4 → ℝ) (u : ℂ) : prodStarSnd (branchedFrameChange y u).2.2 = (branchedFrameChange (negLastTwoCoords y) u).2.2 := by
  have hn : ∀ z : Fin 4 → ℝ, negLastTwoCoords (-z) = -negLastTwoCoords z := fun z => by
    first
    | rw [← neg_one_smul ℝ z, negLastTwoCoords_smul, neg_one_smul]
    | (funext i; simp [negLastTwoCoords])
    | simp [negLastTwoCoords]
  first
  | simp only [branchedFrameChange, rotationLift, involution_torusExp, negLastTwoCoords_smul, hn]
  | simp [branchedFrameChange, rotationLift, involution_torusExp, negLastTwoCoords_smul, hn]

theorem quaternionMul_quaternionMul (a b : ℍ) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) = bifundamentalDoubletFirstRep.quaternionMul (a * b) v := by
  rw [MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_mul]; rfl

theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  have h : ‖quaternionExpJ a‖ * ‖quaternionExpJ a‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    rw [Quaternion.normSq_def']; simp [quaternionExpJ, quaternionMk, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (quaternionExpJ a)]

theorem quaternionMul_involution_of_eq_groupAction_quaternionMul {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {p₁ p₂ : ℍ} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hN : NormalizesImagI (star p₂ * p₁)) {k₂ g Hx G₂ : GaugeAmbientAlgebra 2 2} (hk : k₂ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hH : Hx ∈ unitary (GaugeAmbientAlgebra 2 2)) (hG : G₂ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hk₂ : prodStarSnd k₂ = k₂)
    (e0 : bifundamentalDoubletFirstRep.quaternionMul p₁ (bifundamentalDoubletFirstRep.groupAction k₂ (bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne)) = bifundamentalDoubletFirstRep.groupAction Hx (bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.groupAction G₂ firstRepBasePointAtOne))) :
    bifundamentalDoubletFirstRep.quaternionMul p₁ (bifundamentalDoubletFirstRep.groupAction k₂ (bifundamentalDoubletFirstRep.groupAction (prodStarSnd g) firstRepBasePointAtOne)) = bifundamentalDoubletFirstRep.groupAction (prodStarSnd Hx) (bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.groupAction (prodStarSnd G₂) firstRepBasePointAtOne)) := by
  have e1 : bifundamentalDoubletFirstRep.quaternionMul (star p₂ * p₁) (bifundamentalDoubletFirstRep.groupAction (k₂ * g) firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction (Hx * G₂) firstRepBasePointAtOne := by
    calc bifundamentalDoubletFirstRep.quaternionMul (star p₂ * p₁) (bifundamentalDoubletFirstRep.groupAction (k₂ * g) firstRepBasePointAtOne)
        = bifundamentalDoubletFirstRep.quaternionMul (star p₂) (bifundamentalDoubletFirstRep.quaternionMul p₁ (bifundamentalDoubletFirstRep.groupAction k₂ (bifundamentalDoubletFirstRep.groupAction g firstRepBasePointAtOne))) := by rw [quaternionMul_quaternionMul, groupAction_groupAction]
      _ = bifundamentalDoubletFirstRep.quaternionMul (star p₂) (bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.groupAction Hx (bifundamentalDoubletFirstRep.groupAction G₂ firstRepBasePointAtOne))) := by rw [e0, ← quaternionMul_groupAction_comm]
      _ = bifundamentalDoubletFirstRep.groupAction (Hx * G₂) firstRepBasePointAtOne := by rw [quaternionMul_quaternionMul, (star_mul_self_and_mul_star_of_norm_eq_one hp₂).1, quaternionMul_one, groupAction_groupAction]
  have hn : ‖star p₂ * p₁‖ = 1 := by rw [norm_mul, norm_star, hp₁, hp₂, one_mul]
  have t := quaternionMul_involution_of_eq_groupAction hT hn hN (mul_mem hk hg) (mul_mem hH hG) e1
  rw [involution_mul, involution_mul, hk₂] at t
  calc bifundamentalDoubletFirstRep.quaternionMul p₁ (bifundamentalDoubletFirstRep.groupAction k₂ (bifundamentalDoubletFirstRep.groupAction (prodStarSnd g) firstRepBasePointAtOne))
      = bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.quaternionMul (star p₂ * p₁) (bifundamentalDoubletFirstRep.groupAction (k₂ * prodStarSnd g) firstRepBasePointAtOne)) := by
        rw [quaternionMul_quaternionMul, ← mul_assoc, (star_mul_self_and_mul_star_of_norm_eq_one hp₂).2, one_mul, groupAction_groupAction]
    _ = bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.groupAction (prodStarSnd Hx * prodStarSnd G₂) firstRepBasePointAtOne) := by rw [t]
    _ = bifundamentalDoubletFirstRep.groupAction (prodStarSnd Hx) (bifundamentalDoubletFirstRep.quaternionMul p₂ (bifundamentalDoubletFirstRep.groupAction (prodStarSnd G₂) firstRepBasePointAtOne)) := by rw [← groupAction_groupAction, quaternionMul_groupAction_comm]

end SeedOrbitConjugation
open SeedOrbitConjugation PlanarFieldEquations DeckPeriodicTubeSolutions

theorem pullbackConfig_conjConfiguration_eq_of_isRealization [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact FrameChangeActionProperties] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice}
    {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ) (hStd : T.IsAdapted) {R : ℝ} (hR : 1 ≤ R) {y : Fin 4 → ℝ} {H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    {c₀ : Configuration 𝒜 2 2 RepresentationSpace} (hRea : T.IsRealization y R H c₀) {x : RealFourSpace} (hx : x ∈ tube ρ) (hRx : R < threeHalvesRadius x) :
    T.pullbackConfig (conjConfiguration c₀) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => prodStarSnd (H x)) (pullback (toBranchedFrame (negLastTwoCoords y) hyperbolicProductSeed)) x := by
  have hD := hStd.admissible.hasDiagonalTransitions
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hD
  have hSpec := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hD
  obtain ⟨-, -, -, -, -, -, -, -, -, htor, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hsrc : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec
  have hex : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W := hSpec.1 (T.chartIndex x) x ⟨hx, hsrc⟩
  have hlf : T.chosenLift x = hex.choose := by rw [TubeCoveringChart.chosenLift, dif_pos hex]
  obtain ⟨W, hLift, hxW⟩ := hex.choose_spec
  rw [← hlf] at hLift
  have hW := hSpec.2 (T.chartIndex x) W (T.chosenLift x) hLift
  have hNI : NormalizesImagI (star (spinFrameChange (planeComplexCoord x)).1 * (T.chosenLift x x).1) :=
    ((hW.2 x hxW univ isOpen_univ (mem_univ _)).2.2.2.2.2.2 (lt_of_le_of_lt hR hRx) hStd.admissible.normalizesImagIOn).1
  have hyUO : T.chartCoord x ∈ 𝒜.chartTargetOver (T.farZone R) (T.chartIndex x) := by
    refine ⟨(𝒜.chart (T.chartIndex x)).map_source hsrc, ?_⟩
    show R < T.radius ((𝒜.chart (T.chartIndex x)).symm ((𝒜.chart (T.chartIndex x)) (T.coveringMap x)))
    rw [(𝒜.chart (T.chartIndex x)).left_inv hsrc, hTop.1 x hx]; exact hRx
  obtain ⟨g, hg, hΦg⟩ := exists_unitary_matterField_eq_groupAction_basePoint hRea.seed_on_farZone (T.chartIndex x) hyUO
  have hpull := hRea.pullbackConfig_eq x hx hRx
  have hku := fst_mem_unitary_and_gaugePart_mem_unitary (hLift.transition.mem_unitary x hxW)
  have hdiagW : ∀ z ∈ W, prodStarSnd (SpinGaugeMonoid.gaugePart (T.chosenLift x) z) = SpinGaugeMonoid.gaugePart (T.chosenLift x) z := fun z hz => by
    rw [SpinGaugeMonoid.gaugePart, hLift.diagonal z hz]; exact prodStarSnd_diagonal_one _
  refine fieldSpace_ext ?_ ?_
  · have h1 : (T.pullbackConfig (conjConfiguration c₀) x).fst = tensorConj (T.pullbackConfig c₀ x).fst :=
      (tensorConj_transitionPotential _ _ _ _ _ (Filter.eventually_of_mem (hW.1.mem_nhds hxW) hdiagW)).symm
    rw [h1, hpull]
    show tensorConj (gaugeTransform branchedCoverMetric.orthonormalFrame H (potentialPart (pullback (toBranchedFrame y hyperbolicProductSeed))) x) =
      gaugeTransform branchedCoverMetric.orthonormalFrame (fun x => prodStarSnd (H x)) (potentialPart (pullback (toBranchedFrame (negLastTwoCoords y) hyperbolicProductSeed))) x
    rw [tensorConj_gaugeTransform]
    congr 1
    funext z
    exact (toBranchedFrame_negLastTwoCoords_fst y (planeComplexCoord z)).symm
  · have e0 := congrArg WithLp.snd hpull
    change bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c₀.matterField (T.chartIndex x) (T.chartCoord x)) = bifundamentalDoubletFirstRep.groupAction (H x) (toBranchedFrame y hyperbolicProductSeed (planeComplexCoord x)).snd at e0
    show bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (seedOrbitConj (c₀.matterField (T.chartIndex x) (T.chartCoord x))) =
      bifundamentalDoubletFirstRep.groupAction (prodStarSnd (H x)) (toBranchedFrame (negLastTwoCoords y) hyperbolicProductSeed (planeComplexCoord x)).snd
    rw [toBranchedFrame_snd] at e0 ⊢
    rw [hΦg] at e0 ⊢
    rw [seedOrbitConj_groupAction_basePoint hT hg, ← involution_branchedFrameChange_snd_snd]
    exact quaternionMul_involution_of_eq_groupAction_quaternionMul hT (norm_eq_one_of_mem_unitary hku.1) (norm_quaternionExpJ _) hNI hku.2 hg (hRea.isDeckGaugeIntertwiner.isSmoothUnitaryOn.mem_unitary x hx) (htor _ _)
      (hdiagW x hxW) e0

theorem realizationExistsAndSymmetric [Fact SeedCompatibleOnTube] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact FrameChangeActionProperties] : RealizationExistsAndSymmetric := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hStd R hR
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hStd.admissible.hasDiagonalTransitions
  have hOpen : IsOpen (T.farZone R) := isOpen_lt continuous_const hTop.2.2.1
  have hOΩ : T.farZone R ⊆ Ω := fun p hp => hStd.farZone_one_subset (show 1 < T.radius p from lt_of_le_of_lt hR hp)
  have hseed := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T hStd.admissible hStd.locallyConstant_and_cutoff_eq_zero
  refine ⟨⟨fun _ => 1, ⟨fun a => seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a), fun _ _ => firstRepBasePointAtOne⟩, ?_⟩, ?_⟩
  · refine ⟨⟨⟨contDiffOn_const, fun _ _ => one_mem _⟩, 1, one_mem_ineffectiveKernel, 1, one_mem_ineffectiveKernel, fun x _ => ?_⟩,
      isLocallySeedEquivalent_seedConfiguration hOpen hOΩ hseed.1, fun x hx hRx => ?_⟩
    · simp [DeckPeriodicTubeSolutions.screwMotionLift]
    · rw [fieldGaugeTransform_one]; exact hseed.2.1 x hx (lt_of_le_of_lt hR hRx)
  · intro y _ H c₀ hRea
    refine ⟨fun x => prodStarSnd (H x), conjConfiguration c₀, ?_, ?_, fun x hx hRx => pullbackConfig_conjConfiguration_eq_of_isRealization hT T hStd hR hRea hx hRx⟩
    · obtain ⟨γ, hγ, γ', hγ', h⟩ := hRea.isDeckGaugeIntertwiner.exists_kernel_intertwining
      refine ⟨isSmoothUnitaryOn_involution hRea.isDeckGaugeIntertwiner.isSmoothUnitaryOn, γ, hγ, γ', hγ', fun x hx => ⟨?_, ?_⟩⟩
      · have := congrArg prodStarSnd (h x hx).1
        rwa [involution_mul, involution_mul, involution_mul, involution_eq_self_of_mem_ineffectiveKernel hγ, involution_screwMotionLift, involution_typeIsotropy] at this
      · have := congrArg prodStarSnd (h x hx).2
        rwa [involution_mul, involution_eq_self_of_mem_ineffectiveKernel hγ'] at this
    · exact isLocallySeedEquivalent_conjConfiguration hT hRea.seed_on_farZone hStd.admissible.hasDiagonalTransitions fun a b x hx => hStd.admissible.normalizesImagIOn a b x ⟨hx.1, hx.2.1, hOΩ hx.2.2⟩

instance instFactExistsRealization [Fact SeedCompatibleOnTube] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties]
    [Fact FrameChangeActionProperties] : Fact RealizationExistsAndSymmetric := ⟨realizationExistsAndSymmetric⟩

end MonopoleEquations
