import MonopoleEquations.ThinTubeGluing.WindingClassOnAnnulus
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)

theorem sub_one_rpow_two_thirds_pos {ρ : ℝ} (hρ : 2 < ρ) : 0 < (ρ - 1) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _

theorem sub_one_rpow_two_thirds_rpow_three_halves {ρ : ℝ} (hρ : 2 < ρ) : ((ρ - 1) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ρ - 1 := by
  rw [← Real.rpow_mul (by linarith)]; norm_num

theorem windingClassBounds_of_mem_nearSeedDomain [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] [Fact TubeChartPullbackOperatorProperties]
    {δ₃ K : ℝ} (hcls : WindingClassOnAnnulus δ₃ K) (hd : B.HasDiagonalTransitions) (hN : B.NormalizesImagIOn Ω) (hρ : 2 < ρ)
    (hτ : ∀ p, ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) {δc δ : ℝ} (hδc : 0 < δc) (hδc3 : δc ≤ δ₃) (hδ : δ ≤ δc / K)
    {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : c ∈ S.nearSeedDomain δ) {w : ℝ} (hw : IsSign w) :
    WindingClassConsequences δ₃ K δc ((ρ - 1) ^ (2 / 3 : ℝ)) ((ρ - 1) ^ (2 / 3 : ℝ)) w (fun u => (T.pullbackConfig c (complexEmbedding u)).snd) :=
  hcls δc hδc hδc3 ((ρ - 1) ^ (2 / 3 : ℝ)) ((ρ - 1) ^ (2 / 3 : ℝ)) w (fun u => (T.pullbackConfig c (complexEmbedding u)).snd)
    (sub_one_rpow_two_thirds_pos hρ) le_rfl hw ((continuousOn_pullbackConfig_snd_complexEmbedding T hd hc.1 hρ).mono fun u hu => le_antisymm hu.2 hu.1)
    fun u h1 h2 => (framedDistSeedOrbit_lt_of_mem_nearSeedDomain T hd hN hρ hτ hc (le_antisymm h2 h1)).trans_le hδ

theorem isAdmissibleDomain_hasClassOnCircle [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] [Fact TubeChartPullbackOperatorProperties]
    [Fact BundleCocyclesOrthogonal] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact FieldEquationTransitionCovariance]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (hstd : T.IsAdapted) {δ₃ K : ℝ} (hcls : WindingClassOnAnnulus δ₃ K) (hK : 1 ≤ K)
    (hρ : 2 < ρ) (hτ : ∀ p, ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) (hτΩ : {p | 0 ≤ S.depth p} ⊆ Ω) {δc δ : ℝ}
    (hδc : 0 < δc) (hδc3 : δc ≤ δ₃) (hδ : δ ≤ δc / K) {w : ℝ} (hw : IsSign w) :
    S.metric.IsAdmissibleDomain {c | c ∈ S.nearSeedDomain δ ∧ T.HasClassOnCircle w (ρ - 1) δc c} := by
  have hd := hstd.admissible.hasDiagonalTransitions
  have hN := hstd.admissible.normalizesImagIOn
  have hcl : IsClosed {p | 0 ≤ S.depth p} := isClosed_le continuous_const hstd.admissible.contMDiff_depth.continuous
  have hdom := isAdmissibleDomain_isNearSeedOrbit hT S hd hN hcl hτΩ δ
  constructor
  · intro t c c' hz hc hg
    have h1 := (hdom.mem_of_isGaugeEquivalent t c c' ⟨trivial, hz.2.1⟩ hc hg).2
    obtain ⟨-, g, hgG, hpc⟩ := exists_pullbackConfig_eq_of_gaugeEquivalent T hd hc hg
    refine ⟨trivial, h1, ?_⟩
    have := (windingClassBounds_of_mem_nearSeedDomain T hcls hd hN hρ hτ hδc hδc3 hδ hz.2.1 hw).2.2.2.2.2.2.1 ρ (T.pullbackGauge g)
      (by rw [sub_one_rpow_two_thirds_rpow_three_halves hρ]; linarith) (isSmoothUnitaryOn_pullbackGauge T hd hgG) hz.2.2
    refine hasWindingClass_congr (sub_one_rpow_two_thirds_pos hρ).le (fun u hu => ?_) this
    have hx : complexEmbedding u ∈ tube ρ := by show threeHalvesRadius (complexEmbedding u) < ρ; rw [threeHalvesRadius_complexEmbedding_of_norm_eq (by linarith) hu]; linarith
    show (T.pullbackConfig c' (complexEmbedding u)).snd = bifundamentalDoubletFirstRep.groupAction (T.pullbackGauge g (complexEmbedding u)) (T.pullbackConfig c (complexEmbedding u)).snd
    rw [hpc _ hx]; rfl
  · intro z hz hcfg
    obtain ⟨K₁, ε₁, hε₁, hK₁⟩ := hdom.exists_nhds_subset z ⟨trivial, hz.2.1⟩ hcfg
    set μ := δc / K
    have hμ : 0 < μ := div_pos hδc (by linarith)
    refine ⟨K₁, min ε₁ (μ ^ 2 / 2), lt_min hε₁ (by positivity), fun z' hc' ht hj => ⟨trivial, ?_⟩⟩
    have hj1 : ∀ a, ∀ y ∈ K₁.compactPiece a, jetNormSq 1 (z'.2.potential a - z.2.potential a) y < ε₁ ∧ jetNormSq 1 (z'.2.matterField a - z.2.matterField a) y < ε₁ :=
      fun a y hy => ⟨(hj a y hy).1.trans_le (min_le_left _ _), (hj a y hy).2.trans_le (min_le_left _ _)⟩
    have hj2 : ∀ a, ∀ y ∈ K₁.compactPiece a, jetNormSq 1 (z'.2.potential a - z.2.potential a) y < μ ^ 2 / 2 ∧
        jetNormSq 1 (z'.2.matterField a - z.2.matterField a) y < μ ^ 2 / 2 :=
      fun a y hy => ⟨(hj a y hy).1.trans_le (min_le_right _ _), (hj a y hy).2.trans_le (min_le_right _ _)⟩
    have hd' : z'.2 ∈ S.nearSeedDomain δ := (hK₁ z' hc' (ht.trans_le (min_le_left _ _)) hj1).2
    refine ⟨hd', (windingClassBounds_of_mem_nearSeedDomain T hcls hd hN hρ hτ hδc hδc3 hδ hz.2.1 hw).2.2.2.2.2.2.2 _ (continuousOn_pullbackConfig_snd_complexEmbedding T hd hc' hρ)
      (fun u hu => ⟨(framedDistSeedOrbit_lt_of_mem_nearSeedDomain T hd hN hρ hτ hd' hu).trans_le hδ, ?_⟩) hz.2.2⟩
    have hx : complexEmbedding u ∈ tube ρ := by show threeHalvesRadius (complexEmbedding u) < ρ; rw [threeHalvesRadius_complexEmbedding_of_norm_eq (by linarith) hu]; linarith
    have hsq := sq_norm_sub_pullbackConfig_lt_of_jetNormSq_lt T hd hcfg hc' K₁ hj2 hx
    have hn : ‖T.pullbackConfig z'.2 (complexEmbedding u) - T.pullbackConfig z.2 (complexEmbedding u)‖ < μ :=
      (abs_lt_of_sq_lt_sq' (by linarith) hμ.le).2
    calc ‖(T.pullbackConfig z'.2 (complexEmbedding u)).snd - (T.pullbackConfig z.2 (complexEmbedding u)).snd‖
        = ‖(T.pullbackConfig z'.2 (complexEmbedding u) - T.pullbackConfig z.2 (complexEmbedding u)).snd‖ := by rw [WithLp.sub_snd]
      _ ≤ _ := norm_snd_le_norm _
      _ < μ := hn

theorem conjFactor_gaugePart_liftedTransition (hd : B.HasDiagonalTransitions) : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor 0 (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x :=
  fun a a' x hx => by
    show GaugeAmbientAlgebra.conjFactor 0 (B.liftedTransition a a' x).2.2 = (B.liftedTransition a a' x).2.2
    rw [hd a a' x hx]; exact conjFactor_diagonalGaugeElement_snd_snd _ _

theorem chargeConj_mem_nearSeedDomain [Fact ConjFactorIsAutomorphism] [Fact RepsHaveConjFactorLift] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (hd : B.HasDiagonalTransitions)
    {δ : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : c ∈ S.nearSeedDomain δ) : c.chargeConj 0 bifundamentalSumConj ∈ S.nearSeedDomain δ :=
  ⟨ChargeConjugationSymmetry.isSmoothConfiguration_chargeConj (Fact.out : ConjFactorIsAutomorphism) (Fact.out : RepsHaveConjFactorLift).2.1 (conjFactor_gaugePart_liftedTransition hd) hc.1, fun a x hx => by
    show distSeedOrbit (bifundamentalSumConj (c.matterField a x)) < δ
    rw [(hT.distSeedOrbit_invariant _).2.1]; exact hc.2 a x hx⟩

theorem hasClassOnCircle_one_iff_not_neg_one [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] [Fact TubeChartPullbackOperatorProperties]
    {δ₃ K : ℝ} (hcls : WindingClassOnAnnulus δ₃ K) (hd : B.HasDiagonalTransitions) (hN : B.NormalizesImagIOn Ω) (hρ : 2 < ρ)
    (hτ : ∀ p, ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) {δc δ : ℝ} (hδc : 0 < δc) (hδc3 : δc ≤ δ₃) (hδ : δ ≤ δc / K)
    {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : c ∈ S.nearSeedDomain δ) : T.HasClassOnCircle 1 (ρ - 1) δc c ↔ ¬ T.HasClassOnCircle (-1) (ρ - 1) δc c := by
  have hA := windingClassBounds_of_mem_nearSeedDomain T hcls hd hN hρ hτ hδc hδc3 hδ hc (w := 1) (Or.inl rfl)
  exact ⟨fun h1 h2 => hA.2.2.1 ⟨h1, h2⟩, fun h => hA.2.1.resolve_right h⟩

theorem hasClassOnCircle_chargeConj_iff [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] [Fact TubeChartPullbackOperatorProperties]
    [Fact ConjFactorIsAutomorphism] [Fact RepsHaveConjFactorLift]
    {δ₃ K : ℝ} (hcls : WindingClassOnAnnulus δ₃ K) (hd : B.HasDiagonalTransitions) (hN : B.NormalizesImagIOn Ω) (hρ : 2 < ρ)
    (hτ : ∀ p, ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) {δc δ : ℝ} (hδc : 0 < δc) (hδc3 : δc ≤ δ₃) (hδ : δ ≤ δc / K)
    {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : c ∈ S.nearSeedDomain δ) :
    T.HasClassOnCircle 1 (ρ - 1) δc (c.chargeConj 0 bifundamentalSumConj) ↔ T.HasClassOnCircle (-1) (ρ - 1) δc c := by
  have hΦ : (fun u => (T.pullbackConfig (c.chargeConj 0 bifundamentalSumConj) (complexEmbedding u)).snd) = fun u => bifundamentalSumConj ((T.pullbackConfig c (complexEmbedding u)).snd) :=
    funext fun u => pullbackConfig_chargeConj_snd T c _
  have hA := windingClassBounds_of_mem_nearSeedDomain T hcls hd hN hρ hτ hδc hδc3 hδ hc (w := -1) (Or.inr rfl)
  unfold TubeCoveringChart.HasClassOnCircle
  rw [hΦ]
  constructor
  · intro h
    have hB := hcls δc hδc hδc3 _ _ 1 (fun u => bifundamentalSumConj ((T.pullbackConfig c (complexEmbedding u)).snd)) (sub_one_rpow_two_thirds_pos hρ) le_rfl (Or.inl rfl)
      (bifundamentalSumConj.continuous.comp_continuousOn ((continuousOn_pullbackConfig_snd_complexEmbedding T hd hc.1 hρ).mono fun u hu => le_antisymm hu.2 hu.1))
      (fun u h1 h2 => by
        rw [hA.2.2.2.2.2.1 u]; exact (framedDistSeedOrbit_lt_of_mem_nearSeedDomain T hd hN hρ hτ hc (le_antisymm h2 h1)).trans_le hδ)
    refine hasWindingClass_congr (sub_one_rpow_two_thirds_pos hρ).le (fun u _ => ?_) (hB.2.2.2.2.1 h)
    have hi := (Fact.out : RepsHaveConjFactorLift).2.1.mul_self_eq_one
    exact (congrArg (fun L : MatterSpace →L[ℝ] MatterSpace => L ((T.pullbackConfig c (complexEmbedding u)).snd)) hi).symm
  · intro h
    have := hA.2.2.2.2.1 h
    rwa [neg_neg] at this
end
end MonopoleEquations.CollarDomainCover
