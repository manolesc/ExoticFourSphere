import MonopoleEquations.ThinTubeGluing.AdmissibleDomainGaugeNearModel
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationGaugeEquivalence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.CollarDomainCover
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

def WindingClassConsequences (δ₃ K δ R R' w : ℝ) (Φ : ℂ → MatterSpace) : Prop :=
  (HasWindingClass w R δ Φ ↔ HasWindingClass w R' δ Φ) ∧ (HasWindingClass 1 R δ Φ ∨ HasWindingClass (-1) R δ Φ) ∧ ¬ (HasWindingClass 1 R δ Φ ∧ HasWindingClass (-1) R δ Φ) ∧
  (∀ δ', δ ≤ δ' → δ' ≤ δ₃ → (HasWindingClass w R δ Φ ↔ HasWindingClass w R δ' Φ)) ∧
  (HasWindingClass w R δ Φ → HasWindingClass (-w) R δ fun u => bifundamentalSumConj (Φ u)) ∧ (∀ u, framedDistSeedOrbit (complexEmbedding u) (bifundamentalSumConj (Φ u)) = framedDistSeedOrbit (complexEmbedding u) (Φ u)) ∧
  (∀ (J : ℝ) (g : RealFourSpace → GaugeAmbientAlgebra 2 2), R ^ (3 / 2 : ℝ) < J → IsSmoothUnitaryOn g (tube J) → HasWindingClass w R δ Φ →
    HasWindingClass w R δ fun u => bifundamentalDoubletFirstRep.groupAction (g (complexEmbedding u)) (Φ u)) ∧
  ∀ Φ' : ℂ → MatterSpace, ContinuousOn Φ' {u | ‖u‖ = R} → (∀ u, ‖u‖ = R → framedDistSeedOrbit (complexEmbedding u) (Φ' u) < δ / K ∧ ‖Φ' u - Φ u‖ < δ / K) →
    HasWindingClass w R δ Φ → HasWindingClass w R δ Φ'

def WindingClassOnAnnulus (δ₃ K : ℝ) : Prop := ∀ δ > 0, δ ≤ δ₃ → ∀ (R R' w : ℝ) (Φ : ℂ → MatterSpace), 0 < R → R ≤ R' → IsSign w →
  ContinuousOn Φ {u | R ≤ ‖u‖ ∧ ‖u‖ ≤ R'} → (∀ u, R ≤ ‖u‖ → ‖u‖ ≤ R' → framedDistSeedOrbit (complexEmbedding u) (Φ u) < δ / K) →
  WindingClassConsequences δ₃ K δ R R' w Φ

theorem exists_windingClassOnAnnulus [h : Fact WindingClassProperties] : ∃ δ₃ > 0, ∃ K ≥ (1 : ℝ), WindingClassOnAnnulus δ₃ K := h.out

theorem hasWindingClass_congr {w R δ : ℝ} {Φ Φ' : ℂ → MatterSpace} (hR : 0 ≤ R) (h : ∀ u, ‖u‖ = R → Φ' u = Φ u)
    (hc : HasWindingClass w R δ Φ) : HasWindingClass w R δ Φ' := by
  obtain ⟨g, hg, hu, hb, hw⟩ := hc
  refine ⟨g, hg, hu, fun θ hθ => ?_, hw⟩
  rw [h _ (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR])]
  exact hb θ hθ

theorem proj_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem threeHalvesRadius_complexEmbedding_of_norm_eq [Fact CoverCoordinateDeckProperties] {ρ : ℝ} (hρ : 1 < ρ) {u : ℂ} (hu : ‖u‖ = (ρ - 1) ^ (2 / 3 : ℝ)) :
    threeHalvesRadius (complexEmbedding u) = ρ - 1 := by
  rw [((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 (complexEmbedding u)).1, proj_complexEmbedding, hu, ← Real.rpow_mul (by linarith)]
  norm_num

theorem conjFactor_diagonalGaugeElement_snd_snd (p q : ℍ) : GaugeAmbientAlgebra.conjFactor 0 (diagonalGaugeElement p q).2.2 = (diagonalGaugeElement p q).2.2 := by
  refine Prod.ext rfl (funext fun c => ?_)
  simp only [diagonalGaugeElement, GaugeAmbientAlgebra.conjFactor]
  split_ifs <;> simp

theorem conjFactor_one [Fact ConjFactorIsAutomorphism] : GaugeAmbientAlgebra.conjFactor (0 : Fin 2) (1 : GaugeAmbientAlgebra 2 2) = 1 :=
  ((Fact.out : ConjFactorIsAutomorphism) 2 2 0).2.2.1

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem conjFactor_chosenLift_self_snd_snd [Fact ConjFactorIsAutomorphism] (x : RealFourSpace) : GaugeAmbientAlgebra.conjFactor 0 (T.chosenLift x x).2.2 = (T.chosenLift x x).2.2 := by
  unfold TubeCoveringChart.chosenLift
  split_ifs with h
  · obtain ⟨W, hL, hx⟩ := h.choose_spec
    rw [hL.diagonal x hx]; exact conjFactor_diagonalGaugeElement_snd_snd _ _
  · exact conjFactor_one

theorem pullbackConfig_chargeConj_snd [Fact ConjFactorIsAutomorphism] [Fact RepsHaveConjFactorLift] (c : Configuration 𝒜 2 2 RepresentationSpace) (x : RealFourSpace) :
    (T.pullbackConfig (c.chargeConj 0 bifundamentalSumConj) x).snd = bifundamentalSumConj (T.pullbackConfig c x).snd := by
  show bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (bifundamentalSumConj (c.matterField (T.chartIndex x) (T.chartCoord x))) = bifundamentalSumConj (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c.matterField (T.chartIndex x) (T.chartCoord x)))
  exact (ChargeConjugationSymmetry.lift_positiveAction_apply_of_conjFactor_eq (Fact.out : RepsHaveConjFactorLift).2.1 _ (conjFactor_chosenLift_self_snd_snd T x) _).symm
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)

theorem continuous_complexEmbedding [Fact CoverCoordinateDeckProperties] : Continuous complexEmbedding := by
  have h8 : ∀ u, ofCoords u 0 0 = complexEmbedding u := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.1
  have h10 : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2 := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.1
  have : complexEmbedding = fun u => ofCoords u 0 0 := funext fun u => (h8 u).symm
  rw [this]
  show Continuous ((fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2) ∘ fun u : ℂ => (u, (0 : ℝ), (0 : ℝ)))
  exact h10.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuousOn_pullbackConfig_snd_complexEmbedding [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackOperatorProperties] [Fact LocalNotionsUnivIffAndRestrict] (hd : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : S.metric.IsSmoothConfiguration c) (hρ : 2 < ρ) :
    ContinuousOn (fun u => (T.pullbackConfig c (complexEmbedding u)).snd) {u | ‖u‖ = (ρ - 1) ^ (2 / 3 : ℝ)} := by
  have h1 : ContinuousOn (fun u => T.pullbackConfig c (complexEmbedding u)) {u | ‖u‖ = (ρ - 1) ^ (2 / 3 : ℝ)} :=
    (contDiffOn_pullbackConfig T hd hc).continuousOn.comp continuous_complexEmbedding.continuousOn fun u hu => by
      show threeHalvesRadius (complexEmbedding u) < ρ; rw [threeHalvesRadius_complexEmbedding_of_norm_eq (by linarith) hu]; linarith
  exact (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).continuous.comp_continuousOn h1

theorem framedDistSeedOrbit_lt_of_mem_nearSeedDomain [Fact CoverCoordinateDeckProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact LocalNotionsUnivIffAndRestrict] [Fact AtlasPropertiesHold] (hd : B.HasDiagonalTransitions)
    (hN : B.NormalizesImagIOn Ω) (hρ : 2 < ρ) (hτ : ∀ p, ρ - 2 ≤ T.radius p → 0 ≤ S.depth p) {δ : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : c ∈ S.nearSeedDomain δ) {u : ℂ} (hu : ‖u‖ = (ρ - 1) ^ (2 / 3 : ℝ)) :
    framedDistSeedOrbit (complexEmbedding u) (T.pullbackConfig c (complexEmbedding u)).snd < δ := by
  set x := complexEmbedding u
  have hsx : threeHalvesRadius x = ρ - 1 := threeHalvesRadius_complexEmbedding_of_norm_eq (by linarith) hu
  have hx : x ∈ tube ρ := by show threeHalvesRadius x < ρ; linarith
  have hsp := (Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B S.metric Ω L ρ T hd
  set b := 𝒜.chartIndex (T.coveringMap x)
  have hmem : T.coveringMap x ∈ (𝒜.chart b).source := (PinnedPerturbation.finiteAtlas_properties 𝒜).mem_chart_chartIndex_source _
  obtain ⟨k, W, hL, hxW⟩ := hsp.1 b x ⟨hx, hmem⟩
  have h2 := (hsp.2 b W k hL).2 x hxW univ isOpen_univ trivial
  have hpc := h2.1 c (isSmoothConfigurationOver_univ hc.1)
  have hdS := (h2.2.2.2.2.2.2 (by rw [hsx]; linarith) hN).2 (c.matterField b (𝒜.chart b (T.coveringMap x)))
  have hs : (T.pullbackConfig c x).snd = bifundamentalDoubletFirstRep.positiveAction (k x) (c.matterField b (𝒜.chart b (T.coveringMap x))) := by rw [hpc]; rfl
  rw [hs, hdS]
  refine hc.2 b _ ⟨(𝒜.chart b).map_source hmem, ?_⟩
  show 0 ≤ S.depth ((𝒜.chart b).symm (𝒜.chart b (T.coveringMap x)))
  rw [(𝒜.chart b).left_inv hmem]
  apply hτ
  rw [((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).1 x hx, hsx]; linarith

theorem norm_snd_le_norm (v : FieldSpace) : ‖v.snd‖ ≤ ‖v‖ := by
  have := WithLp.prod_norm_sq_eq_of_L2 v
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [sq_nonneg ‖v.fst‖])
end
end MonopoleEquations.CollarDomainCover
