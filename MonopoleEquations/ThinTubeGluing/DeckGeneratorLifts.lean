import MonopoleEquations.ThinTubeGluing.TransitionPotentialBasics
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1

theorem threeHalvesRadius_deckTransform_and_continuous [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x) ∧
    ∀ a b, Continuous (L.deckTransform a b) := by
  obtain ⟨-, -, -, -, hs, hc, -⟩ := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L
  exact ⟨fun a b x => (hs a b x).1, fun a b => (hc a b).1.continuous⟩

theorem deckTransform_mem_tube [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) :
    L.deckTransform a b x ∈ tube ρ := by
  simp only [tube, mem_ofPred_eq] at hx ⊢; rw [(threeHalvesRadius_deckTransform_and_continuous L).1]; exact hx

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem coveringMap_deckTransform [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) : T.coveringMap (L.deckTransform a b x) = T.coveringMap x :=
  ((T.eq_iff_exists_deckTransform x hx _ (deckTransform_mem_tube hx a b)).2 ⟨a, b, rfl⟩).symm

theorem coveringMap_mem_chart_chartIndex_source (x : RealFourSpace) : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec

theorem exists_diagonalLift_chosenLift [Fact TubeChartPullbackViaAnyLift] (hD : B.HasDiagonalTransitions) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    ∃ W, T.DiagonalLift (T.chartIndex x) W (T.chosenLift x) ∧ x ∈ W := by
  have h : ∃ k W, T.DiagonalLift (T.chartIndex x) W k ∧ x ∈ W :=
    ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).1 (T.chartIndex x) x ⟨hx, coveringMap_mem_chart_chartIndex_source T x⟩
  simp only [TubeCoveringChart.chosenLift, dif_pos h]
  exact h.choose_spec

theorem isOpen_of_diagonalLift [Fact TubeChartPullbackViaAnyLift] (hD : B.HasDiagonalTransitions) {b W k} (hL : T.DiagonalLift b W k) : IsOpen W :=
  (((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL).1

theorem diagonalLift_deck_preimage [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] (d : RealFourSpace → RealFourSpace) (k0 : SpinGaugeMonoid 2 2)
    (Hd : IsTransition branchedCoverMetric.orthonormalFrame (tube ρ) branchedCoverMetric.orthonormalFrame (tube ρ) d (fun _ => k0)) (hdc : Continuous d)
    (hψ : ∀ y ∈ tube ρ, T.coveringMap (d y) = T.coveringMap y)
    (hdiag : ∀ p q : ℍ, k0 * diagonalGaugeElement p q = diagonalGaugeElement (k0 * diagonalGaugeElement p q).1 (k0 * diagonalGaugeElement p q).2.1)
    {b : Fin 𝒜.numCharts} {W : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (hL : T.DiagonalLift b W k) (hW : IsOpen W) :
    IsOpen (tube ρ ∩ d ⁻¹' W) ∧ T.DiagonalLift b (tube ρ ∩ d ⁻¹' W) (fun y => k0 * k (d y)) ∧
    ∀ A : GaugePotential 2 2, ∀ y ∈ tube ρ ∩ d ⁻¹' W, transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) (fun y => k0 * k (d y)) A y =
      pullbackTensorMap (leftRightMulCLM (star k0.1) (star k0.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k0.2.2) (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) k A (d y)) := by
  have ho : IsOpen (tube ρ ∩ d ⁻¹' W) := (isOpen_tube ρ).inter (hW.preimage hdc)
  have hWT : W ⊆ tube ρ := fun y hy => (hL.subset hy).1
  have H1 := isTransition_restrict Hd ho inter_subset_left hW hWT (fun y hy => hy.2)
  have TC := (Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp H1 hL.transition
  refine ⟨ho, ⟨fun y hy => ⟨hy.1, ?_⟩, isTransition_congr_map TC.1 fun y hy => ?_, fun y hy => ?_⟩, fun A y hy => ?_⟩
  · have := (hL.subset hy.2).2; simp only [mem_preimage] at this ⊢; rwa [hψ y hy.1] at this
  · simp only [Function.comp_apply, hψ y hy.1]
  · rw [hL.diagonal (d y) hy.2]; exact hdiag _ _
  · rw [← transitionPotential_const branchedCoverMetric.orthonormalFrame d k0 (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) k A) y, TC.2 A y hy]
    exact transitionPotential_congr_map _ _ _ (by simp only [Function.comp_apply, hψ y hy.1])

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

def deckGenerator (L : DeckLattice) (i : Fin 2) : RealFourSpace → RealFourSpace := if i = 0 then L.screwMotion else L.translation
def deckGeneratorLift (i : Fin 2) : SpinGaugeMonoid 2 2 := if i = 0 then rotationLift thirdTurnAngle screwMotionLift else 1

theorem deckGeneratorLift_mem_unitary [Fact FrameChangeActionProperties] (i : Fin 2) : deckGeneratorLift i ∈ unitary (SpinGaugeMonoid 2 2) := by
  fin_cases i
  · exact rotationLift_mem_unitary thirdTurnAngle screwMotionLift_mem_unitary
  · exact one_mem _

theorem exists_diagonalLift_deckGenerator [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties] (hD : B.HasDiagonalTransitions)
    (i : Fin 2) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    ∃ b W k W', T.DiagonalLift b W k ∧ deckGenerator L i x ∈ W ∧ T.DiagonalLift b W' (fun y => deckGeneratorLift i * k (deckGenerator L i y)) ∧ x ∈ W' ∧
      deckGenerator L i x ∈ tube ρ ∧ T.coveringMap (deckGenerator L i x) = T.coveringMap x ∧
      ∀ A : GaugePotential 2 2, transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) (fun y => deckGeneratorLift i * k (deckGenerator L i y)) A x =
        pullbackTensorMap (leftRightMulCLM (star (deckGeneratorLift i).1) (star (deckGeneratorLift i).2.1)) (InfinitesimalGaugeAlgebra.adjointAction (deckGeneratorLift i).2.2)
          (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart b ∘ T.coveringMap) k A (deckGenerator L i x)) := by
  have hdT : ∀ y ∈ tube ρ, deckGenerator L i y ∈ tube ρ := fun y hy => by
    fin_cases i
    · exact deckTransform_mem_tube hy 1 0
    · exact deckTransform_mem_tube hy 0 1
  have hψ : ∀ y ∈ tube ρ, T.coveringMap (deckGenerator L i y) = T.coveringMap y := fun y hy => by
    fin_cases i
    · exact coveringMap_deckTransform T hy 1 0
    · exact coveringMap_deckTransform T hy 0 1
  have hc : Continuous (deckGenerator L i) := by
    fin_cases i
    · exact (threeHalvesRadius_deckTransform_and_continuous L).2 1 0
    · exact (threeHalvesRadius_deckTransform_and_continuous L).2 0 1
  have Hd : IsTransition branchedCoverMetric.orthonormalFrame (tube ρ) branchedCoverMetric.orthonormalFrame (tube ρ) (deckGenerator L i) (fun _ => deckGeneratorLift i) := by
    fin_cases i
    · exact isTransition_const_of_mem_unitary (p := quaternionExpJ (-thirdTurnAngle / 2)) (q := quaternionExpJ (thirdTurnAngle / 2)) (h := 1)
        ((Fact.out : OrthonormalFrameIsTubeBackground) L ρ).isTransition_screw (rotationLift_mem_unitary thirdTurnAngle screwMotionLift_mem_unitary)
    · exact ((Fact.out : OrthonormalFrameIsTubeBackground) L ρ).isTransition_translation
  have hdiag : ∀ p q : ℍ, deckGeneratorLift i * diagonalGaugeElement p q =
      diagonalGaugeElement (deckGeneratorLift i * diagonalGaugeElement p q).1 (deckGeneratorLift i * diagonalGaugeElement p q).2.1 := fun p q => by
    fin_cases i
    · show rotationLift thirdTurnAngle screwMotionLift * diagonalGaugeElement p q = _
      rw [rotationLift_mul_diagonalGaugeElement]; rfl
    · show (1 : SpinGaugeMonoid 2 2) * diagonalGaugeElement p q =
        diagonalGaugeElement ((1 : SpinGaugeMonoid 2 2) * diagonalGaugeElement p q).1 ((1 : SpinGaugeMonoid 2 2) * diagonalGaugeElement p q).2.1
      simp only [one_mul]; rfl
  have hxd := hdT x hx
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hxd
  have hWo := isOpen_of_diagonalLift T hD hL
  obtain ⟨-, hL', htr⟩ := diagonalLift_deck_preimage T (deckGenerator L i) (deckGeneratorLift i) Hd hc hψ hdiag hL hWo
  exact ⟨_, W, _, _, hL, hW, hL', ⟨hx, hW⟩, hxd, hψ x hx, fun A => htr A x ⟨hx, hW⟩⟩

end
end MonopoleEquations.TransitionSymmetryActions
