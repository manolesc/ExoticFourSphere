import MonopoleEquations.ThinTubeGluing.DefectDensityPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem isThreefoldEquivariant_iff_forall_isDeckEquivariantField (c : ℂ → FieldSpace) (h : GaugeAmbientAlgebra 2 2) : IsThreefoldEquivariant h c ↔ ∀ L ρ, IsDeckEquivariantField L ρ h (pullback c) := by
  constructor
  · intro h3 L ρ x _
    refine ⟨?_, ?_⟩
    · show c (planeComplexCoord x) = fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h) (c (planeComplexCoord (L.screwMotion x)))
      rw [complexCoord_screwMotion]; exact h3 (planeComplexCoord x)
    · show c (planeComplexCoord x) = c (planeComplexCoord (L.translation x))
      rw [complexCoord_translation]
  · intro hX u
    have := (hX ⟨1, 1, one_ne_zero, one_pos⟩ (threeHalvesRadius (complexEmbedding u) + 1) (complexEmbedding u)
      (show threeHalvesRadius (complexEmbedding u) < threeHalvesRadius (complexEmbedding u) + 1 by linarith)).1
    unfold pullback at this
    rw [complexCoord_screwMotion, complexCoord_complexEmbedding] at this
    exact this

theorem fieldGaugeTransform_pullback [Fact InvariantUnderFiberTranslations] (c : ℂ → FieldSpace) (g : ℂ → GaugeAmbientAlgebra 2 2) :
    fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g (planeComplexCoord x)) (pullback c) = pullback (planarGaugeAction branchedCoverMetric g c) := by
  funext x
  have h := congrFun (((Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c c (fun z => (c z).snd) x).2.2.2.2.2.2.1 g) x
  show WithLp.toLp 2 (gaugeTransform branchedCoverMetric.orthonormalFrame (fun y => g (planeComplexCoord y)) (liftedPotential c) x, bifundamentalDoubletFirstRep.groupAction (g (planeComplexCoord x)) (c (planeComplexCoord x)).snd) =
    planarGaugeAction branchedCoverMetric g c (planeComplexCoord x)
  rw [h]
  rfl

theorem pullback_perturbedEquations_and_linearization [Fact InvariantUnderFiberTranslations] [Fact RightHandSideProperties] (c : ℂ → FieldSpace) (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (hR : 2 ≤ R₁)
    (hP : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (hbd : ∀ u, R₁ ≤ ‖threeHalvesPow u‖ → ‖(c u).snd‖ ≤ 2) :
    (∀ x, periodicFieldEquations branchedCoverMetric.orthonormalFrame (pullback c) x - rhsFromZetaFrame (fibreCutoffPolynomial e) x (c (planeComplexCoord x)).snd = perturbedEquations firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) c (planeComplexCoord x)) ∧
    ∀ v, ContDiff ℝ ∞ v → ∀ x, periodicLinearizedEquations branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame (fibreCutoffPolynomial e)) (pullback c) (pullback v) x = perturbedLinearization firstRepCouplings branchedCoverMetric (polynomialToBranchedFrame e) c v (planeComplexCoord x) ∧
      balancedGaugeCondition branchedCoverMetric.orthonormalFrame (pullback c) (pullback v) x = gaugeFixingCondition firstRepCouplings branchedCoverMetric c v (planeComplexCoord x) := by
  have hQ := (Fact.out : RightHandSideProperties)
  obtain ⟨hZ, hev⟩ := hQ.2.2.1 R₁ R₂ e hR hP
  have hsupp := (hQ.1 R₁ R₂ (fibreCutoffPolynomial e) (by linarith) hZ).2.2.1
  have hloc : ∀ x, rhsFromZetaFrame (fibreCutoffPolynomial e) x =ᶠ[𝓝 (c (planeComplexCoord x)).snd] (polynomialToBranchedFrame e (planeComplexCoord x)).eval := by
    intro x
    by_cases hx : R₁ ≤ threeHalvesRadius x
    · exact hev x _ (by have := hbd (planeComplexCoord x) hx; linarith)
    · replace hx := not_le.1 hx
      have h1 : rhsFromZetaFrame (fibreCutoffPolynomial e) x = fun _ => 0 := funext fun v => hsupp x v (Or.inl hx.le)
      have h2 : (polynomialToBranchedFrame e (planeComplexCoord x)).eval = fun _ => 0 := by
        funext v
        simp [polynomialToBranchedFrame, hP.eq_zero_of_norm_le_or_ge (threeHalvesPow (planeComplexCoord x)) (Or.inl hx.le), BoundedPolynomialMap.conjugate, BoundedPolynomialMap.eval]
      rw [h1, h2]
  refine ⟨fun x => ?_, fun v _ x => ⟨?_, ?_⟩⟩
  · rw [fieldEquations_pullback, (hloc x).eq_of_nhds]
    rfl
  · have hfd : fderiv ℝ (rhsFromZetaFrame (fibreCutoffPolynomial e) x) (pullback c x).snd = fderiv ℝ (polynomialToBranchedFrame e (planeComplexCoord x)).eval (c (planeComplexCoord x)).snd :=
      (hloc x).fderiv_eq
    simp only [periodicLinearizedEquations, perturbedLinearization, linearizedEquations]
    rw [hfd, deformationOperator_pullback]
    rfl
  · have hd : codiffSelfDualOperator branchedCoverMetric.orthonormalFrame (adjointConnection (potentialPart (pullback c))) (potentialPart (pullback v)) x =
        codiffSelfDualOperator branchedCoverMetric.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding (planeComplexCoord x)) :=
      ((Fact.out : InvariantUnderFiberTranslations) branchedCoverMetric firstRepCouplings c v (fun z => (v z).snd) x).2.2.2.2.2.1
    simp only [balancedGaugeCondition, gaugeFixingCondition]
    rw [hd]
    rfl

end ComplexCoordPullback

open PlanarFieldEquations DeckPeriodicTubeSolutions ComplexCoordPullback in
theorem planeLiftCompatibility [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact DeformationOperatorCalculus] [Fact InvariantUnderFiberTranslations] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance]
    [Fact InterpolatedMetricFamilyProperties] : PlaneLiftCompatibility := by
  intro c hc
  refine ⟨hc.comp contDiff_complexCoord, fieldEquations_pullback c, fun h => isThreefoldEquivariant_iff_forall_isDeckEquivariantField c h, fun g _ => fieldGaugeTransform_pullback c g,
    defectDensity_complexCoord_le_two_mul c, continuous_defectDensity c hc, fun x δ μ => ?_, fun R₁ R₂ e hR hP hbd => pullback_perturbedEquations_and_linearization c R₁ R₂ e hR hP hbd⟩
  rw [defectDensity_pullback_eq, defectDensity_pullback_eq, complexCoord_ofCoords]

instance instFactLiftedEquationProperties
    [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact DeformationOperatorCalculus] [Fact InvariantUnderFiberTranslations] [Fact BranchedCoverMetricProperties] [Fact ConformalCoordChangeCovariance]
    [Fact InterpolatedMetricFamilyProperties] : Fact PlaneLiftCompatibility := ⟨planeLiftCompatibility⟩

end MonopoleEquations
