import MonopoleEquations.RoundFourSphere.RoundSphereAdjointForms
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RoundSphereClutching

theorem roundClutchedBundle_characterization {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (X : Type) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
    [BorelSpace X] (T : InversionChartPair X) (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual)
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y) :
    Nonempty (RoundClutchedBundle v P T) ∧
    ConnectedSpace X ∧ (∀ a, T.toFiniteAtlas.chartTarget a = univ) ∧ ∀ S : RoundClutchedBundle v P T,
    (∀ v' : TwoChartConnection r s, v'.IsSmoothAntiSelfDual → v'.clutchingMap = v.clutchingMap → S.metric.IsConnection v'.roundPotentials) ∧
    (∀ u, u ∈ S.bundle.negativeActionCocycle.smoothSections ↔ IsWeightedSection 0 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) (u T.originChartIndex) (u T.infinityChartIndex)) ∧
    (∀ u, u ∈ S.bundle.positiveActionCocycle.smoothSections ↔ IsWeightedSection 0 (fun y => P.positiveAction (clutchingTransition v.clutchingMap y)) (u T.originChartIndex) (u T.infinityChartIndex)) ∧
    (∀ u, u ∈ S.bundle.adjointCocycle.smoothSections ↔ v.IsAdjointSection 0 (u T.originChartIndex) (u T.infinityChartIndex)) ∧
    (∀ u, u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections ↔
      v.IsAdjointOneForm (fun y => (roundConformalFactor y)⁻¹ • u T.originChartIndex y) fun y => (roundConformalFactor y)⁻¹ • u T.infinityChartIndex y) ∧
    (∀ f : T.toFiniteAtlas.LocalFamily ℝ, T.toFiniteAtlas.IsContinuous f → Integrable (fun y => f T.originChartIndex y * (roundConformalFactor y ^ 4)⁻¹) ∧
      S.metric.frameGeometry.integral f = ∫ y, f T.originChartIndex y * (roundConformalFactor y ^ 4)⁻¹) ∧
    (∀ u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections, (∀ a : Fin 2, (v.addRoundOneForm u).roundPotentials a = v.roundPotentials a + u a) ∧
      ((v.addRoundOneForm u).IsSmoothAntiSelfDual ↔ ∀ y, selfDualFieldStrength Frame.stereographicSphere (v.roundPotentials 0 + u T.originChartIndex) y = 0)) ∧
    (∀ v' : TwoChartConnection r s, v'.IsSmoothAntiSelfDual → v'.clutchingMap = v.clutchingMap → ∃ u ∈ (S.bundle.cotangentTensorCocycle S.bundle.adjointCocycle).smoothSections, v.addRoundOneForm u = v') ∧
    ∀ (g : T.toFiniteAtlas.LocalFamily (GaugeAmbientAlgebra r s)) (v' v'' : TwoChartConnection r s), S.bundle.IsGaugeTransformation g → g T.infinityChartIndex 0 = 1 → v'.clutchingMap = v.clutchingMap →
      v''.clutchingMap = v.clutchingMap → (∀ a, v''.roundPotentials a = gaugeTransform Frame.stereographicSphere (g a) (v'.roundPotentials a)) →
      v'.BasedIsomorphism v'' (g T.originChartIndex) (g T.infinityChartIndex) := by
  obtain ⟨hU, -, hconn, B, hk, -, M, he⟩ := (@Fact.out ClutchedBundleHasRoundMetric _) P T v.clutchingMap hP hv.isClutchingMap
  refine ⟨⟨⟨B, M, hk, he⟩⟩, hconn, hU, fun S => ?_⟩
  have hBd := hasOrthogonalAssociatedCocycles_trivial hP S.bundle
  refine ⟨fun v' hv' hg => isConnection_roundPotentials hP S hO v' hv' hg, fun u => ?_, fun u => ?_, fun u => ?_,
    mem_smoothSections_iff_isAdjointOneForm hP S hO, fun f hf => integrable_and_integral_eq_originChart S.metric.frameGeometry (S.frame_eq_stereographicSphere T.originChartIndex) f hf,
    fun u hu => roundPotentials_addRoundOneForm_and_iff hP hv S hO u hu, fun v' hv' hg => exists_mem_smoothSections_addRoundOneForm_eq hP hv S hO v' hv' hg,
    fun g v' v'' hG hg1 h' h'' hA => iso_of_isGauge S g v' v'' hG hg1 h' h'' hA⟩
  · exact mem_smoothSections_iff_isWeightedSection_zero T hBd.negativeActionCocycle_isOrthogonalCocycle _ (fun y _ => by
      show P.negativeAction (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex y) = _; rw [bundle_liftedTransition_eq_clutchingTransition S]) u
  · exact mem_smoothSections_iff_isWeightedSection_zero T hBd.positiveActionCocycle_isOrthogonalCocycle _ (fun y _ => by
      show P.positiveAction (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex y) = _; rw [bundle_liftedTransition_eq_clutchingTransition S]) u
  · exact mem_smoothSections_iff_isWeightedSection_zero T hBd.adjointCocycle_isOrthogonalCocycle _ (fun y _ => by
      show InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex) y) = _; rw [bundle_liftedTransition_eq_clutchingTransition S]; rfl) u

end RoundSphereClutching

theorem clutchedBundleFlatCorrespondence [Fact ChiralOperatorConformalCovariance] : ClutchedBundleFlatCorrespondence := by
  intro r s V _ _ _ P τ hP X _ _ _ _ _ _ _ T v hv
  exact RoundSphereClutching.roundClutchedBundle_characterization P hP X T v hv ((@Fact.out ChiralOperatorConformalCovariance _) r s V P τ hP v hv).2.1

instance instFactSphereCorrespondence [Fact ChiralOperatorConformalCovariance] : Fact ClutchedBundleFlatCorrespondence := ⟨clutchedBundleFlatCorrespondence⟩

end MonopoleEquations
