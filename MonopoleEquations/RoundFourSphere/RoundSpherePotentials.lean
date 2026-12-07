import MonopoleEquations.RoundFourSphere.RoundSphereCharts
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RoundSphereClutching
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem frameChange_clutchingTransition_eq_norm_sq_smul_fderiv {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition g) y) {y : RealFourSpace} (hy : y ≠ 0) :
    SpinGaugeMonoid.frameChange (clutchingTransition g) y = ‖y‖ ^ 2 • fderiv ℝ quaternionNegInv y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [hO y hy, smul_smul, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_smul]

theorem inv_roundConformalFactor_smul_cotangentTensorMap_frameChange {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition g) y) {y : RealFourSpace} (hy : y ≠ 0)
    (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : (roundConformalFactor y)⁻¹ • pullbackTensorMap (SpinGaugeMonoid.frameChange (clutchingTransition g) y) (InfinitesimalGaugeAlgebra.adjointAction (g y)) w =
      pullbackTensorMap (fderiv ℝ quaternionNegInv y) (InfinitesimalGaugeAlgebra.adjointAction (g y)) ((roundConformalFactor (quaternionNegInv y))⁻¹ • w) := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [frameChange_clutchingTransition_eq_norm_sq_smul_fderiv hO hy, cotangentTensorMap_smul_left, map_smul, smul_smul]
  congr 1
  rw [← roundConformalFactor_quaternionNegInv_mul_norm_sq hy, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn), mul_one]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {T : InversionChartPair X}

theorem isConnection_of_contDiff_of_eq_transitionPotential (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P T.toFiniteAtlas} (M : CompatibleMetric B) (A : Fin T.toFiniteAtlas.numCharts → GaugePotential r s)
    (hs : ∀ a, ContDiff ℝ ∞ (A a))
    (h01 : ∀ y, y ≠ 0 →
      A T.originChartIndex y = transitionPotential (M.frame T.originChartIndex) (T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex) (B.liftedTransition T.originChartIndex T.infinityChartIndex) (A T.infinityChartIndex) y) :
    M.IsConnection A := by
  obtain ⟨A0, hA0⟩ := (@Fact.out ExistsConnection _) M hP
  have hMA := (@Fact.out HasSmoothOperations _) M 0 hP
  have hBd : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial T.toFiniteAtlas ℝ) := (@Fact.out HasAssociatedBundleCocycles _) (TransitionCocycle.trivial T.toFiniteAtlas ℝ) hP
  have hT : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsOrthogonalCocycle := ((@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle hBd.adjointCocycle_isOrthogonalCocycle
  have hA0s : ∀ a, ContDiff ℝ ∞ (A0 a) := fun a => by
    have := hA0.smooth a; rw [chartTarget_eq_univ] at this; exact contDiffOn_univ.mp this
  have hw : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection (fun a x => A a x - A0 a x) := by
    refine (isSmoothSection_iff T hT _).2 ⟨(hs _).sub (hA0s _), (hs _).sub (hA0s _), fun y hy => ?_⟩
    have hx : y ∈ T.toFiniteAtlas.overlap T.originChartIndex T.infinityChartIndex := by rw [overlap_origin_infinity_eq_compl_zero]; exact hy
    show A T.originChartIndex y - A0 T.originChartIndex y = _
    rw [h01 y hy, hA0.eq_transitionPotential T.originChartIndex T.infinityChartIndex y hx, transitionPotential_sub, transition_origin_infinity_apply T hy]
    rfl
  have h := hMA.isConnection_add_of_isSmoothSection hA0 hw
  have e : (fun a x => A0 a x + (A a x - A0 a x)) = A := by
    funext a x; abel
  rwa [e] at h

variable {v : TwoChartConnection r s}
theorem bundle_liftedTransition_eq_clutchingTransition (S : RoundClutchedBundle v P T) : S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex = clutchingTransition v.clutchingMap := by rw [S.transition_eq_clutching]; rfl

theorem roundPotentials_origin_eq_transitionPotential (S : RoundClutchedBundle v P T)
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y)
    (v' : TwoChartConnection r s) (hv' : v'.IsSmoothAntiSelfDual) (hg : v'.clutchingMap = v.clutchingMap) {y : RealFourSpace} (hy : y ≠ 0) :
    v'.roundPotentials T.originChartIndex y = transitionPotential (S.metric.frame T.originChartIndex) (T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex) (S.bundle.liftedTransition T.originChartIndex T.infinityChartIndex) (v'.roundPotentials T.infinityChartIndex) y := by
  have hp : pullbackPotential (v'.roundPotentials T.infinityChartIndex) (T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex) (SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap)) y =
      (fun z => roundConformalFactor z • pullbackPotential v'.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv) z) y := by
    show pullbackTensorMap (SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y) (ContinuousLinearMap.id ℝ _)
        (roundConformalFactor (T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex y) • v'.potentialAtInfinity (T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex y)) =
      roundConformalFactor y • pullbackTensorMap (fderiv ℝ quaternionNegInv y) (ContinuousLinearMap.id ℝ _) (v'.potentialAtInfinity (quaternionNegInv y))
    rw [transition_origin_infinity_apply T hy, frameChange_clutchingTransition_eq_norm_sq_smul_fderiv hO hy, cotangentTensorMap_smul_left, map_smul, smul_smul,
      show ‖y‖ ^ 2 * roundConformalFactor (quaternionNegInv y) = roundConformalFactor y by rw [mul_comm]; exact roundConformalFactor_quaternionNegInv_mul_norm_sq hy]
  rw [S.frame_eq_stereographicSphere T.originChartIndex, bundle_liftedTransition_eq_clutchingTransition S]
  show roundConformalFactor y • v'.potential y = gaugeTransform Frame.stereographicSphere (SpinGaugeMonoid.gaugePart (clutchingTransition v.clutchingMap))
    (pullbackPotential (v'.roundPotentials T.infinityChartIndex) (T.toFiniteAtlas.transition T.originChartIndex T.infinityChartIndex) (SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap))) y
  rw [gaugeTransform_apply_congr (A' := fun z => roundConformalFactor z • pullbackPotential v'.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv) z) hp, stereographicSphere_eq_conformalRescale_flat]
  have : SpinGaugeMonoid.gaugePart (clutchingTransition v.clutchingMap) = v'.clutchingMap := by rw [hg]; rfl
  rw [this, gaugeTransform_conformalRescale_flat, ← hv'.potential_eq_gaugeTransform_pullback_of_ne_zero y hy]

theorem contDiff_roundPotentials {v' : TwoChartConnection r s} (hv' : v'.IsSmoothAntiSelfDual) (a : Fin 2) : ContDiff ℝ ∞ (v'.roundPotentials a) := by
  fin_cases a
  · exact contDiff_roundConformalFactor.smul hv'.contDiff_potential
  · exact contDiff_roundConformalFactor.smul hv'.contDiff_potentialAtInfinity

theorem isConnection_roundPotentials (hP : P.IsQuaternionicUnitary) (S : RoundClutchedBundle v P T)
    (hO : ∀ y, y ≠ 0 → fderiv ℝ quaternionNegInv y = ‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y)
    (v' : TwoChartConnection r s) (hv' : v'.IsSmoothAntiSelfDual) (hg : v'.clutchingMap = v.clutchingMap) : S.metric.IsConnection v'.roundPotentials :=
  isConnection_of_contDiff_of_eq_transitionPotential hP S.metric v'.roundPotentials (fun a => contDiff_roundPotentials hv' a) fun _ hy => roundPotentials_origin_eq_transitionPotential S hO v' hv' hg hy
end

end RoundSphereClutching
end MonopoleEquations
