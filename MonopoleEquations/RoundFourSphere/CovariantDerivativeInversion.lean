import MonopoleEquations.RoundFourSphere.QuaternionInversionStereographic
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InversionCovariance
variable {r s : ℕ}

theorem continuousLinearMap_apply_eq_sum_single {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : RealFourSpace →L[ℝ] X) (u : RealFourSpace) :
    f u = ∑ m, u m • f (EuclideanSpace.single m 1) := by
  have hu : u = ∑ m, u m • EuclideanSpace.single m (1 : ℝ) := by
    refine PiLp.ext fun i => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp [map_sum, map_smul]

theorem contDiffOn_pullbackPotential_quaternionNegInv [Fact NegInvPullbackIsConformal] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ := by
  have := ((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.1
  rwa [Set.preimage_univ, ← Set.compl_eq_univ_diff] at this

theorem covariantDerivComponent_comp_quaternionNegInv {A1 : GaugePotential r s} {ξ1 : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hξ : ContDiff ℝ ∞ ξ1) {y : RealFourSpace} (hy : y ≠ 0)
    (i : Fin 4) : covariantDerivAlong Frame.flat (adjointConnection (pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv))) i (fun w => ξ1 (quaternionNegInv w)) y =
      ∑ j, fderiv ℝ quaternionNegInv y (EuclideanSpace.single i 1) j •
        covariantDerivAlong Frame.flat (adjointConnection A1) j ξ1 (quaternionNegInv y) := by
  have hd : fderiv ℝ (fun w => ξ1 (quaternionNegInv w)) y = (fderiv ℝ ξ1 (quaternionNegInv y)).comp (fderiv ℝ quaternionNegInv y) :=
    fderiv_comp (g := ξ1) (f := quaternionNegInv) y (hξ.differentiable (by simp) _)
      (hasFDerivAt_quaternionNegInv hy).differentiableAt
  simp only [covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, Frame.flat, ContinuousLinearMap.id_apply, adjointConnection, pullbackPotential]
  rw [hd, ContinuousLinearMap.comp_apply, continuousLinearMap_apply_eq_sum_single (fderiv ℝ ξ1 (quaternionNegInv y)), cotangentTensorMap_apply]
  simp only [ContinuousLinearMap.id_apply, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_add, Finset.sum_add_distrib]

theorem isAdjointOneForm_covariantDeriv [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] [Fact GaugeConnectionIdentities] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    (ξ ξ1 : RealFourSpace → InfinitesimalGaugeAlgebra r s) (h : v.IsAdjointSection 0 ξ ξ1) :
    v.IsAdjointOneForm (covariantDeriv Frame.flat (adjointConnection v.potential) ξ) (covariantDeriv Frame.flat (adjointConnection v.potentialAtInfinity) ξ1) := by
  have hf := flat_isSmoothOn (U := univ) isOpen_univ
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_univ.1 (contDiffOn_covariantDeriv hf ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature hf
      (contDiffOn_univ.2 hv.contDiff_potential)).1.contDiffOn (contDiffOn_univ.2 h.contDiff))
  · exact contDiffOn_univ.1 (contDiffOn_covariantDeriv hf ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature hf
      (contDiffOn_univ.2 hv.contDiff_potentialAtInfinity)).1.contDiffOn (contDiffOn_univ.2 h.contDiff_atInfinity))
  intro y hy
  rw [pow_zero, one_smul]
  have hev : ξ =ᶠ[𝓝 y] fun w => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap w) (ξ1 (quaternionNegInv w)) :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun w hw => by rw [h.eq_norm_inv_pow_smul w hw, pow_zero, one_smul]
  have hu : ContDiffOn ℝ ∞ (fun w => ξ1 (quaternionNegInv w)) {0}ᶜ :=
    h.contDiff_atInfinity.comp_contDiffOn contDiffOn_quaternionNegInv
  have hG := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat {0}ᶜ (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) v.clutchingMap
    (flat_isSmoothOn isOpen_compl_singleton) (contDiffOn_pullbackPotential_quaternionNegInv hv.contDiff_potentialAtInfinity) ⟨hv.isClutchingMap.1, hv.isClutchingMap.2⟩).2.2.2.2.2.2.2
  ext i : 1
  have e1 : covariantDerivAlong Frame.flat (adjointConnection v.potential) i ξ y =
      covariantDerivAlong Frame.flat (adjointConnection v.potential) i (fun w => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap w) (ξ1 (quaternionNegInv w))) y :=
    (covariantDerivAlong_congr hev i).eq_of_nhds
  have e2 : covariantDerivAlong Frame.flat (adjointConnection v.potential) i (fun w => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap w) (ξ1 (quaternionNegInv w))) y =
      covariantDerivAlong Frame.flat (adjointConnection (gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)))) i
        (fun w => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap w) (ξ1 (quaternionNegInv w))) y := by
    simp only [covariantDerivAlong, adjointConnection]
    rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero y hy]
  have e3 := hG [i] _ hu y hy
  simp only [iteratedCovariantDerivAlong] at e3
  show covariantDerivAlong Frame.flat (adjointConnection v.potential) i ξ y = _
  rw [e1, e2, e3, covariantDerivComponent_comp_quaternionNegInv h.contDiff_atInfinity hy, cotangentTensorMap_apply, map_sum]
  simp only [map_smul]
  rfl

end InversionCovariance
end MonopoleEquations
