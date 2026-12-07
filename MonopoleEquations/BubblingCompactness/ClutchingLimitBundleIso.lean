import MonopoleEquations.BubblingCompactness.ClutchingGaugeTransforms
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingGaugeInterpolation
open PartitionAveragedGauge
variable {r s : ℕ}

theorem zeroRepresentation_isQuaternionicUnitary (r s : ℕ) : (zeroRepresentation r s).IsQuaternionicUnitary := by
  have : Subsingleton ZeroDimensionalInnerProductSpace := ⟨fun a b => by ext i; exact i.elim0⟩
  have hE : ∀ f g : ZeroDimensionalInnerProductSpace →L[ℝ] ZeroDimensionalInnerProductSpace, f = g := fun f g =>
    ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  have hI : ∀ a b : ZeroDimensionalInnerProductSpace, ⟪a, b⟫ = 0 := fun a b => by rw [Subsingleton.elim a 0, inner_zero_left]
  refine ⟨hE _ _, fun _ _ => hE _ _, fun _ _ _ => by rw [hI, hI], ?_, hE _ _, fun _ _ => hE _ _,
    fun _ _ _ => by rw [hI, hI], fun _ _ => hE _ _⟩
  exact contDiff_const

theorem isSmoothAntiSelfDual_congr_clutchingMap {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {g' : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ∀ y, y ≠ 0 → v.clutchingMap y = g' y) :
    (TwoChartConnection.mk g' v.potential v.potentialAtInfinity).IsSmoothAntiSelfDual := by
  refine ⟨⟨hv.isClutchingMap.1.congr fun y hy => (hg y hy).symm, fun y hy => by change g' y ∈ _; rw [← hg y hy]; exact hv.isClutchingMap.2 y hy⟩,
    hv.contDiff_potential, hv.contDiff_potentialAtInfinity, fun y hy => ?_, hv.selfDualFieldStrength_eq_zero⟩
  have hfd : fderiv ℝ v.clutchingMap y = fderiv ℝ g' y :=
    Filter.EventuallyEq.fderiv_eq (eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hy)
      fun z hz => hg z hz)
  have h := hv.potential_eq_gaugeTransform_pullback_of_ne_zero y hy
  change v.potential y = gaugeTransform Frame.flat g' (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y
  rw [h]
  simp only [gaugeTransform, Frame.directionalDeriv, hfd, hg y hy]

theorem isSmoothAntiSelfDual_gaugeTransform [Fact EnergyDensityProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {h0 h1 : RealFourSpace → GaugeAmbientAlgebra r s} (hu0 : IsSmoothUnitaryOn h0 univ)
    (hu1 : IsSmoothUnitaryOn h1 univ) : (TwoChartConnection.mk (fun y => h0 y * v.clutchingMap y * star (h1 (quaternionNegInv y)))
      (gaugeTransform Frame.flat h0 v.potential) (gaugeTransform Frame.flat h1 v.potentialAtInfinity)).IsSmoothAntiSelfDual := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hok, -⟩ :=
    (Fact.out : EnergyDensityProperties) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (fun _ => 0) (zeroRepresentation_isQuaternionicUnitary r s) v hv
  exact hok h0 h1 hu0 hu1

end ClutchingGaugeInterpolation

open ClutchingGaugeInterpolation in
theorem existsIsoOntoLimitBundle [Fact EnergyDensityProperties] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact FactorwiseNormalizeIsSmoothRetraction] :
    ExistsIsoOntoLimitBundle := by
  intro r s v₀ hv₀ ι l v hok hg hA0 hA1
  have hg0 : IsClutchingMap v₀.clutchingMap := hv₀.isClutchingMap
  have hunif := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (GaugeAmbientAlgebra r s) {0}ᶜ (fun n => (v n).clutchingMap) v₀.clutchingMap).1 l hg).2.2.2.1
    comparisonAnnulus comparisonAnnulus_subset_compl_zero isCompact_comparisonAnnulus).1
  have hGd : ∀ᶠ n in l, IsClutchingCloseOnAnnulus v₀.clutchingMap (fun n => (v n).clutchingMap) n := by
    filter_upwards [hok, Metric.tendstoUniformlyOn_iff.1 hunif (1 / 2) (by norm_num)] with n hn hu
    exact ⟨hn.isClutchingMap, fun y hy => by rw [← dist_eq_norm, dist_comm]; exact hu y hy⟩
  refine ⟨fun n => ⟨v₀.clutchingMap, gaugeTransform Frame.flat (gaugeTransformNearZero v₀.clutchingMap (fun n => (v n).clutchingMap) n) (v n).potential,
    gaugeTransform Frame.flat (gaugeTransformNearInfinity v₀.clutchingMap (fun n => (v n).clutchingMap) n) (v n).potentialAtInfinity⟩, ?_, ?_, ?_⟩
  · filter_upwards [hok, hGd] with n hn hG
    refine ⟨?_, rfl, gaugeTransformNearZero v₀.clutchingMap (fun n => (v n).clutchingMap) n, gaugeTransformNearInfinity v₀.clutchingMap (fun n => (v n).clutchingMap) n,
      ⟨isSmoothUnitaryOn_gaugeTransformNearZero hg0 hG, isSmoothUnitaryOn_gaugeTransformNearInfinity hg0 hG, if_pos rfl, fun y hy => gaugeTransformNearZero_mul_eq_mul_gaugeTransformNearInfinity hG hy, rfl, rfl⟩⟩
    exact isSmoothAntiSelfDual_congr_clutchingMap (isSmoothAntiSelfDual_gaugeTransform hn (isSmoothUnitaryOn_gaugeTransformNearZero hg0 hG) (isSmoothUnitaryOn_gaugeTransformNearInfinity hg0 hG)) fun y hy => gaugeTransformNearZero_mul_mul_star_eq hg0 hG hy
  · refine tendstoSmoothLocally_of_ultrafilter isOpen_univ hA0.contDiffOn fun u hu => ?_
    have h := tendstoSmoothLocally_gaugeTransform (tendstoSmoothLocally_gaugeTransformNearZero_one hg0 (tendstoSmoothLocally_mono_left hg hu) (hu hGd)) (tendstoSmoothLocally_mono_left hA0 hu)
    exact h.congr_of_forall_eq (fun _ _ => rfl) fun x => by rw [gaugeTransform_one]
  · refine tendstoSmoothLocally_of_ultrafilter isOpen_univ hA1.contDiffOn fun u hu => ?_
    have h := tendstoSmoothLocally_gaugeTransform (tendstoSmoothLocally_gaugeTransformNearInfinity_one hg0 (tendstoSmoothLocally_mono_left hg hu)) (tendstoSmoothLocally_mono_left hA1 hu)
    exact h.congr_of_forall_eq (fun _ _ => rfl) fun x => by rw [gaugeTransform_one]

instance instFactReclutching [Fact EnergyDensityProperties] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact ExistsIsoOntoLimitBundle :=
  ⟨existsIsoOntoLimitBundle⟩

end MonopoleEquations
