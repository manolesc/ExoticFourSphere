import MonopoleEquations.RoundFourSphere.RayInversionSmoothness
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RayTransportFromInfinity
variable {r s : ℕ}

theorem add_smul_add_smul_sub_eq (Y θ : RealFourSpace) (R R' σ : ℝ) :
    Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ)) = Y + (R' + σ * (R - R')) • θ := by module

theorem segment_subset_compl_zero {Y θ : RealFourSpace} {R R' : ℝ} (hR : ‖Y‖ < R * ‖θ‖) (hRR : R ≤ R') :
    segment ℝ (Y + R' • θ) (Y + R • θ) ⊆ {0}ᶜ := by
  intro z hz
  rw [segment_eq_image'] at hz
  obtain ⟨σ, ⟨h0, h1⟩, rfl⟩ := hz
  show Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ)) ≠ 0
  rw [add_smul_add_smul_sub_eq]
  exact add_smul_ne_zero_of_norm_lt hR (by nlinarith)

theorem continuousOn_pullbackPotential_quaternionNegInv [Fact NegInvPullbackIsConformal] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) :
    ContinuousOn (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ :=
  ((Fact.out : NegInvPullbackIsConformal) r s A univ isOpen_univ hA.contDiffOn).2.1.continuousOn.mono
    fun _ hz => ⟨trivial, hz⟩

def interpolatedRadius (R R' σ : ℝ) : ℝ := R' + σ * (R - R')
def radiusRatio (R R' σ : ℝ) : ℝ := R * (interpolatedRadius R R' σ)⁻¹
def radiusRatioDeriv (R R' σ : ℝ) : ℝ := R * (-(R - R') / interpolatedRadius R R' σ ^ 2)

theorem le_interpolatedRadius {R R' σ : ℝ} (hRR : R ≤ R') (hσ : σ ∈ Icc (0 : ℝ) 1) : R ≤ interpolatedRadius R R' σ := by
  unfold interpolatedRadius; nlinarith [hσ.1, hσ.2]

theorem hasDerivAt_radiusRatio (R R' σ : ℝ) (hD : interpolatedRadius R R' σ ≠ 0) : HasDerivAt (radiusRatio R R') (radiusRatioDeriv R R' σ) σ := by
  have h1 : HasDerivAt (fun σ => R' + σ * (R - R')) (1 * (R - R')) σ :=
    ((hasDerivAt_id' σ).mul_const _).const_add R'
  rw [one_mul] at h1
  exact (h1.inv hD).const_mul R

theorem segmentParallelTransport_pullbackPotential_ray_eq [Fact OrderedExponentialProperties] [Fact NegInvPullbackIsConformal] {A1 : GaugePotential r s} (h1 : ContDiff ℝ ∞ A1) {Y θ : RealFourSpace}
    {R R' : ℝ} (hR : ‖Y‖ < R * ‖θ‖) (hRR : R ≤ R') (T : ℝ → GaugeAmbientAlgebra r s)
    (hT : IsParallelTransportSolution (potentialAlongRay A1 Y θ R) T) :
    segmentParallelTransport (pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv)) (Y + R' • θ) (Y + R • θ) = T 1 * star (T (R / R')) := by
  have hRp := pos_of_norm_lt_mul_norm hR
  have hseg := segment_subset_compl_zero hR hRR
  have hDpos : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < interpolatedRadius R R' σ := fun σ hσ => hRp.trans_le (le_interpolatedRadius hRR hσ)
  have hderiv : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (radiusRatio R R') (radiusRatioDeriv R R' σ) (Icc 0 1) σ :=
    fun σ hσ => (hasDerivAt_radiusRatio R R' σ (hDpos σ hσ).ne').hasDerivWithinAt
  have hmaps : MapsTo (radiusRatio R R') (Icc 0 1) (Icc 0 1) := fun σ hσ => by
    have := hDpos σ hσ
    refine ⟨by unfold radiusRatio; positivity, ?_⟩
    unfold radiusRatio
    rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ (le_interpolatedRadius hRR hσ) this.le
  have hφ'c : ContinuousOn (radiusRatioDeriv R R') (Icc 0 1) := by
    unfold radiusRatioDeriv interpolatedRadius
    exact continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun σ hσ =>
      pow_ne_zero 2 (hDpos σ hσ).ne')
  have hrep := (((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_potentialAlongRay h1 hR)).2.1 T hT).2.2.2 (radiusRatio R R') (radiusRatioDeriv R R')
    hmaps hφ'c hderiv
  have hφ1 : radiusRatio R R' 1 = 1 := by
    unfold radiusRatio interpolatedRadius
    have : R' + 1 * (R - R') = R := by ring
    rw [this, mul_inv_cancel₀ hRp.ne']
  have hφ0 : radiusRatio R R' 0 = R / R' := by
    unfold radiusRatio interpolatedRadius
    rw [zero_mul, add_zero, div_eq_mul_inv]
  rw [hφ1, hφ0] at hrep
  rw [← hrep, segmentParallelTransport_eq_parallelTransport]
  have hA'c : ContinuousOn (fun σ : ℝ => pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv)
      (Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ)))) (Icc 0 1) := by
    have hf : Continuous fun σ : ℝ => Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ)) := by fun_prop
    refine ContinuousOn.comp (g := pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv))
      (f := fun σ : ℝ => Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ))) (continuousOn_pullbackPotential_quaternionNegInv h1) hf.continuousOn
      fun σ hσ => hseg ?_
    rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩
  have hcs : ContinuousOn (fun σ : ℝ => contract (Y + R • θ - (Y + R' • θ)) (pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv)
      (Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ))))) (Icc 0 1) :=
    Continuous.comp_continuousOn (g := fun p : RealFourSpace × CotangentTensor (InfinitesimalGaugeAlgebra r s) => contract p.1 p.2)
      (f := fun σ : ℝ => (Y + R • θ - (Y + R' • θ), pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv)
        (Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ))))) contDiff_contract.continuous
      (continuousOn_const.prodMk hA'c)
  refine ((Fact.out : OrderedExponentialProperties) r s _ hcs).2.2.1 _ fun σ hσ => ?_
  have hDne := (hDpos σ hσ).ne'
  have hφp : 0 < radiusRatio R R' σ := by unfold radiusRatio; have := hDpos σ hσ; positivity
  have hRφ : R / radiusRatio R R' σ = interpolatedRadius R R' σ := by unfold radiusRatio; field_simp
  have hne : Y + (R / radiusRatio R R' σ) • θ ≠ 0 := by rw [hRφ]; exact add_smul_ne_zero_of_norm_lt hR (le_interpolatedRadius hRR hσ)
  have hyx : Y + R • θ - (Y + R' • θ) = (R - R') • θ := by module
  have hc : radiusRatioDeriv R R' σ * -(R / radiusRatio R R' σ ^ 2) = R - R' := by
    unfold radiusRatioDeriv radiusRatio
    field_simp
  show contract (Y + R • θ - (Y + R' • θ)) (pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv)
      (Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ)))) = radiusRatioDeriv R R' σ • potentialAlongRay A1 Y θ R (radiusRatio R R' σ)
  rw [potentialAlongRay, (hasDerivAt_rayInChartAtInfinity hφp hne).deriv, rayInChartAtInfinity_of_pos Y θ R hφp, hRφ, ← contract_smul,
    ← ContinuousLinearMap.map_smul, smul_smul, hc, add_smul_add_smul_sub_eq, hyx, contract_pullbackPotential]
  rfl

theorem segmentParallelTransport_ray_eq [Fact OrderedExponentialProperties] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {Y θ : RealFourSpace}
    {R R' : ℝ} (hR : ‖Y‖ < R * ‖θ‖) (hRR : R ≤ R') (T : ℝ → GaugeAmbientAlgebra r s)
    (hT : IsParallelTransportSolution (potentialAlongRay v.potentialAtInfinity Y θ R) T) :
    segmentParallelTransport v.potential (Y + R' • θ) (Y + R • θ) =
      v.clutchingMap (Y + R • θ) * (T 1 * star (T (R / R'))) * star (v.clutchingMap (Y + R' • θ)) := by
  have hseg := segment_subset_compl_zero hR hRR
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ)) ∈
      segment ℝ (Y + R' • θ) (Y + R • θ) := fun σ hσ => by
    rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩
  have e1 : segmentParallelTransport v.potential (Y + R' • θ) (Y + R • θ) =
      segmentParallelTransport (gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv))) (Y + R' • θ) (Y + R • θ) := by
    rw [segmentParallelTransport_eq_parallelTransport, segmentParallelTransport_eq_parallelTransport]
    have hc : ContinuousOn (fun σ : ℝ => contract (Y + R • θ - (Y + R' • θ))
        (v.potential (Y + R' • θ + σ • (Y + R • θ - (Y + R' • θ))))) (Icc 0 1) :=
      (continuous_contract continuous_const (hv.contDiff_potential.continuous.comp (by fun_prop))).continuousOn
    refine ((Fact.out : OrderedExponentialProperties) r s _ hc).2.2.1 _ fun σ hσ => ?_
    show contract _ (v.potential _) = contract _ (gaugeTransform _ _ _ _)
    rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ (hseg (hmem σ hσ))]
  have e2 := ((Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn).2.2.2
    (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) (Y + R' • θ) (Y + R • θ) hv.contDiff_potential.continuous.continuousOn
    ((continuousOn_pullbackPotential_quaternionNegInv hv.contDiff_potentialAtInfinity).mono hseg)
  rw [e1, e2.2 {0}ᶜ v.clutchingMap isOpen_compl_singleton hseg ⟨hv.isClutchingMap.1, hv.isClutchingMap.2⟩,
    segmentParallelTransport_pullbackPotential_ray_eq hv.contDiff_potentialAtInfinity hR hRR T hT]

end RayTransportFromInfinity
end MonopoleEquations
