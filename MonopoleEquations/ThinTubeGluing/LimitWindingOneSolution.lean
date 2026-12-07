import MonopoleEquations.ThinTubeGluing.LimitWindingClass
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LimitDefectDensityBounds

section
variable [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact PlaneLiftCompatibility]

theorem framedDistSeedOrbit_limit_le {ι : Type} (l : Ultrafilter ι) (F : TubeFieldFamily ι) (N₀ : RealFourSpace → MatterSpace → EquationSpace)
    (hF : F.IsAdmissible (l : Filter ι) N₀) {K δ₁ δ₂ R₁ R₃ : ℝ} (G : ι → RealFourSpace → GaugeAmbientAlgebra 2 2)
    (hZ : ∀ᶠ n in (l : Filter ι), IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ (F.lattice n) (F.radius n) (F.nonlinearity n) (F.gaugeElement n) (F.field n) ∧
      IsSmoothUnitaryOn (G n) (tube (F.radius n))) (z : ℂ → FieldSpace) (hS : TendstoSmoothLocally (l : Filter ι) univ (F.gaugeTransformedField G) (pullback z)) :
    ∀ u, R₁ ≤ ‖threeHalvesPow u‖ → framedDistSeedOrbit (complexEmbedding u) (z u).snd ≤ δ₁ := by
  intro u hu
  obtain ⟨-, -, -, -, q5, q6, -⟩ := (Fact.out : RightHandSideProperties)
  set x := complexEmbedding u with hx
  have hpt := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace FieldSpace univ (F.gaugeTransformedField G) (pullback z)).1 _ hS).2.2.1 x (mem_univ _)
  have hdc : Continuous fun v : MatterSpace => framedDistSeedOrbit x v :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun v w => by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact q6 x v w).continuous
  have hT : Tendsto (fun n => framedDistSeedOrbit x (matterProjection (F.gaugeTransformedField G n x))) (l : Filter ι) (𝓝 (framedDistSeedOrbit x (matterProjection (pullback z x)))) :=
    ((hdc.comp matterProjection.continuous).tendsto _).comp hpt
  have hupx : matterProjection (pullback z x) = (z u).snd := by
    show (z (planeComplexCoord x)).snd = (z u).snd; rw [hx, complexCoord_complexEmbedding]
  rw [hupx] at hT
  have hrho := hF.tendsto_radius.eventually (eventually_gt_atTop (threeHalvesRadius x))
  refine le_of_tendsto hT ?_
  filter_upwards [hZ, hrho] with n hn hr
  show framedDistSeedOrbit x (bifundamentalDoubletFirstRep.groupAction (G n x) (F.field n x).snd) ≤ δ₁
  rw [q5 x _ _ (hn.2.mem_unitary x hr)]
  exact hn.1.framedDistSeedOrbit_le_of_le_radius x hr (by rw [hx, threeHalvesRadius_complexEmbedding]; exact hu)

end

end LimitDefectDensityBounds

open LimitDefectDensityBounds in
theorem limitIsWindingOneSolution_holds [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact PlaneLiftCompatibility] :
    LimitIsWindingOneSolution := by
  intro ι l F R₁ R₂ R₃ K δ₁ δ₂ e z h' G hR₁ hpert hδ₁ hδ₂ hF hZ hz hh' hEq heqn hS
  obtain ⟨-, -, -, -, -, -, -, -, -, q10, -⟩ := (Fact.out : RightHandSideProperties)
  have hnear := framedDistSeedOrbit_limit_le l F _ hF G hZ z hS
  have hbd2 : ∀ u, R₁ ≤ ‖threeHalvesPow u‖ → ‖(z u).snd‖ ≤ 2 := fun u hu => by
    have := q10 (complexEmbedding u) (z u).snd
    have := hnear u hu
    linarith
  obtain ⟨u1, u2, -, -, -, u6, -, u8⟩ := (Fact.out : PlaneLiftCompatibility) z hz
  have hR0 : (0 : ℝ) ≤ R₁ := by linarith
  have hRR : (R₁ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = R₁ := by
    rw [← Real.rpow_mul hR0]; norm_num
  refine ⟨⟨hh', hz, hEq, fun u => ?_, fun u hu => ?_, ?_⟩, ?_, hnear⟩
  · have := (u8 R₁ R₂ e hR₁ hpert hbd2).1 (complexEmbedding u)
    rw [u2, complexCoord_complexEmbedding, heqn, sub_self] at this
    exact this.symm
  · apply hbd2
    rw [norm_threeHalvesPow, ← hRR]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hR0 _) hu (by norm_num)
  · exact integrable_of_setIntegral_annulus_le _ (u6.mul continuous_volumeDensity) (fun u => mul_nonneg (defectDensity_branchedCoverMetric_nonneg _ _ _) (volumeDensity_pos u).le)
      (max R₃ 2) (200 * K) fun J hJ => setIntegral_annulus_defectDensity_le l F _ hF G hZ z hz h' hh' hEq hS (max R₃ 2) J
        (le_max_left _ _) (le_max_right _ _) hJ
  · set R := R₁ ^ (2 / 3 : ℝ) with hRdef
    have hRn : 0 ≤ R := Real.rpow_nonneg hR0 _
    have hC : IsCompact (complexEmbedding '' sphere (0 : ℂ) R) := (isCompact_sphere 0 R).image continuous_complexEmbedding
    have hu := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace FieldSpace univ (F.gaugeTransformedField G) (pullback z)).1 _ hS).2.2.2.1 _
      (subset_univ _) hC).1
    have hu' := Metric.tendstoUniformlyOn_iff.mp hu δ₂ hδ₂
    have hrho := hF.tendsto_radius.eventually (eventually_gt_atTop R₁)
    obtain ⟨n, hn, hn2, hn3⟩ := (hZ.and (hu'.and hrho)).exists
    have hnorm : ∀ θ : ℝ, ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R := fun θ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hRn]
    refine hasWindingClass_two_mul_of_gauge_close R δ₂ (F.radius n) (G n) hn.2 (fun u => (F.field n (complexEmbedding u)).snd) (fun u => (z u).snd)
      (fun θ => ?_) hn.1.hasWindingClass fun θ => ?_
    · show threeHalvesRadius _ < F.radius n
      rw [threeHalvesRadius_complexEmbedding, norm_threeHalvesPow, hnorm, hRdef, hRR]; exact hn3
    · set w : ℂ := (R : ℂ) * Complex.exp (θ * Complex.I)
      have hw : complexEmbedding w ∈ complexEmbedding '' sphere (0 : ℂ) R := ⟨w, mem_sphere_zero_iff_norm.mpr (hnorm θ), rfl⟩
      have h1 := hn2 (complexEmbedding w) hw
      have h2 := WithLp.dist_snd_le (pullback z (complexEmbedding w)) (F.gaugeTransformedField G n (complexEmbedding w))
      rw [dist_eq_norm] at h2
      have h3 : (pullback z (complexEmbedding w)).snd = (z w).snd := by show (z (planeComplexCoord (complexEmbedding w))).snd = _; rw [complexCoord_complexEmbedding]
      rw [h3] at h2
      exact lt_of_le_of_lt h2 h1

instance instFactLimitIsWindingOneSolution
    [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact PlaneLiftCompatibility] :
    Fact LimitIsWindingOneSolution := ⟨limitIsWindingOneSolution_holds⟩

end MonopoleEquations
