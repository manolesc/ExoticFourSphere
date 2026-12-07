import MonopoleEquations.ThinTubeGluing.NormalizedIntegral
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CutoffEnergyEstimate
open ChartIndependentLocalBounds

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {C R θ : ℝ} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {ζ : X → ℝ} {W ε v : ℝ}

theorem eventuallyConst_conformalFactor_and_cutoff_eq_zero (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (hR : 4 ≤ R) : ∀ x ∈ tube ρ,
    (S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) ∧ (threeHalvesRadius x ≤ 1 → S.cutoff (T.coveringMap x) = 0) :=
  fun x hx => ⟨h.conformalFactor_eventuallyEq_const _ (by linarith [depth_coveringMap_le_two_of_mem_tube h hx]), (h.cutoff_values_on_tube x hx).2⟩

theorem normalizedIntegral_comp_coveringMap_le [Fact TubeChartIntegralFormula] [Fact CoverCoordinateDeckProperties] (hd : B.HasDiagonalTransitions) {u : X → ℝ} (hu : Continuous u)
    (hu0 : ∀ p, 0 ≤ u p) (hi : Integrable u S.metric.frameGeometry.frameVolumeMeasure) {ρ₁ ρ' : ℝ} (hρ' : ρ' < ρ) :
    L.normalizedIntegral ρ₁ ρ' (u ∘ T.coveringMap) ≤ (∫ p, u p ∂S.metric.frameGeometry.frameVolumeMeasure) / L.area := by
  obtain ⟨-, heq⟩ := (Fact.out : TubeChartIntegralFormula) X 𝒜 B S.metric Ω L ρ T hd u ρ₁ ρ' hρ' hu.continuousOn
  rw [le_div_iff₀ (deckLattice_area_pos L), mul_comm, ← heq]
  exact setIntegral_le_integral hi (Eventually.of_forall hu0)

theorem defectDensity_nonneg [Fact DoubletFirstMomentNormSqDecomp] (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : 0 ≤ frameDefectDensity e c x := by
  have := ((Fact.out : DoubletFirstMomentNormSqDecomp) 1 3 (c x).snd).2 le_rfl (by norm_num)
  unfold frameDefectDensity; positivity

theorem normalizedIntegral_energy_le_of_defect_le [Fact TubeChartIntegralFormula] [Fact TubeChartPullbackOperatorProperties] [Fact SeedCompatibleOnTube] [Fact ScalarsCurrentsChartIndependent] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties]
    [Fact IntegralOfCompatibleFamily] [Fact LocalNotionsUnivIffAndRestrict] [Fact DoubletFirstMomentNormSqDecomp] [Fact TubeChartRadiusProperties] [Fact AtlasPropertiesHold] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN j Kp D : ℝ} (hR : 4 ≤ R) (hRN : 4 ≤ RN)
    (hρ : RN + 1 < ρ) (hj : 2 ≤ j) (hKp : 0 ≤ Kp) (hpol : ∀ v, distSeedOrbit v ^ 2 ≤ Kp * seedOrbitPolynomial v)
    (hpol0 : ∀ v, 0 ≤ seedOrbitPolynomial v) (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.metric.IsSmoothConfiguration c)
    (hD : S.cutoffDefectEnergy (radiusCutoff T RN) (fun p => stepCutoff j (S.depth p)) c ≤ D) (ρ' : ℝ) (hρ' : ρ' < ρ) :
    L.normalizedIntegral 0 ρ' (fun x => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (T.pullbackConfig c)) x‖ ^ 2) ≤ D / L.area ∧
    L.normalizedIntegral (RN + 1) ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x + framedDistSeedOrbit x (T.pullbackConfig c x).snd ^ 2) ≤ (1 + Kp) * (D / L.area) := by
  have hd := h.quantitativeControl.qualitative.hasDiagonalTransitions
  have hA0 := (@Fact.out AtlasPropertiesHold _)
  have hA : 𝒜.IsAdmissible := hA0 𝒜
  have hIS := (Fact.out : IntegralOfCompatibleFamily) X 𝒜 S.metric.frameGeometry
  have hcc := ((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω h.quantitativeControl.qualitative).1 c hc
  have hOv := (@Fact.out LocalNotionsUnivIffAndRestrict _)
  have hcov : S.metric.IsSmoothConfigurationOn univ c := (hOv S.metric firstRepCouplings c c).1.2 hc
  set χ : X → ℝ := fun p => stepCutoff j (S.depth p) with hχ
  have hχc : Continuous χ :=
    (Real.smoothTransition.contDiff (n := 0)).continuous.comp (continuous_const.sub h.quantitativeControl.qualitative.contMDiff_depth.continuous)
  have hχ0 : ∀ p, 0 ≤ χ p := fun p => Real.smoothTransition.nonneg _
  have hχ1 : ∀ x ∈ tube ρ, χ (T.coveringMap x) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith [depth_coveringMap_le_two_of_mem_tube h hx])
  have hζc : Continuous (radiusCutoff T RN) := (contMDiff_radiusCutoff_and_norm_covariantDeriv_le (S := S) (T := T) hd hRN hρ).1.continuous
  set u1 := 𝒜.globalize (fun a x => 𝒜.localize χ a x * S.antiSelfDualFieldStrengthSq c a x) with hu1
  have hu1f : 𝒜.IsContinuous (fun a x => 𝒜.localize χ a x * S.antiSelfDualFieldStrengthSq c a x) := isContinuous_mul (hA.continuous_localize hχc) hcc.1
  have hu1c : Continuous u1 := hA.continuous_globalize hu1f
  have hu1i : Integrable u1 S.metric.frameGeometry.frameVolumeMeasure := (hIS.2.1 _ hu1f.1 hu1f.2).2.1
  have hu1_0 : ∀ p, 0 ≤ u1 p := fun p => by
    rw [hu1, globalize_localize_mul]; exact mul_nonneg (hχ0 p) (by unfold FiniteAtlas.globalize ConformalStructureData.antiSelfDualFieldStrengthSq; positivity)
  have hsupp : tsupport (fun p => χ p * radiusCutoff T RN p ^ 2) ⊆ Ω :=
    (closure_mono (s := Function.support (fun p => χ p * radiusCutoff T RN p ^ 2)) (t := Function.support (radiusCutoff T RN))
      fun p hp => Function.mem_support.mpr fun h0 => Function.mem_support.mp hp (by simp only [h0]; ring)).trans
      (tsupport_radiusCutoff_subset h hRN)
  set u2 := 𝒜.globalize (fun a x => 𝒜.localize (fun p => χ p * radiusCutoff T RN p ^ 2) a x * S.localDefectDensity c a x) with hu2
  have hu2f : 𝒜.IsContinuous (fun a x => 𝒜.localize (fun p => χ p * radiusCutoff T RN p ^ 2) a x * S.localDefectDensity c a x) :=
    (hcc.2.2 _ (hχc.mul (hζc.pow 2)) hsupp).1
  have hu2c : Continuous u2 := hA.continuous_globalize hu2f
  have hu2i : Integrable u2 S.metric.frameGeometry.frameVolumeMeasure := (hIS.2.1 _ hu2f.1 hu2f.2).2.1
  have hdens0 : ∀ a x, 0 ≤ S.localDefectDensity c a x := fun a x => by
    have := hpol0 (c.matterField a x); unfold ConformalStructureData.localDefectDensity defectDensity; positivity
  have hdens_pol : ∀ a x, seedOrbitPolynomial (c.matterField a x) ≤ S.localDefectDensity c a x := fun a x => by
    unfold ConformalStructureData.localDefectDensity defectDensity
    linarith [sq_nonneg ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x‖, sq_nonneg ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x‖]
  have hu2_0 : ∀ p, 0 ≤ u2 p := fun p => by
    rw [hu2, globalize_localize_mul]
    exact mul_nonneg (mul_nonneg (hχ0 p) (sq_nonneg _)) (hdens0 _ _)
  have hsplit : S.cutoffDefectEnergy (radiusCutoff T RN) χ c = (∫ p, u2 p ∂S.metric.frameGeometry.frameVolumeMeasure) + ∫ p, u1 p ∂S.metric.frameGeometry.frameVolumeMeasure := rfl
  have hI1 : (∫ p, u1 p ∂S.metric.frameGeometry.frameVolumeMeasure) ≤ D := by
    have : 0 ≤ ∫ p, u2 p ∂S.metric.frameGeometry.frameVolumeMeasure := integral_nonneg (fun p => hu2_0 p); rw [hsplit] at hD; linarith
  have hI2 : (∫ p, u2 p ∂S.metric.frameGeometry.frameVolumeMeasure) ≤ D := by
    have : 0 ≤ ∫ p, u1 p ∂S.metric.frameGeometry.frameVolumeMeasure := integral_nonneg (fun p => hu1_0 p); rw [hsplit] at hD; linarith
  have hops := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, -, -, hYc⟩ := hops.2.2.2.2.1 univ isOpen_univ
  have hpc := (hYc c hcov).2.1
  have htop := ((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).1
  constructor
  · calc L.normalizedIntegral 0 ρ' (fun x => ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (T.pullbackConfig c)) x‖ ^ 2) = L.normalizedIntegral 0 ρ' (u1 ∘ T.coveringMap) :=
          normalizedIntegral_congr L fun x h1 h2 => ?_
      _ ≤ (∫ p, u1 p ∂S.metric.frameGeometry.frameVolumeMeasure) / L.area := normalizedIntegral_comp_coveringMap_le hd hu1c hu1_0 hu1i hρ'
      _ ≤ D / L.area := div_le_div_of_nonneg_right hI1 (deckLattice_area_pos L).le
    have hx : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith
    rw [Function.comp, hu1, globalize_localize_mul, hχ1 x hx, one_mul, (hpc x ⟨hx, trivial⟩).2.2.2.1]
    rfl
  · set g : RealFourSpace → ℝ := fun x => (1 + Kp) * u2 (T.coveringMap x) with hg
    have hgc : ContinuousOn g (tube ρ) := continuousOn_const.mul (hu2c.comp_continuousOn T.continuousOn_coveringMap)
    have hg0 : ∀ x ∈ tube ρ, 0 ≤ g x := fun x _ => mul_nonneg (by linarith) (hu2_0 _)
    have hint := ((Fact.out : NormalizedIntegralProperties) L ρ g hgc hg0 (RN + 1) ρ' hρ').2.1
    have hseed := (Fact.out : SeedCompatibleOnTube) δ₀ n hT X 𝒜 B S Ω L ρ T h.quantitativeControl.qualitative (eventuallyConst_conformalFactor_and_cutoff_eq_zero h hR)
    calc L.normalizedIntegral (RN + 1) ρ' (fun x => frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x + framedDistSeedOrbit x (T.pullbackConfig c x).snd ^ 2) ≤ L.normalizedIntegral (RN + 1) ρ' g :=
          normalizedIntegral_mono L (fun x _ _ => add_nonneg (defectDensity_nonneg _ _ _) (sq_nonneg _)) hint fun x h1 h2 => ?_
      _ = (1 + Kp) * L.normalizedIntegral (RN + 1) ρ' (u2 ∘ T.coveringMap) := normalizedIntegral_const_mul L _ _ _ _
      _ ≤ (1 + Kp) * ((∫ p, u2 p ∂S.metric.frameGeometry.frameVolumeMeasure) / L.area) :=
          mul_le_mul_of_nonneg_left (normalizedIntegral_comp_coveringMap_le hd hu2c hu2_0 hu2i hρ') (by linarith)
      _ ≤ (1 + Kp) * (D / L.area) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hI2 (deckLattice_area_pos L).le) (by linarith)
    have hx : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith
    have hx1 : 1 < threeHalvesRadius x := by linarith
    have hmem := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec
    obtain ⟨-, -, hcs⟩ := hseed.2.2.2 x hx hx1 (𝒜.chartIndex (T.coveringMap x)) hmem
    obtain ⟨hdf, hdS⟩ := hcs c hc
    have hz : radiusCutoff T RN (T.coveringMap x) = 1 := by
      show smoothStepProfile RN (T.radius (T.coveringMap x)) = 1
      rw [htop x hx]; exact smoothStepProfile_eq_one_of_add_one_le h1
    have hgx : g x = (1 + Kp) * S.localDefectDensity c (𝒜.chartIndex (T.coveringMap x)) (𝒜.chart (𝒜.chartIndex (T.coveringMap x)) (T.coveringMap x)) := by
      rw [hg]; simp only; rw [hu2, globalize_localize_mul, hχ1 x hx, hz]; simp only [one_pow, one_mul]; rfl
    rw [hgx, hdS]
    have h3 := hpol (c.matterField (𝒜.chartIndex (T.coveringMap x)) (𝒜.chart (𝒜.chartIndex (T.coveringMap x)) (T.coveringMap x)))
    have h4 := hdens_pol (𝒜.chartIndex (T.coveringMap x)) (𝒜.chart (𝒜.chartIndex (T.coveringMap x)) (T.coveringMap x))
    nlinarith

end
end CutoffEnergyEstimate
end MonopoleEquations
