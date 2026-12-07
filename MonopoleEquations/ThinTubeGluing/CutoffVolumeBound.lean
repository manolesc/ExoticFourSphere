import MonopoleEquations.ThinTubeGluing.NormalizedEnergyDefectBound
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CutoffEnergyEstimate
open ChartIndependentLocalBounds

def normalizedBallVolume (RN : ℝ) : ℝ := ∫ z in {z : ℂ | (0 : ℝ) ≤ ‖threeHalvesPow z‖ ∧ ‖threeHalvesPow z‖ < RN + 1}, (fun _ : ℂ => (1 : ℝ)) z * branchedCoverMetric.volumeDensity z

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {C R θ : ℝ} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {ζ : X → ℝ} {W ε v : ℝ}

theorem volume_radiusCutoff_ne_one_le [Fact TubeChartIntegralFormula] [Fact NormalizedIntegralProperties] [Fact IntegralOfCompatibleFamily] (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN : ℝ}
    (hRN : 0 ≤ RN) (hρ : RN + 1 < ρ) : (S.metric.frameGeometry.frameVolumeMeasure {p | radiusCutoff T RN p ≠ 1}).toReal ≤ normalizedBallVolume RN * L.area := by
  have hd := h.quantitativeControl.qualitative.hasDiagonalTransitions
  haveI : IsFiniteMeasure S.metric.frameGeometry.frameVolumeMeasure := ((Fact.out : IntegralOfCompatibleFamily) X 𝒜 S.metric.frameGeometry).1
  have hρ0 : 0 ≤ ρ := by linarith
  set A := {p | 0 ≤ T.radius p ∧ T.radius p < RN + 1} with hA
  have hsub : {p | radiusCutoff T RN p ≠ 1} ⊆ A := fun p hp => by
    refine ⟨radius_nonneg T ?_ p, ?_⟩
    · exact hρ0
    · by_contra hc; push Not at hc; exact hp (smoothStepProfile_eq_one_of_add_one_le hc)
  obtain ⟨-, heq⟩ := (Fact.out : TubeChartIntegralFormula) X 𝒜 B S.metric Ω L ρ T hd (fun _ => (1 : ℝ)) 0 (RN + 1) hρ
    continuousOn_const
  have hK := ((Fact.out : NormalizedIntegralProperties) L ρ (fun _ => (1 : ℝ)) continuousOn_const (fun _ _ => zero_le_one) 0 (RN + 1)
    hρ).2.2.2.2.2.1 (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  have h1 : (S.metric.frameGeometry.frameVolumeMeasure A).toReal = L.area * normalizedBallVolume RN := by
    have := heq
    rw [setIntegral_const, smul_eq_mul, mul_one] at this
    rw [Measure.real_def] at this
    rw [this]; congr 1
  calc (S.metric.frameGeometry.frameVolumeMeasure {p | radiusCutoff T RN p ≠ 1}).toReal ≤ (S.metric.frameGeometry.frameVolumeMeasure A).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = normalizedBallVolume RN * L.area := by rw [h1, mul_comm]

theorem pinned_radiusCutoff_of_isThinTubeEnd [Fact TubeChartRadiusProperties] [Fact TubeChartIntegralFormula] [Fact NormalizedIntegralProperties] [Fact IntegralOfCompatibleFamily] [Fact CoverCoordinateDeckProperties]
    (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN C' j K₁ η l Lb : ℝ} (hθ : 0 < θ) (hRN : 4 ≤ RN)
    (hs : RN + 2 ≤ 1 / θ) (hC : C ≤ C') (h1C : 1 ≤ C') (hc : ∀ t, |deriv Real.smoothTransition t| ≤ C')
    (hη : (|normalizedBallVolume RN| + 2) * θ ≤ η) (hR : j + 10 ≤ R) (hl : 1 ≤ l) (hKl : |K₁| * Lb ≤ l)
    (hQ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a, 1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 +
      ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ Lb)
    (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (hX : T.IsAdmissiblePerturbation RN θ Xp) :
    S.APrioriHypotheses Ω {p | S.depth p ≤ R} (radiusCutoff T RN) (boostFactor S R l) Xp C' j R K₁ W (2 * L.area) (normalizedBallVolume RN * L.area) η := by
  have hρ : RN + 1 < ρ := by linarith [h.one_div_add_four_le_length]
  have har := deckLattice_area_pos L
  have hεa : ε ≤ 2 * L.area := by linarith [h.eps_nonneg_and_le_area.2]
  refine ⟨quantitativeControl_radiusCutoff h hRN hρ hs hC hc hεa (volume_radiusCutoff_ne_one_le h (by linarith) hρ), hR, ⟨h.width_pos_le_one_and_area_le.1, h.width_pos_le_one_and_area_le.2.1⟩, ⟨by linarith, ?_⟩,
    isCouplingBoost_boostFactor h.quantitativeControl.qualitative hR hl hKl hQ, ⟨fun a x hx w hw => hX.eq_zero_of_ten_le_norm_or_inv_le_radius a x hx w ?_, fun a x hx w => (hX.norm_le_one a x hx w).trans h1C, ?_⟩⟩
  · have hA := h.width_pos_le_one_and_area_le.2.2
    have hW := h.width_pos_le_one_and_area_le.1
    have hk : normalizedBallVolume RN ≤ |normalizedBallVolume RN| := le_abs_self _
    calc 2 * L.area + normalizedBallVolume RN * L.area ≤ (|normalizedBallVolume RN| + 2) * L.area := by nlinarith
      _ ≤ (|normalizedBallVolume RN| + 2) * (θ * W) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = ((|normalizedBallVolume RN| + 2) * θ) * W := by ring
      _ ≤ η * W := mul_le_mul_of_nonneg_right hη hW.le
  · rcases hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (inv_lt_radius_of_neg_four_lt_depth h _ (by show -4 < S.depth ((𝒜.chart a).symm x); have : -3 ≤ 𝒜.localize S.depth a x := hw; exact lt_of_lt_of_le (by norm_num) this)).le
  · obtain ⟨om, hom, hint, hb⟩ := hX.exists_continuous_bound_integral_sq_le_area
    exact ⟨om, hom, hint.trans (by linarith), fun a x hx w hz => hb a x hx w (lt_of_smoothStepProfile_ne_zero hz).le⟩

theorem exists_depth_nonneg [Fact CoverCoordinateDeckProperties] (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) (hρ : 2 ≤ ρ) :
    ∃ p, 0 ≤ S.depth p := by
  obtain ⟨-, -, -, -, -, hsR, hpt, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  set r : ℝ := (ρ - 1) ^ (2 / 3 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  set x : RealFourSpace := ofCoords (r : ℂ) 0 0
  have hx : threeHalvesRadius x = ρ - 1 := by
    rw [(hsR x).1, (hpt (r : ℂ) 0 0).1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, hr,
      ← Real.rpow_mul (by linarith)]
    norm_num
  have hxT : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith
  exact ⟨T.coveringMap x, (h.depth_bounds_on_tube x hxT).2.2 (by linarith)⟩

end
end CutoffEnergyEstimate
end MonopoleEquations
