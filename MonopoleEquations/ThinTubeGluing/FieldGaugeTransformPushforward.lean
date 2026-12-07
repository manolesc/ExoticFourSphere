import MonopoleEquations.ThinTubeGluing.IteratedDerivativePartBounds
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext m
  simp only [leftRightMulCLM, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, piLpProj_apply, smul_eq_mul, ContinuousLinearMap.one_apply]
  fin_cases m <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four]

theorem fieldSymmetryAction_one_one_fst (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst i = InfinitesimalGaugeAlgebra.adjointAction g (v.fst i) := by
  simp only [fieldSymmetryAction, star_one, leftRightMulCLM_one_one]
  exact cotangentTensorMap_one_apply _ _ _

theorem fieldSymmetryAction_one_one_snd (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).snd = bifundamentalDoubletFirstRep.groupAction g v.snd := by
  simp only [fieldSymmetryAction, actP_one_one_eq_groupAction]; rfl

theorem norm_fieldSymmetryAction_one_one {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) :
    ‖fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v‖ = ‖v‖ := by
  have h1 : ‖(fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst‖ = ‖v.fst‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fieldSymmetryAction_one_one_fst, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg]
  have h2 : ‖(fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).snd‖ = ‖v.snd‖ := by
    rw [fieldSymmetryAction_one_one_snd, bifundamentalDoubletFirstRep_valid.norm_groupAction hg]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, h1, h2]

theorem fieldGaugeTransform_congr {e : Frame} {g₁ g₂ : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₁ c₂ : RealFourSpace → FieldSpace} {U : Set RealFourSpace} (hU : IsOpen U)
    (hg : EqOn g₁ g₂ U) {x : RealFourSpace} (hx : x ∈ U) (hc : c₁ x = c₂ x) : fieldGaugeTransform e g₁ c₁ x = fieldGaugeTransform e g₂ c₂ x := by
  have hev : g₁ =ᶠ[𝓝 x] g₂ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hg hy
  have hd : fderiv ℝ g₁ x = fderiv ℝ g₂ x := hev.fderiv_eq
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, potentialPart, hd, hg hx, hc]

theorem fieldGaugeTransform_one (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : fieldGaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra 2 2)) c x = c x := by
  have h0 : fderiv ℝ (fun _ : RealFourSpace => (1 : GaugeAmbientAlgebra 2 2)) x = 0 := by simp
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, potentialPart, h0, ContinuousLinearMap.zero_apply,
    zero_mul, map_zero, sub_zero, InfinitesimalGaugeAlgebra.adjointAction_one, ContinuousLinearMap.one_apply, bifundamentalDoubletFirstRep_valid.groupAction_one]
  rfl

theorem fieldGaugeTransform_comp [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} (hBg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N)
    {w : RealFourSpace → FieldSpace} (hw : ContDiffOn ℝ ∞ w (tube ρ)) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g (tube ρ))
    (hg' : IsSmoothUnitaryOn g' (tube ρ)) : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g w)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * g x) w) (tube ρ) :=
  (((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) N w (orthonormalFrame_isSmoothOn_tube ρ) hBg.contDiffOn_rhs hw hBg.map_groupAction).2.2.2.2.2 g hg).2.2.2.1 g' hg'

theorem fieldGaugeTransform_sub_eq [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} (hBg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N)
    {w : RealFourSpace → FieldSpace} (hw : ContDiffOn ℝ ∞ w (tube ρ)) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g (tube ρ)) (w' : RealFourSpace → FieldSpace)
    {x : RealFourSpace} (hx : x ∈ tube ρ) : fieldGaugeTransform branchedCoverMetric.orthonormalFrame g w' x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame g w x = fieldSymmetryAction (1, 1, g x) (w' x - w x) :=
  ((((Fact.out : DeformationOperatorCalculus).2 branchedCoverMetric.orthonormalFrame (tube ρ) N w (orthonormalFrame_isSmoothOn_tube ρ) hBg.contDiffOn_rhs hw hBg.map_groupAction).2.2.2.2.2 g hg).2.2.1 x hx).2.2 w'

theorem isSmoothUnitaryOn_star {U : Set RealFourSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryOn H U) : IsSmoothUnitaryOn (fun x => star (H x)) U :=
  ⟨contDiffOn_star hH.contDiffOn, fun x hx => Unitary.star_mem (hH.mem_unitary x hx)⟩

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem exists_gaugeTransformation_pushforward [Fact TubeChartPushforwardExists] [Fact TubeChartPullbackOperatorProperties] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {S : ConformalStructureData B}
    (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {N : RealFourSpace → MatterSpace → EquationSpace} (hBg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (hH : IsDeckGaugeIntertwiner L ρ h screwMotionLift H) {r : ℝ} (hr : r < ρ)
    {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsEquivariantGaugeTrivialFar L ρ h r g) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) :
    ∃ gX, B.IsGaugeTransformation gX ∧ (∀ a, ∀ y ∈ 𝒜.chartTarget a, r ≤ T.radius ((𝒜.chart a).symm y) → gX a y = 1) ∧
      ∀ x ∈ tube ρ, fieldGaugeTransform branchedCoverMetric.orthonormalFrame g (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c)) x =
        fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig (S.metric.applyGauge gX c)) x := by
  have hG' := isDeckEquivariantGauge_conj hh hg hH
  obtain ⟨gX, hgX, hpG, hone⟩ := ((Fact.out : TubeChartPushforwardExists) X 𝒜 B S.metric Ω L ρ T hd).2.2.1 _ r hr hG'
  refine ⟨gX, hgX, hone, fun x hx => ?_⟩
  obtain ⟨-, -, -, -, hY, -⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, -, -, hcf⟩ := hY univ isOpen_univ
  obtain ⟨-, -, hgauge, -⟩ := hcf c (isSmoothConfigurationOver_univ hc)
  have hpc := (contDiffOn_pullbackConfig_and_isDeckEquivariantField T hd hc).1
  have hHs := isSmoothUnitaryOn_star hH.isSmoothUnitaryOn
  have hTo := isOpen_tube ρ
  have e1 : fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig (S.metric.applyGauge gX c)) x =
      fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun y => H y * g y * star (H y)) (T.pullbackConfig c)) x := by
    refine fieldGaugeTransform_congr hTo (fun _ _ => rfl) hx ?_
    rw [hgauge gX hgX (mem_tube_inter_preimage_univ T hx)]
    exact fieldGaugeTransform_congr hTo hpG hx rfl
  rw [e1, fieldGaugeTransform_comp hBg hpc hG'.isSmoothUnitaryOn hHs hx, fieldGaugeTransform_comp hBg hpc hHs hg.isSmoothUnitaryOn hx]
  refine fieldGaugeTransform_congr hTo (fun y hy => ?_) hx rfl
  show g y * star (H y) = star (H y) * (H y * g y * star (H y))
  rw [← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem (hH.isSmoothUnitaryOn.mem_unitary y hy), one_mul]

end

end TubeModelComparison
end MonopoleEquations
