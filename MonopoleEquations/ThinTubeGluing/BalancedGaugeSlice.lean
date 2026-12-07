import MonopoleEquations.ThinTubeGluing.GlobalSmoothSectionFields
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem balancedGaugeCondition_congr_of_eventuallyEq {e : Frame} {c v v' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : v =ᶠ[𝓝 x] v') : balancedGaugeCondition e c v x = balancedGaugeCondition e c v' x := by
  have h1 : potentialPart v =ᶠ[𝓝 x] potentialPart v' := h.mono fun y hy => by simp only [potentialPart, hy]
  have hd : fderiv ℝ (potentialPart v) x = fderiv ℝ (potentialPart v') x := h1.fderiv_eq
  have h0 : v x = v' x := h.eq_of_nhds
  unfold balancedGaugeCondition codiffSelfDualOperator covariantFirstOrderOperator covariantDerivAlong Frame.directionalDeriv
  rw [hd, h1.eq_of_nhds, h0]

theorem contDiffOn_adjointAction {U : Set RealFourSpace} {k : RealFourSpace → GaugeAmbientAlgebra 2 2} {ξ : RealFourSpace → GaugeAlgebra} (hk : ContDiffOn ℝ ∞ k U)
    (hξ : ContDiffOn ℝ ∞ ξ U) : ContDiffOn ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.adjointAction (k x) (ξ x)) U :=
  (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hk).clm_apply hξ

theorem isDeckEquivariantGaugeAlgebra_adjointAction_star [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {h h' : GaugeAmbientAlgebra 2 2} {H : RealFourSpace → GaugeAmbientAlgebra 2 2} {ξ : RealFourSpace → GaugeAlgebra}
    (hξ : ∀ x ∈ tube ρ, ξ x = InfinitesimalGaugeAlgebra.adjointAction h' (ξ (L.screwMotion x)) ∧ ξ x = ξ (L.translation x)) (hH : IsDeckGaugeIntertwiner L ρ h h' H) :
    IsDeckEquivariantGaugeAlgebra L ρ h (fun x => InfinitesimalGaugeAlgebra.adjointAction (star (H x)) (ξ x)) := by
  obtain ⟨γ, hγ, γ', hγ', hHe⟩ := hH.exists_kernel_intertwining
  have gf := (ineffectiveKernel_properties).2.2
  intro x hx
  have hx' := screwMotion_mem_tube (L := L) hx
  have hHu := hH.isSmoothUnitaryOn.mem_unitary x hx
  have hHu' := hH.isSmoothUnitaryOn.mem_unitary _ hx'
  obtain ⟨e1, e2⟩ := hHe x hx
  have hc : ∀ g, γ * g = g * γ := (gf γ hγ).2.1
  have hAd : ∀ g, InfinitesimalGaugeAlgebra.adjointAction (γ * g) = InfinitesimalGaugeAlgebra.adjointAction g := fun g => by rw [InfinitesimalGaugeAlgebra.adjointAction_mul, (gf γ hγ).2.2.1, one_mul]
  have hAd' : ∀ g, InfinitesimalGaugeAlgebra.adjointAction (g * star γ') = InfinitesimalGaugeAlgebra.adjointAction g := fun g => by
    rw [InfinitesimalGaugeAlgebra.adjointAction_mul, (gf _ (gf γ' hγ').1).2.2.1, mul_one]
  constructor
  · have key : h * star (H (L.screwMotion x)) = γ * (star (H x) * h') := by
      have : H x * (h * star (H (L.screwMotion x))) = H x * (γ * (star (H x) * h')) := by
        rw [← mul_assoc, e1, mul_assoc, Unitary.mul_star_self_of_mem hHu', mul_one, ← mul_assoc (H x),
          ← hc (H x), mul_assoc, ← mul_assoc (H x), Unitary.mul_star_self_of_mem hHu, one_mul]
      have hinj := congrArg (fun w => star (H x) * w) this
      simpa only [← mul_assoc, Unitary.star_mul_self_of_mem hHu, one_mul] using hinj
    show InfinitesimalGaugeAlgebra.adjointAction (star (H x)) (ξ x) = InfinitesimalGaugeAlgebra.adjointAction h (InfinitesimalGaugeAlgebra.adjointAction (star (H (L.screwMotion x))) (ξ (L.screwMotion x)))
    rw [(hξ x hx).1, show ∀ a b (w : GaugeAlgebra), InfinitesimalGaugeAlgebra.adjointAction a (InfinitesimalGaugeAlgebra.adjointAction b w) = InfinitesimalGaugeAlgebra.adjointAction (a * b) w from fun a b w => by
      rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl, show ∀ a b (w : GaugeAlgebra), InfinitesimalGaugeAlgebra.adjointAction a (InfinitesimalGaugeAlgebra.adjointAction b w) = InfinitesimalGaugeAlgebra.adjointAction (a * b) w from fun a b w => by
      rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl, key, hAd]
  · show InfinitesimalGaugeAlgebra.adjointAction (star (H x)) (ξ x) = InfinitesimalGaugeAlgebra.adjointAction (star (H (L.translation x))) (ξ (L.translation x))
    rw [← (hξ x hx).2, e2, star_mul, hAd']

theorem infinitesimalGaugeAction_zero (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : infinitesimalGaugeAction e c (fun _ => (0 : GaugeAlgebra)) x = 0 := by
  simp [infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]
  rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem isSmoothSectionOn_univ_of_isSmoothSection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u : 𝒜.LocalFamily W} (h : κ.IsSmoothSection u) : κ.IsSmoothSectionOn univ u :=
  ⟨fun a => by rw [chartTargetOver_univ]; exact h.1 a, fun a b x hx => h.2 a b x hx.1⟩

theorem exists_balancedGaugeCondition_pullback_slice [Fact TubeChartPullbackOperatorProperties] [Fact OperatorsGaugeEquivariant] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [Fact ExistsBalancedSliceProjection] {S : ConformalStructureData B}
    (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {N : RealFourSpace → MatterSpace → EquationSpace} (hBg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N)
    {NX : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (hNX : IsEquivariantPointwisePerturbation B (fun _ => NX)) {z c2 : Configuration 𝒜 2 2 RepresentationSpace}
    (hz : S.metric.IsSmoothConfiguration z) (hirr : S.metric.HasTrivialStabilizer z) (hc2 : S.metric.IsSmoothConfiguration c2) {y : Fin 4 → ℝ} {H : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hH : IsDeckGaugeIntertwiner L ρ (typeIsotropy y) screwMotionLift H) {vg : RealFourSpace → FieldSpace}
    (hvg : ∀ x ∈ tube ρ, vg x = fieldSymmetryAction (1, 1, star (H x)) (T.pullbackConfig c2 x - T.pullbackConfig z x)) :
    ∃ ξc : RealFourSpace → GaugeAlgebra, ContDiffOn ℝ ∞ ξc (tube ρ) ∧ IsDeckEquivariantGaugeAlgebra L ρ (typeIsotropy y) ξc ∧
      (∀ x ∈ tube ρ, balancedGaugeCondition branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z))
        (vg - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z)) ξc) x = 0) ∧
      ∃ w : 𝒜.LocalFamily FieldSpace, B.configCocycle.IsSmoothSection w ∧
        S.metric.frameGeometry.integral (fun a x => ‖w a x‖ ^ 2) ≤ 6 * S.metric.frameGeometry.integral (fun a x => ‖(c2.toFields - z.toFields) a x‖ ^ 2) ∧
        ∀ x ∈ tube ρ, ‖vg x - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z)) ξc x‖ =
          ‖𝒜.globalize (fun a y => ‖w a y‖) (T.coveringMap x)‖ := by
  have hψ : B.configCocycle.IsSmoothSection (c2.toFields - z.toFields) :=
    isSmoothSection_of_isSmoothSectionOn_univ (toFields_sub_isSmoothSectionOn_and_pullback T hd isOpen_univ (isSmoothConfigurationOver_univ hz) (isSmoothConfigurationOver_univ hc2)).1
  have hpX := (toFields_sub_isSmoothSectionOn_and_pullback T hd isOpen_univ (isSmoothConfigurationOver_univ hz) (isSmoothConfigurationOver_univ hc2)).2.1
  obtain ⟨ξX, hξX, hgfX, hineq⟩ := (Fact.out : ExistsBalancedSliceProjection) X 𝒜 B S.metric z hz hirr _ hψ
  obtain ⟨-, -, -, -, hYf, -⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, hvcl, hξcl, hcf⟩ := hYf univ isOpen_univ
  obtain ⟨hzs, -, -, -, hinf, hgf⟩ := hcf z (isSmoothConfigurationOver_univ hz)
  obtain ⟨hIo, hIeq⟩ := hinf ξX (isSmoothSectionOn_univ_of_isSmoothSection hξX)
  obtain ⟨hpLs, hpLe⟩ := hξcl ξX (isSmoothSectionOn_univ_of_isSmoothSection hξX)
  have hCA := (@Fact.out HasSmoothSectionCalculus inferInstance) S.metric.frameGeometry B.configCocycle B.configCocycle
  set I : 𝒜.LocalFamily FieldSpace := fun a => infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) (ξX a) with hIdef
  have hIs : B.configCocycle.IsSmoothSection I := isSmoothSection_of_isSmoothSectionOn_univ hIo
  have hws : B.configCocycle.IsSmoothSection (fun a x => (c2.toFields - z.toFields) a x - I a x) := hCA.isSmoothSection_sub hψ hIs
  set w : 𝒜.LocalFamily FieldSpace := fun a x => (c2.toFields - z.toFields) a x - I a x with hwdef
  have hwo := isSmoothSectionOn_univ_of_isSmoothSection hws
  obtain ⟨hpXws, -⟩ := hvcl w hwo
  have hTo := isOpen_tube ρ
  have hHs := isSmoothUnitaryOn_star hH.isSmoothUnitaryOn
  have hpzs : ContDiffOn ℝ ∞ (T.pullbackConfig z) (tube ρ) := hzs.mono fun x hx => mem_tube_inter_preimage_univ T hx
  have hpLs' : ContDiffOn ℝ ∞ (T.pullbackGaugeAlgebra ξX) (tube ρ) := hpLs.mono fun x hx => mem_tube_inter_preimage_univ T hx
  have hpXws' : ContDiffOn ℝ ∞ (T.pullbackField w) (tube ρ) := hpXws.mono fun x hx => mem_tube_inter_preimage_univ T hx
  set ξc : RealFourSpace → GaugeAlgebra := fun x => InfinitesimalGaugeAlgebra.adjointAction (star (H x)) (T.pullbackGaugeAlgebra ξX x) with hξc
  have hGI := fun x (hx : x ∈ tube ρ) => (Fact.out : OperatorsGaugeEquivariant) branchedCoverMetric.orthonormalFrame (tube ρ) N (T.pullbackConfig z) (T.pullbackField w) (T.pullbackGaugeAlgebra ξX)
    (fun x => star (H x)) (orthonormalFrame_isSmoothOn_tube ρ) hBg.contDiffOn_rhs hBg.map_groupAction hpzs hpXws' hpLs' hHs x hx
  have hkey : ∀ x ∈ tube ρ, vg x - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z)) ξc x =
      fieldSymmetryAction (1, 1, star (H x)) (T.pullbackField w x) := by
    intro x hx
    have e := hpX (mem_tube_inter_preimage_univ T hx)
    simp only [Pi.sub_apply] at e
    rw [hvg x hx, (hGI x hx).1, ← map_sub, ← e, ← hIeq (mem_tube_inter_preimage_univ T hx)]
    congr 1
    simp only [TubeCoveringChart.pullbackField, hwdef, map_sub]
  refine ⟨ξc, contDiffOn_adjointAction (contDiffOn_star hH.isSmoothUnitaryOn.contDiffOn) hpLs', isDeckEquivariantGaugeAlgebra_adjointAction_star (fun x hx => hpLe x (mem_tube_inter_preimage_univ T hx)) hH,
    fun x hx => ?_, w, hws, ?_, fun x hx => ?_⟩
  · have hev : (vg - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z)) ξc) =ᶠ[𝓝 x]
        fun y => fieldSymmetryAction (1, 1, star (H y)) (T.pullbackField w y) := by
      filter_upwards [hTo.mem_nhds hx] with y hy
      exact hkey y hy
    rw [balancedGaugeCondition_congr_of_eventuallyEq hev, (hGI x hx).2.1, (hgf w _ hwo hNX x (mem_tube_inter_preimage_univ T hx)).1]
    have h0 := hgfX (T.chartIndex x) (T.chartCoord x) ((𝒜.chart (T.chartIndex x)).map_source ((finiteAtlas_chartProperties 𝒜).mem_chart_chartIndex_source _))
    have h0' : balancedGaugeCondition (S.metric.frame (T.chartIndex x)) (z.toFields (T.chartIndex x)) (w (T.chartIndex x)) (T.chartCoord x) = 0 := h0
    simp only [TubeCoveringChart.pullbackGaugeAlgebra]
    rw [h0', map_zero, map_zero]
  · have h6 := hineq 0 ((@Fact.out HasSmoothSectionCalculus inferInstance) S.metric.frameGeometry B.adjointCocycle B.adjointCocycle).isSmoothSection_zero
    have hz0 : S.metric.frameGeometry.integral (fun a x => ‖(c2.toFields - z.toFields) a x - infinitesimalGaugeAction (S.metric.frame a) (z.toFields a) ((0 : 𝒜.LocalFamily GaugeAlgebra) a) x‖ ^ 2)
        = S.metric.frameGeometry.integral (fun a x => ‖(c2.toFields - z.toFields) a x‖ ^ 2) := by
      congr 1; funext a x
      rw [show ((0 : 𝒜.LocalFamily GaugeAlgebra) a) = fun _ => (0 : GaugeAlgebra) from rfl, infinitesimalGaugeAction_zero, sub_zero]
    rw [hz0] at h6
    exact h6
  · rw [hkey x hx, norm_fieldSymmetryAction_one_one (Unitary.star_mem (hH.isSmoothUnitaryOn.mem_unitary x hx))]
    exact (hvcl w hwo).2 x (mem_tube_inter_preimage_univ T hx) |>.2.2.1

end

end TubeModelComparison
end MonopoleEquations
