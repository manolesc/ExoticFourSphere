import MonopoleEquations.PhaseTransitionEnergy.UniformContDiffFrameBounds
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UniformChartBounds

theorem abs_curvatureTensor_le_norm_curvatureAsTensor (e : Frame) (x : RealFourSpace) (i j k l : Fin 4) : |e.curvatureTensor x i j k l| ≤ ‖e.curvatureAsTensor x‖ := by
  calc |e.curvatureTensor x i j k l| = ‖e.curvatureAsTensor x i j k l‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖e.curvatureAsTensor x i j k‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖e.curvatureAsTensor x i j‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖e.curvatureAsTensor x i‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖e.curvatureAsTensor x‖ := PiLp.norm_apply_le _ _

theorem norm_cotangentTensorMap_eq_of_isometry [Fact LocalIsometryNaturality] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {O : RealFourSpace →L[ℝ] RealFourSpace} {κ : W →L[ℝ] W'}
    (hO : ∀ v, ‖O v‖ = ‖v‖) (hκ : ∀ v, ‖κ v‖ = ‖v‖) : ∀ w, ‖pullbackTensorMap O κ w‖ = ‖w‖ :=
  ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO hκ).1

theorem chart_curvature_deriv_le_of_local_bound [Fact CurvatureOfInducedConnections] [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact AtlasPropertiesHold] {C C1 : ℝ}
    (hloc : ∀ (e : Frame) (u : RealFourSpace → ℝ) (W : Set RealFourSpace),
      IsOpen W → W ⊆ ball 0 1 → e.IsSmoothOn W → FrameBoundedOn e (ball 0 1) 12 C → ContDiffOn ℝ ∞ u W →
      IteratedFDerivBoundedOn u (ball 0 1) 12 C → ∀ x ∈ W,
      ‖e.curvatureAsTensor x‖ ≤ C1 ∧ ‖covariantDeriv e (0 : Connection ℝ) u x‖ ≤ C1 ∧ |divCovariantDeriv e (0 : Connection ℝ) u x| ≤ C1)
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜}
    (S : ConformalStructureData B) {Ω : Set X} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor)
    (hQ : ∀ p, ∃ Q : IsometricBallChart S.metric.frameGeometry Ω p, S.ChartBounded Q C) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    ‖(S.metric.frame a).curvatureAsTensor x‖ ≤ C1 ∧ ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.conformalFactor a) x‖ ≤ C1 ∧
      |divCovariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.conformalFactor a) x| ≤ C1 := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  obtain ⟨Q, hQb⟩ := hQ ((𝒜.chart a).symm x)
  have hp : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
  have hxp : 𝒜.chart a ((𝒜.chart a).symm x) = x := (𝒜.chart a).right_inv hx
  set Ws := ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source with hWs
  have hW : IsOpen Ws := Q.continuousOn_map.isOpen_inter_preimage isOpen_ball (𝒜.chart a).open_source
  have h0 : (0 : RealFourSpace) ∈ Ws := ⟨mem_ball_self one_pos, by simp [Q.map_zero, hp]⟩
  have hI : Q.frame.IsLocalIsometry Ws (S.metric.frame a) (𝒜.chartTarget a) (𝒜.chart a ∘ Q.map) (Q.frameChange a) := Q.isLocalIsometry a
  have hψ0 : (𝒜.chart a ∘ Q.map) 0 = x := by simp [Q.map_zero, hxp]
  have hsm : ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor a) (𝒜.chartTarget a) := hA.isSmooth_localize hf a
  have hueq : ∀ y ∈ Ws, (S.conformalFactor ∘ Q.map) y = (𝒜.localize S.conformalFactor a ∘ (𝒜.chart a ∘ Q.map)) y := fun y hy => by
    simp [FiniteAtlas.localize, (𝒜.chart a).left_inv hy.2]
  have hu : ContDiffOn ℝ ∞ (S.conformalFactor ∘ Q.map) Ws := (hsm.comp hI.contDiffOn hI.mapsTo).congr hueq
  obtain ⟨l1, l2, l3⟩ := hloc Q.frame (S.conformalFactor ∘ Q.map) Ws hW inter_subset_left hI.source_smoothOn hQb.1 hu hQb.2.1 0 h0
  have horth := hI.norm_frameChange_apply 0 h0
  have k1 := norm_cotangentTensorMap_eq_of_isometry horth (κ := (1 : ℝ →L[ℝ] ℝ)) (fun v => by simp)
  have k2 := norm_cotangentTensorMap_eq_of_isometry horth k1
  have k3 := norm_cotangentTensorMap_eq_of_isometry horth k2
  have k4 := norm_cotangentTensorMap_eq_of_isometry horth k3
  have hpar : IsParallel Q.frame Ws ((0 : Connection ℝ).pullback (𝒜.chart a ∘ Q.map) (Q.frameChange a)) (0 : Connection ℝ)
      (fun _ => (1 : ℝ →L[ℝ] ℝ)) :=
    ⟨contDiffOn_const, fun y _ i => by simp [Frame.directionalDeriv, Connection.pullback]⟩
  have hc := (Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (u := S.conformalFactor ∘ Q.map) hI hpar contDiffOn_const hsm
    (fun y hy => by rw [hueq y hy]; simp) 0 h0
  rw [hψ0] at hc
  have hr := ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq hI 0 h0).1
  rw [hψ0] at hr
  refine ⟨?_, ?_, ?_⟩
  · rw [← k4 ((S.metric.frame a).curvatureAsTensor x)]
    rw [← hr]; exact l1
  · rw [← norm_cotangentTensorMap_eq_of_isometry horth (κ := (1 : ℝ →L[ℝ] ℝ)) (fun v => by simp), ← hc.1]; exact l2
  · have := hc.2.2
    simp only [ContinuousLinearMap.one_apply] at this
    rw [← this]; exact l3

theorem uniformBoundsOfChartBounds [Fact CurvatureOfInducedConnections] [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact AtlasPropertiesHold] : UniformBoundsOfChartBounds := by
  intro C
  obtain ⟨C1, hC1, hloc⟩ := exists_curvature_deriv_bound_of_frameBoundedOn C
  refine ⟨max C1 C, lt_max_of_lt_left hC1, ?_⟩
  intro X _ _ _ _ _ 𝒜 P B S Ω hf hQ
  have key := chart_curvature_deriv_le_of_local_bound hloc S hf hQ
  refine ⟨fun p => ?_, fun a x hx i j k l => ?_, fun a x hx => ?_, fun a x hx => ?_⟩
  · obtain ⟨Q, hQb⟩ := hQ p
    have h := hQb.2.1 0 (mem_ball_self one_pos) 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Function.comp_apply, Q.map_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  · exact (abs_curvatureTensor_le_norm_curvatureAsTensor _ _ i j k l).trans ((key a x hx).1.trans (le_max_left _ _))
  · exact (key a x hx).2.1.trans (le_max_left _ _)
  · exact (key a x hx).2.2.trans (le_max_left _ _)

end UniformChartBounds

theorem uniformBoundsOfChartBounds [Fact CurvatureOfInducedConnections] [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact AtlasPropertiesHold] : UniformBoundsOfChartBounds :=
  UniformChartBounds.uniformBoundsOfChartBounds

instance instFactQuadraticBounds
    [Fact CurvatureOfInducedConnections] [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact AtlasPropertiesHold] : Fact UniformBoundsOfChartBounds := ⟨uniformBoundsOfChartBounds⟩

end MonopoleEquations
