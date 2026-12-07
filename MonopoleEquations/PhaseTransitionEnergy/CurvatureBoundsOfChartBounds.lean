import MonopoleEquations.PhaseTransitionEnergy.CurvatureNormOrientationPreserving
import MonopoleEquations.PhaseTransitionEnergy.UniformConnectionFormBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

theorem norm_le_two_mul_of_forall_norm_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : PiLp 2 (fun _ : Fin 4 => W)) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, ‖v i‖ ≤ K) : ‖v‖ ≤ 2 * K := by
  have h2 : ‖v‖ ^ 2 ≤ (2 * K) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    have := h 0; have := h 1; have := h 2; have := h 3
    have := norm_nonneg (v 0); have := norm_nonneg (v 1); have := norm_nonneg (v 2)
    have := norm_nonneg (v 3)
    nlinarith
  nlinarith [norm_nonneg v]

theorem norm_curvatureAsTensor_eq_of_isLocalIsometry [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hI : e.IsLocalIsometry U e' U' ψ O) {x : RealFourSpace} (hx : x ∈ U) :
    ‖e.curvatureAsTensor x‖ = ‖e'.curvatureAsTensor (ψ x)‖ := by
  rw [((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq hI x hx).1]
  have hO := hI.norm_frameChange_apply x hx
  refine ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO ?_).1 _
  refine ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO ?_).1
  refine ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO ?_).1
  refine ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO ?_).1
  intro v; simp

theorem norm_curvatureAsTensor_le_of_forall_abs_le {e : Frame} {x : RealFourSpace} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i j k l, |e.curvatureTensor x i j k l| ≤ K) :
    ‖e.curvatureAsTensor x‖ ≤ 16 * K := by
  have : ‖e.curvatureAsTensor x‖ ≤ 2 * (2 * (2 * (2 * K))) := by
    refine norm_le_two_mul_of_forall_norm_le _ (by positivity) fun i => norm_le_two_mul_of_forall_norm_le _ (by positivity) fun j =>
      norm_le_two_mul_of_forall_norm_le _ (by positivity) fun k => norm_le_two_mul_of_forall_norm_le _ hK fun l => ?_
    have := h i j k l
    simpa [Frame.curvatureAsTensor] using this
  linarith

theorem abs_curvatureTensor_le_norm_curvatureAsTensor (e : Frame) (x : RealFourSpace) (i j k l : Fin 4) : |e.curvatureTensor x i j k l| ≤ ‖e.curvatureAsTensor x‖ := by
  have h : |e.curvatureTensor x i j k l| = ‖e.curvatureAsTensor x i j k l‖ := by simp [Frame.curvatureAsTensor]
  rw [h]
  exact ((PiLp.norm_apply_le _ l).trans (PiLp.norm_apply_le _ k)).trans
    ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ i))

end QuaternionTransitionSign

open QuaternionTransitionSign in
theorem chartBoundsImplyCurvatureBounds [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact ConnectionTransitionCovariance] [Fact SpinCoverLiftProperties] [Fact TwoFormDecomposition]
    [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] [Fact CurvatureOfInducedConnections] : ChartBoundsImplyCurvatureBounds := by
  intro C
  obtain ⟨K, hK, hjet⟩ := exists_bound_curvature_of_frameBoundedOn C
  refine ⟨16 * K, by positivity, ?_⟩
  intro X _ _ _ _ _ 𝒜 P B S Ω hok a x hx ⟨Q, hQ⟩
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hI : Q.frame.IsLocalIsometry (ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source) (S.metric.frame a) (𝒜.chartTarget a)
      (𝒜.chart a ∘ Q.map) (Q.frameChange a) := Q.isLocalIsometry a
  have hp : Q.map 0 = (𝒜.chart a).symm x := Q.map_zero
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source :=
    ⟨mem_ball_self one_pos, by simp only [mem_preimage, hp]; exact (𝒜.chart a).map_target hx⟩
  have hψ0 : (𝒜.chart a ∘ Q.map) 0 = x := by simp [hp, (𝒜.chart a).right_inv hx]
  have hsub : ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source ⊆ ball 0 1 := inter_subset_left
  have hloc : ∀ (u : X → ℝ), ∀ y ∈ ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source,
      (u ∘ Q.map) y = 𝒜.localize u a ((𝒜.chart a ∘ Q.map) y) := by
    intro u y hy; simp [FiniteAtlas.localize, (𝒜.chart a).left_inv hy.2]
  have hfl : ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor a) (𝒜.chartTarget a) := hA.isSmooth_localize hok.contMDiff_conformalFactor a
  have hρl : ContDiffOn ℝ ∞ (𝒜.localize S.cutoff a) (𝒜.chartTarget a) := hA.isSmooth_localize hok.contMDiff_cutoff a
  have hg : ContDiffOn ℝ ∞ (S.conformalFactor ∘ Q.map) (ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source) :=
    (hfl.comp hI.contDiffOn hI.mapsTo).congr (hloc S.conformalFactor)
  have hgρ : ContDiffOn ℝ ∞ (S.cutoff ∘ Q.map) (ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart a).source) :=
    (hρl.comp hI.contDiffOn hI.mapsTo).congr (hloc S.cutoff)
  obtain ⟨hr, hcf, hk, hph, hphm⟩ := hjet hI.source_smoothOn.isOpen hsub h0 hI.source_smoothOn hQ.1 hg hQ.2.1
  obtain ⟨-, hcr, -, -, -⟩ := hjet hI.source_smoothOn.isOpen hsub h0 hI.source_smoothOn hQ.1 hgρ hQ.2.2
  have hO := hI.norm_frameChange_apply 0 h0
  have hone : ∀ v : ℝ, ‖(1 : ℝ →L[ℝ] ℝ) v‖ = ‖v‖ := fun v => by simp
  have hcov : ∀ u : X → ℝ, ContDiffOn ℝ ∞ (𝒜.localize u a) (𝒜.chartTarget a) →
      ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize u a) x‖ = ‖covariantDeriv Q.frame (0 : Connection ℝ) (u ∘ Q.map) 0‖ := by
    intro u hu
    have := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hI isParallel_pullback_zero contDiffOn_const hu
      (fun y hy => by simpa using hloc u y hy) 0 h0).1
    rw [show (u ∘ Q.map) = fun y => u (Q.map y) from rfl, this, ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO hone).1, hψ0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l
    have hn : ‖Q.frame.curvatureAsTensor 0‖ = ‖(S.metric.frame a).curvatureAsTensor x‖ := by rw [norm_curvatureAsTensor_eq_of_isLocalIsometry hI h0, hψ0]
    exact (abs_curvatureTensor_le_norm_curvatureAsTensor _ _ i j k l).trans (hn ▸ norm_curvatureAsTensor_le_of_forall_abs_le hK.le hr)
  · rw [hcov S.conformalFactor hfl]; linarith
  · rw [hcov S.cutoff hρl]; linarith
  · intro hpΩ
    have hW : IsOpen (ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' ((𝒜.chart a).source ∩ Ω)) :=
      Q.continuousOn_map.isOpen_inter_preimage isOpen_ball ((𝒜.chart a).open_source.inter hok.isOpen)
    have hW0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' ((𝒜.chart a).source ∩ Ω) :=
      ⟨h0.1, h0.2, by simp only [mem_preimage, hp]; exact hpΩ⟩
    have hJ : ∀ᶠ y in 𝓝 (0 : RealFourSpace), 0 < (Q.frameChange a y).det ∧ NormalizesComplexStructure (Q.frameChange a y) := by
      filter_upwards [hW.mem_nhds hW0] with y hy
      exact ⟨Q.det_frameChange_pos a y ⟨hy.1, hy.2.1⟩, Q.frameChange_normalizesComplexStructure a y hy⟩
    obtain ⟨e1, e2, e3⟩ := norm_curvatures_eq_of_isLocalIsometry_of_det_pos hI h0 hfl (fun y hy => hloc S.conformalFactor y hy) hJ (1 / 4)
    rw [hψ0] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · rw [← e1]; linarith
    · rw [← e2]; linarith
    · rw [← e3]; linarith

instance instFactCurvatureQuadraticBounds
    [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact ConnectionTransitionCovariance] [Fact SpinCoverLiftProperties] [Fact TwoFormDecomposition]
    [Fact LeftRightMulIsDoubleCover] [Fact AtlasPropertiesHold] [Fact CurvatureOfInducedConnections] : Fact ChartBoundsImplyCurvatureBounds := ⟨chartBoundsImplyCurvatureBounds⟩

end MonopoleEquations
