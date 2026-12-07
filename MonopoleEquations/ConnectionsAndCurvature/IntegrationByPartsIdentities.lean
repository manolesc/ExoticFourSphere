import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace IntegrationByParts

theorem hasSmoothSectionCalculus_of_fact [h : Fact HasSmoothSectionCalculus] : HasSmoothSectionCalculus := h.out
theorem hasMetricConnectionCalculus_of_fact [h : Fact HasMetricConnectionCalculus] : HasMetricConnectionCalculus := h.out
theorem integralPropertiesHold_of_fact [h : Fact IntegralPropertiesHold] : IntegralPropertiesHold := h.out
theorem scalarIdentities_of_fact [h : Fact ScalarIdentities] : ScalarIdentities := h.out
theorem firstOrderOperatorIdentities_of_fact [h : Fact FirstOrderOperatorIdentities] : FirstOrderOperatorIdentities := h.out
theorem integralDivergenceEqZero_of_fact [h : Fact IntegralDivergenceEqZero] : IntegralDivergenceEqZero := h.out

theorem inner_map_map_of_forall_norm_eq {O : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖O v‖ = ‖v‖) (v w : RealFourSpace) : ⟪O v, O w⟫ = ⟪v, w⟫ := by
  let L : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := ⟨O.toLinearMap, h⟩
  exact L.inner_map_map v w

theorem sum_mul_columns_eq_ite_of_forall_norm_eq {O : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖O v‖ = ‖v‖) (k i : Fin 4) :
    ∑ j, O (EuclideanSpace.single k 1) j * O (EuclideanSpace.single i 1) j = if k = i then 1 else 0 := by
  have := inner_map_map_of_forall_norm_eq h (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_left] at this
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_one, one_mul] at this
  rw [PiLp.single_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem isSmoothSection_inner_components [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    {w : 𝒜.LocalFamily (CotangentTensor W)} (hu : κ.IsSmoothSection u) (hw : (κ.cotangentTensor G).IsSmoothSection w) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection (fun a x => (WithLp.toLp 2 fun i => ⟪u a x, w a x i⟫ : RealFourSpace)) := by
  refine ⟨fun a => contDiffOn_toLp fun i => ?_, fun a b x hx => ?_⟩
  · exact (hu.1 a).inner ℝ ((contDiffOn_piLp_iff.1 (hw.1 a)) i)
  · have h1 := hu.2 a b x hx
    have h2 := hw.2 a b x hx
    have hi := (hasSmoothSectionCalculus_of_fact G κ κ).inner_apply_apply_eq hκ a b x hx
    ext i
    simp only [TransitionCocycle.cotangentTensor, TransitionCocycle.trivial] at h2 ⊢
    rw [h1, h2]
    simp [cotangentTensorMap_apply, inner_sum, inner_smul_right, hi]

theorem integral_inner_covariantDeriv_eq_neg_integral_inner_divergence [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact ScalarIdentities] [MeasurableSpace X] [BorelSpace X]
    [Fact IntegralPropertiesHold] [Fact IntegralDivergenceEqZero] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W) (hκ : κ.IsOrthogonalCocycle)
    (hΓ : κ.IsMetricConnection G Γ) (u : 𝒜.LocalFamily W) (w : 𝒜.LocalFamily (CotangentTensor W)) (hu : κ.IsSmoothSection u) (hw : (κ.cotangentTensor G).IsSmoothSection w) :
    G.integral (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, w a x⟫) =
      -G.integral fun a x => ⟪u a x, divergence (G.frame a) (Γ a) (w a) x⟫ := by
  have hV := isSmoothSection_inner_components G κ hκ hu hw
  have h0 := integralDivergenceEqZero_of_fact G _ hV
  have hCA := (hasMetricConnectionCalculus_of_fact G).2.2 κ Γ κ Γ hκ hΓ
  have hCo := hasSmoothSectionCalculus_of_fact G κ κ
  have h1 : 𝒜.IsContinuous fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, w a x⟫ :=
    ((hasSmoothSectionCalculus_of_fact G (κ.cotangentTensor G) (κ.cotangentTensor G)).isSmooth_inner (hCo.cotangentTensor_isOrthogonalCocycle hκ) (hCA.isSmoothSection_covariantDeriv hu) hw).1
  have h2 : 𝒜.IsContinuous fun a x => ⟪u a x, divergence (G.frame a) (Γ a) (w a) x⟫ :=
    (hCo.isSmooth_inner hκ hu (hCA.isSmoothSection_divergence hw)).1
  have heq : 𝒜.EqOnTargets
      (fun a => divergence (G.frame a) (0 : Connection ℝ) (fun x => (WithLp.toLp 2 fun i => ⟪u a x, w a x i⟫ : RealFourSpace)))
      (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, w a x⟫ + ⟪u a x, divergence (G.frame a) (Γ a) (w a) x⟫) := by
    intro a x hx
    have hU : 𝒜.chartTarget a ∈ 𝓝 x := (G.frame_isSmoothOn a).isOpen.mem_nhds hx
    exact scalarIdentities_of_fact.divergence_inner (hΓ.isMetricOn a) x hx
      (((hu.1 a).contDiffAt hU).differentiableAt (by simp))
      (((hw.1 a).contDiffAt hU).differentiableAt (by simp))
  have e1 := (integralPropertiesHold_of_fact G).integral_congr heq
  have e2 := (integralPropertiesHold_of_fact G).integral_add h1 h2
  simp only at h0 e1 e2
  linarith

theorem integral_inner_divCovariantDeriv_eq_neg_integral_inner_covariantDeriv [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact ScalarIdentities] [MeasurableSpace X] [BorelSpace X]
    [Fact IntegralPropertiesHold] [Fact IntegralDivergenceEqZero] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W) (hκ : κ.IsOrthogonalCocycle)
    (hΓ : κ.IsMetricConnection G Γ) (u v : 𝒜.LocalFamily W) (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    G.integral (fun a x => ⟪divCovariantDeriv (G.frame a) (Γ a) (u a) x, v a x⟫) =
      -G.integral fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, covariantDeriv (G.frame a) (Γ a) (v a) x⟫ := by
  have hCA := (hasMetricConnectionCalculus_of_fact G).2.2 κ Γ κ Γ hκ hΓ
  have h := integral_inner_covariantDeriv_eq_neg_integral_inner_divergence G κ Γ hκ hΓ v (fun a => covariantDeriv (G.frame a) (Γ a) (u a)) hv (hCA.isSmoothSection_covariantDeriv hu)
  have e1 : G.integral (fun a x => ⟪divCovariantDeriv (G.frame a) (Γ a) (u a) x, v a x⟫) =
      G.integral (fun a x => ⟪v a x, divergence (G.frame a) (Γ a) (covariantDeriv (G.frame a) (Γ a) (u a)) x⟫) :=
    (integralPropertiesHold_of_fact G).integral_congr fun a x _ => real_inner_comm _ _
  have e2 : G.integral (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, covariantDeriv (G.frame a) (Γ a) (v a) x⟫) =
      G.integral (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (v a) x, covariantDeriv (G.frame a) (Γ a) (u a) x⟫) :=
    (integralPropertiesHold_of_fact G).integral_congr fun a x _ => real_inner_comm _ _
  rw [e1, e2]
  linarith

theorem symbol_comp_transition_eq_of_isConstantBundleMap (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (γ : Fin 4 → (W →L[ℝ] W'))
    (hHom : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (p : W)
    (i : Fin 4) : γ i (κ a b x p) =
      κ' a b x (∑ j, G.transitionRotation a b x (EuclideanSpace.single i 1) j • γ j p) := by
  have hO := (G.frame_isLocalIsometry a b).norm_frameChange_apply x hx
  have h := congrArg (fun L => L (WithLp.toLp 2 fun j => G.transitionRotation a b x (EuclideanSpace.single i 1) j • p : CotangentTensor W))
    (hHom a b x hx)
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, TransitionCocycle.cotangentTensor, cotangentTensorMap_apply] at h
  have hr : ∀ k, (∑ j, G.transitionRotation a b x (EuclideanSpace.single k 1) j •
      G.transitionRotation a b x (EuclideanSpace.single i 1) j • κ a b x p) = (if k = i then (1 : ℝ) else 0) • κ a b x p := by
    intro k
    simp only [smul_smul, ← Finset.sum_smul, sum_mul_columns_eq_ite_of_forall_norm_eq hO]
  simp only [hr, map_smul, ite_smul, one_smul, zero_smul] at h
  rw [h, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem isSmoothSection_inner_symbol_components [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (hκ' : κ'.IsOrthogonalCocycle)
    (γ : Fin 4 → (W →L[ℝ] W')) (hHom : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W'}
    (hu : κ.IsSmoothSection u) (hv : κ'.IsSmoothSection v) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection (fun a x => (WithLp.toLp 2 fun i => ⟪γ i (u a x), v a x⟫ : RealFourSpace)) := by
  refine ⟨fun a => contDiffOn_toLp fun i => ?_, fun a b x hx => ?_⟩
  · exact ((γ i).contDiff.comp_contDiffOn (hu.1 a)).inner ℝ (hv.1 a)
  · have h1 := hu.2 a b x hx
    have h2 := hv.2 a b x hx
    have hi := (hasSmoothSectionCalculus_of_fact G κ' κ').inner_apply_apply_eq hκ' a b x hx
    ext i
    simp only [TransitionCocycle.cotangentTensor, TransitionCocycle.trivial]
    rw [h1, h2, symbol_comp_transition_eq_of_isConstantBundleMap G κ κ' γ hHom a b x hx, hi]
    simp [cotangentTensorMap_apply, sum_inner, real_inner_smul_left]

theorem integral_inner_firstOrderOperator_eq_neg_adjoint [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact FirstOrderOperatorIdentities] [MeasurableSpace X] [BorelSpace X]
    [Fact IntegralPropertiesHold] [Fact IntegralDivergenceEqZero] (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W) (hκ : κ.IsOrthogonalCocycle)
    (hΓ : κ.IsMetricConnection G Γ) (κ' : TransitionCocycle 𝒜 W') (Γ' : Fin 𝒜.numCharts → Connection W') (γ : Fin 4 → (W →L[ℝ] W'))
    (γs : Fin 4 → (W' →L[ℝ] W)) (hκ' : κ'.IsOrthogonalCocycle) (hΓ' : κ'.IsMetricConnection G Γ')
    (hHom : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) (hD : ∀ a, HasParallelAnticommutingSymbol (G.frame a) (𝒜.chartTarget a) (Γ a) (Γ' a) γ γs)
    (u : 𝒜.LocalFamily W) (v : 𝒜.LocalFamily W') (hu : κ.IsSmoothSection u) (hv : κ'.IsSmoothSection v) :
    G.integral (fun a x => ⟪covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) x, v a x⟫) =
      -G.integral fun a x => ⟪u a x, covariantFirstOrderOperator (G.frame a) (Γ' a) γs (v a) x⟫ := by
  rcases isEmpty_or_nonempty (Fin 𝒜.numCharts) with hn | ⟨⟨a0⟩⟩
  · simp [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure]
  have hV := isSmoothSection_inner_symbol_components G κ κ' hκ' γ hHom hu hv
  have h0 := integralDivergenceEqZero_of_fact G _ hV
  have hCA := (hasMetricConnectionCalculus_of_fact G).2.2 κ Γ κ' Γ' hκ hΓ
  have hCA' := (hasMetricConnectionCalculus_of_fact G).2.2 κ' Γ' κ Γ hκ' hΓ'
  have hs := hCA.hom_principalSymbol_adjoint hκ' (hD a0).inner_apply_eq_inner_adjoint hHom
  have h1 : 𝒜.IsContinuous fun a x => ⟪covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) x, v a x⟫ :=
    ((hasSmoothSectionCalculus_of_fact G κ' κ').isSmooth_inner hκ' (hCA.isSmoothSection_firstOrderOperator hHom hu) hv).1
  have h2 : 𝒜.IsContinuous fun a x => ⟪u a x, covariantFirstOrderOperator (G.frame a) (Γ' a) γs (v a) x⟫ :=
    ((hasSmoothSectionCalculus_of_fact G κ κ).isSmooth_inner hκ hu (hCA'.isSmoothSection_firstOrderOperator hs hv)).1
  have heq : 𝒜.EqOnTargets
      (fun a => divergence (G.frame a) (0 : Connection ℝ) (fun x => (WithLp.toLp 2 fun i => ⟪γ i (u a x), v a x⟫ : RealFourSpace)))
      (fun a x => ⟪covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) x, v a x⟫ + ⟪u a x, covariantFirstOrderOperator (G.frame a) (Γ' a) γs (v a) x⟫) := by
    intro a x hx
    have hU : 𝒜.chartTarget a ∈ 𝓝 x := (G.frame_isSmoothOn a).isOpen.mem_nhds hx
    exact firstOrderOperatorIdentities_of_fact.divergence_inner_eq (hΓ.isMetricOn a) (hΓ'.isMetricOn a) (hD a) x hx
      (((hu.1 a).contDiffAt hU).differentiableAt (by simp))
      (((hv.1 a).contDiffAt hU).differentiableAt (by simp))
  have e1 := (integralPropertiesHold_of_fact G).integral_congr heq
  have e2 := (integralPropertiesHold_of_fact G).integral_add h1 h2
  simp only at h0 e1 e2
  linarith

end IntegrationByParts

open IntegrationByParts in
theorem integrationByPartsIdentities_holds [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact ScalarIdentities] [Fact FirstOrderOperatorIdentities]
    [Fact IntegralDivergenceEqZero] : IntegrationByPartsIdentities := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ κ Γ hκ hΓ
  refine ⟨fun u w hu hw => integral_inner_covariantDeriv_eq_neg_integral_inner_divergence G κ Γ hκ hΓ u w hu hw,
    fun u v hu hv => integral_inner_divCovariantDeriv_eq_neg_integral_inner_covariantDeriv G κ Γ hκ hΓ u v hu hv, ?_⟩
  intro W' _ _ _ κ' Γ' γ γs hκ' hΓ' hHom hD u v hu hv
  exact integral_inner_firstOrderOperator_eq_neg_adjoint G κ Γ hκ hΓ κ' Γ' γ γs hκ' hΓ' hHom hD u v hu hv

instance instFactIntegrationByPartsIdentities
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact ScalarIdentities] [Fact FirstOrderOperatorIdentities]
    [Fact IntegralDivergenceEqZero] : Fact IntegrationByPartsIdentities := ⟨integrationByPartsIdentities_holds⟩

end MonopoleEquations
