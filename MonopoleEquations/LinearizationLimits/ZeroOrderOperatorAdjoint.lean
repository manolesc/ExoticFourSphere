import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BundleMapAdjoint

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def adjointCLM : (W →L[ℝ] W') →L[ℝ] (W' →L[ℝ] W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => ContinuousLinearMap.adjoint f
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }

theorem adjointCLM_apply (f : W →L[ℝ] W') : adjointCLM f = ContinuousLinearMap.adjoint f := rfl

theorem exists_contDiff_eq_zero_off_compact_eq (U : Set RealFourSpace) (hU : IsOpen U) (y : RealFourSpace) (hy : y ∈ U) (w : W) :
    ∃ (u : RealFourSpace → W) (K : Set RealFourSpace), ContDiff ℝ ∞ u ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ x, x ∉ K → u x = 0) ∧ u y = w := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hy
  let f : ContDiffBump y := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun x => f x • w, closedBall y (ε / 2), f.contDiff.smul contDiff_const,
    isCompact_closedBall _ _, (closedBall_subset_ball (by linarith)).trans hball,
    fun x hx => ?_, ?_⟩
  · have : f x = 0 := by
      by_contra h
      have hs : x ∈ Function.support f := h
      rw [f.support_eq] at hs
      exact hx (ball_subset_closedBall hs)
    simp [this]
  · simp [f.one_of_mem_closedBall (mem_closedBall_self (by positivity))]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem transition_mem_chartTarget (𝒜 : FiniteAtlas X) (a b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem bundleMap_comp_cocycle_eq {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (hC : HasSmoothSectionCalculus) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W')
    (hκ : κ.IsOrthogonalCocycle) (L : 𝒜.LocalFamily (W →L[ℝ] W'))
    (hL : ∀ u, κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L a x (u a x))
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (w : W) :
    L a x (κ a b x w) = κ' a b x (L b (𝒜.transition a b x) w) := by
  have hy := transition_mem_chartTarget 𝒜 a b hx
  have hU : IsOpen (𝒜.chartTarget b) := (𝒜.chart b).open_target
  obtain ⟨u, K, hu, hK, hKU, hu0, huy⟩ := exists_contDiff_eq_zero_off_compact_eq (𝒜.chartTarget b) hU _ hy w
  obtain ⟨s, hs, hsb, -⟩ := (hC G κ κ').exists_isSmoothSection_extend_zero hκ b hu.contDiffOn hK hKU
    (fun z _ hz => hu0 z hz)
  have h1 := hs.2 a b x hx
  have h2 := (hL s hs).2 a b x hx
  have h3 : s b (𝒜.transition a b x) = w := (hsb hy).trans huy
  simp only at h2
  rw [h1, h3] at h2
  exact h2

theorem adjointCLM_comp_cocycle_eq {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (hC : HasSmoothSectionCalculus) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W')
    (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (L : 𝒜.LocalFamily (W →L[ℝ] W'))
    (hL : ∀ u, κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L a x (u a x))
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (v : W') :
    adjointCLM (L a x) (κ' a b x v) = κ a b x (adjointCLM (L b (𝒜.transition a b x)) v) := by
  obtain ⟨hinv1, -⟩ := (hC G κ κ').apply_mul_apply_transition_eq_one hκ a b x hx
  apply ext_inner_right ℝ
  intro w
  have hw : w = κ a b x (κ b a (𝒜.transition a b x) w) := by
    rw [← ContinuousLinearMap.mul_apply, hinv1, ContinuousLinearMap.one_apply]
  rw [adjointCLM_apply, ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [hw]
  rw [(hC G κ κ').inner_apply_apply_eq hκ a b x hx, adjointCLM_apply, ContinuousLinearMap.adjoint_inner_left]
  conv_lhs => rw [hw, bundleMap_comp_cocycle_eq G hC κ κ' hκ L hL a b x hx, (hC G κ' κ).inner_apply_apply_eq hκ' a b x hx]

end BundleMapAdjoint

open BundleMapAdjoint in
theorem zeroOrderOperator_hasAdjoint [Fact LocalOperatorsExist] [Fact CoordinateScaleDifferentialBounds] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] : BundleMapOrderZeroWithAdjoint := by
  intro X _ _ _ _ _ _ _ 𝒜 G W W' _ _ _ _ _ _ κ κ' hκ hκ' L hLs hL
  have hC : HasSmoothSectionCalculus := Fact.out (p := HasSmoothSectionCalculus)
  have hM := (Fact.out (p := LocalOperatorsExist)) X 𝒜 W κ hκ W' κ' hκ'
  have hMs := (Fact.out (p := LocalOperatorsExist)) X 𝒜 W' κ' hκ' W κ hκ
  let Ls : 𝒜.LocalFamily (W' →L[ℝ] W) := fun a x => adjointCLM (L a x)
  have hLsm : 𝒜.IsSmooth Ls := fun a => (adjointCLM (W := W) (W' := W')).contDiff.comp_contDiffOn (hLs a)
  have hLsec : ∀ v, κ'.IsSmoothSection v → κ.IsSmoothSection fun a x => Ls a x (v a x) := fun v hv =>
    ⟨fun a => (hLsm a).clm_apply (hv.1 a), fun a b x hx => by
      simp only [Ls]
      rw [hv.2 a b x hx]
      exact adjointCLM_comp_cocycle_eq G hC κ κ' hκ hκ' L hL a b x hx _⟩
  obtain ⟨K, hK⟩ := hM.2.2.1 (fun u a x => L a x (u a x)) (fun u => hL _ u.2.1)
    (by intro u v a x _; simp) (by intro c u a x _; simp)
  obtain ⟨Ks, hKs⟩ := hMs.2.2.1 (fun v a x => Ls a x (v a x)) (fun v => hLsec _ v.2.1)
    (by intro u v a x _; simp) (by intro c u a x _; simp)
  refine ⟨K, Ks, fun u a x hx => hK u a hx, fun v a x hx w => ?_, fun σ σ' hσ hσ' h2 h2' => ?_⟩
  · rw [hKs v a hx]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  · have hD := (Fact.out (p := CoordinateScaleDifferentialBounds)) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' K
    have hderiv := (Fact.out (p := CoordinateScaleDifferentialBounds)) X 𝒜 W' κ' hκ' W κ hκ σ' σ hσ' hσ Ks
    refine ⟨fun u v => ?_, fun k => (hD k).2.1 ⟨L, hLs, fun u a x hx => hK u a hx⟩,
      fun k => (hderiv k).2.1 ⟨Ls, hLsm, fun v a x hx => hKs v a hx⟩⟩
    rw [h2', h2]
    refine ((Fact.out (p := IntegralPropertiesHold)) G).integral_congr ?_
    intro a x hx
    simp only
    rw [hK u a hx, hKs v a hx]
    simp only [Ls, adjointCLM_apply, ContinuousLinearMap.adjoint_inner_right]

instance instFactBundleMapOrderZeroWithAdjoint [Fact LocalOperatorsExist] [Fact CoordinateScaleDifferentialBounds] [Fact HasSmoothSectionCalculus]
    [Fact IntegralPropertiesHold] : Fact BundleMapOrderZeroWithAdjoint := ⟨zeroOrderOperator_hasAdjoint⟩

end MonopoleEquations
