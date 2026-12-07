import MonopoleEquations.ConnectionsAndCurvature.CutoffMomentDensityIntegralBound
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CouplingWeightedCurrentEstimate
open CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem covariantDeriv_eq_zero_of_isLocalMax {e : Frame} {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : IsLocalMax u x) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  have hd : fderiv ℝ u x = 0 := h.fderiv_eq_zero
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
theorem covariantDeriv_localize_eq_zero_of_not_mem_tsupport (e : Frame) {η : X → ℝ} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (hn : (𝒜.chart a).symm x ∉ tsupport η) : covariantDeriv e (0 : Connection ℝ) (𝒜.localize η a) x = 0 := by
  have h1 : η =ᶠ[𝓝 ((𝒜.chart a).symm x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have h2 : 𝒜.localize η a =ᶠ[𝓝 x] 0 := h1.comp_tendsto ((𝒜.chart a).continuousAt_symm hx)
  refine covariantDeriv_eq_zero_of_isLocalMax ?_
  filter_upwards [h2] with y hy
  rw [hy, h2.eq_of_nhds]; exact le_rfl

section
variable (M : CompatibleMetric B) (η f : X → ℝ) (u : Configuration 𝒜 r s V)
def cutoffCurrentZeroDivergence : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize η a x * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 -
  M.twistCurvatureComponentZero (1 / 4) f a x * ‖u.matterField a x‖ ^ 2 +
  ∑ m, ⟪selfDualFieldStrength (M.frame a) (u.potential a) x m, P.momentMap (u.matterField a x) m⟫ - M.antiholomorphicMomentDensity (1 / 4) f u a x +
  P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
def gradCutoffInnerCurrentZero : 𝒜.LocalFamily ℝ := fun a x => ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize η a) x,
  P.selfDualCurrent 0 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫
def cutoffExpWeightedHigherCurrentDivergence : 𝒜.LocalFamily ℝ := fun a x => 𝒜.localize η a x *
    Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) * (M.antiholomorphicMomentDensity (1 / 4) f u a x -
      ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 +
      P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))
def expWeightedGradCutoffInnerHigherCurrents : 𝒜.LocalFamily ℝ := fun a x => Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) *
    ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize η a) x,
      P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫
end

section
variable [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact TwistedConnectionCovariance] (M : CompatibleMetric B) {Ω : Set X}
  {η f : X → ℝ} {u : Configuration 𝒜 r s V} (hP : P.IsQuaternionicUnitary) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
  (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ Ω) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
  (hu : M.IsSmoothConfiguration u)
include hP hΩ hN hη hs hf hu

theorem isContinuous_gradCutoffInnerCurrentZero : 𝒜.IsContinuous (gradCutoffInnerCurrentZero M η f u) := by
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport η) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · unfold gradCutoffInnerCurrentZero
    rw [covariantDeriv_localize_eq_frameChange M hη a b x hx.1, (covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx).2.2.2.1]
    exact inner_cotangentTensorMap_frameChange M a b x hx.1 _ _
  · exact ((continuousOn_covariantDeriv_localize M hη a).inner ((continuous_selfDualCurrent 0).comp_continuousOn
      ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a)))).mono Set.inter_subset_left
  · unfold gradCutoffInnerCurrentZero
    rw [covariantDeriv_localize_eq_zero_of_not_mem_tsupport _ hx hn]; simp

theorem isContinuous_expWeightedGradCutoffInnerHigherCurrents : 𝒜.IsContinuous (expWeightedGradCutoffInnerHigherCurrents M η f u) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport η) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · unfold expWeightedGradCutoffInnerHigherCurrents
    rw [covariantDeriv_localize_eq_frameChange M hη a b x hx.1, (covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx).2.2.2.2.1,
      A.isCompatible_localize f a b x hx.1, inner_cotangentTensorMap_frameChange M a b x hx.1]
  · exact ((((continuousOn_const (c := (-2 * (1 / 4) : ℝ))).mul (continuousOn_localize hf a)).rexp).mul
      ((continuousOn_covariantDeriv_localize M hη a).inner (continuous_selfDualCurrent_one_add_two.comp_continuousOn
        ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a))))).mono Set.inter_subset_left
  · unfold expWeightedGradCutoffInnerHigherCurrents
    rw [covariantDeriv_localize_eq_zero_of_not_mem_tsupport _ hx hn]; simp

theorem isContinuous_cutoff_mul_currentDivergenceError_zero : 𝒜.IsContinuous (fun a x => 𝒜.localize η a x *
    P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport η) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · rw [A.isCompatible_localize _ a b x hx.1, (covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx).2.2.2.2.2.2.2.2.1]
  · exact ((continuousOn_localize hη a).mul ((continuous_currentDivergenceError 0).comp_continuousOn
      ((contDiffOn_connectionFormJKPart (M.frame_isSmoothOn a)).continuousOn.prodMk
        ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a))))).mono Set.inter_subset_left
  · rw [localize_eq_zero_of_not_mem_tsupport hn, zero_mul]

theorem isContinuous_expWeighted_higherCurrentDivergence [Fact SelfDualCurrentIdentities] : 𝒜.IsContinuous (fun a x => 𝒜.localize η a x *
    Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) * (-‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 +
      P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hW : SelfDualCurrentIdentities := Fact.out
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport η) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · obtain ⟨-, h2, -, -, -, h6, h7, -, -, h10⟩ := covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx
    rw [A.isCompatible_localize _ a b x hx.1, A.isCompatible_localize f a b x hx.1]
    have s1 := (hW.algebraic_identities (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) hP).1
    have s2 := (hW.algebraic_identities (M.twistedCovariantDeriv (1 / 4) f u b (𝒜.transition a b x)) (u.matterField b (𝒜.transition a b x)) hP).1
    rw [Fin.sum_univ_three] at s1 s2
    have hS : ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 =
        ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u b (𝒜.transition a b x))‖ ^ 2 := by
      rw [s1, s2, h2]; linarith
    rw [hS]
    linear_combination (𝒜.localize η b (𝒜.transition a b x) *
      Real.exp (-2 * (1 / 4) * 𝒜.localize f b (𝒜.transition a b x))) * h10
  · exact (((continuousOn_localize hη a).mul
      ((continuousOn_const (c := (-2 * (1 / 4) : ℝ))).mul (continuousOn_localize hf a)).rexp).mul
      (continuous_neg_symbol_normSq_add_currentDivergenceError.comp_continuousOn ((contDiffOn_connectionFormJKPart (M.frame_isSmoothOn a)).continuousOn.prodMk
        ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a))))).mono Set.inter_subset_left
  · rw [localize_eq_zero_of_not_mem_tsupport hn, zero_mul, zero_mul]
end

theorem isContinuous_sum_inner_fieldStrength_momentMap [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] (M : CompatibleMetric B) {u : Configuration 𝒜 r s V} (hP : P.IsQuaternionicUnitary)
    (hu : M.IsSmoothConfiguration u) : 𝒜.IsContinuous (fun a x => ∑ m, ⟪selfDualFieldStrength (M.frame a) (u.potential a) x m, P.momentMap (u.matterField a x) m⟫) := by
  have hB := (‹Fact HasAssociatedBundleCocycles›).out (B := B) B.adjointCocycle hP
  have hM := (‹Fact HasSmoothOperations›).out M 1 hP
  have h := (((‹Fact HasSmoothSectionCalculus›).out M.frameGeometry (B.selfDualCocycle B.adjointCocycle) (TransitionCocycle.trivial 𝒜 ℝ)).isSmooth_inner (hB.selfDualCocycle_isOrthogonalCocycle hB.adjointCocycle_isOrthogonalCocycle)
    (hM.isSmoothSection_selfDualFieldStrength hu.isConnection) (hM.isSmoothSection_scaledMomentMap hu.isSmoothSection hu.isSmoothSection)).1
  refine isContinuous_congr h fun a x => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : P.scaledMomentMap 1 (u.matterField a x) (u.matterField a x) m = P.momentMap (u.matterField a x) m := InfinitesimalGaugeAlgebra.couplingScale_one _
  rw [this]

variable [MeasurableSpace X] [BorelSpace X]
theorem integral_currentTerms_eq_zero [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact CutoffIntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] (M : CompatibleMetric B) {Ω : Set X}
    {η f : X → ℝ} {u : Configuration 𝒜 r s V} (hP : P.IsQuaternionicUnitary) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
    (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ Ω) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hu : M.IsSmoothConfiguration u) :
    (𝒜.IsContinuous (fun a x => cutoffCurrentZeroDivergence M η f u a x + gradCutoffInnerCurrentZero M η f u a x) ∧
      M.frameGeometry.integral (fun a x => cutoffCurrentZeroDivergence M η f u a x + gradCutoffInnerCurrentZero M η f u a x) = 0) ∧
    𝒜.IsContinuous (fun a x => cutoffExpWeightedHigherCurrentDivergence M η f u a x + expWeightedGradCutoffInnerHigherCurrents M η f u a x) ∧
      M.frameGeometry.integral (fun a x => cutoffExpWeightedHigherCurrentDivergence M η f u a x + expWeightedGradCutoffInnerHigherCurrents M η f u a x) = 0 := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hM : M.frameGeometry.IntegralProperties := (‹Fact IntegralPropertiesHold›).out M.frameGeometry
  obtain ⟨⟨cB2, -, cW, -, cphi, -⟩, I1, I2⟩ := (‹Fact CutoffIntegrationByPartsIdentities›).out M (η := η)
    (f := f) (u := u) (1 / 4 : ℝ) hP hΩ hN hη hs hf hu
  have I1' : M.frameGeometry.integral (cutoffCurrentZeroDivergence M η f u) = -M.frameGeometry.integral (gradCutoffInnerCurrentZero M η f u) := I1
  have I2' : M.frameGeometry.integral (cutoffExpWeightedHigherCurrentDivergence M η f u) = -M.frameGeometry.integral (expWeightedGradCutoffInnerHigherCurrents M η f u) := I2
  have c1 : 𝒜.IsContinuous (cutoffCurrentZeroDivergence M η f u) :=
    isContinuous_congr (isContinuous_add (isContinuous_sub (isContinuous_add (isContinuous_sub cB2 (isContinuous_mul cphi (isContinuous_norm_matterField M hP hu).2))
      (isContinuous_mul (A.continuous_localize hη.continuous) (isContinuous_sum_inner_fieldStrength_momentMap M hP hu))) cW) (isContinuous_cutoff_mul_currentDivergenceError_zero M hP hΩ hN hη hs hf hu))
      fun a x => by simp only [cutoffCurrentZeroDivergence]; ring
  have c2 : 𝒜.IsContinuous (cutoffExpWeightedHigherCurrentDivergence M η f u) :=
    isContinuous_congr (isContinuous_add (isContinuous_mul cW (isContinuous_exp_mul_localize hf (-2 * (1 / 4)))) (isContinuous_expWeighted_higherCurrentDivergence M hP hΩ hN hη hs hf hu))
      fun a x => by simp only [cutoffExpWeightedHigherCurrentDivergence]; ring
  have r1 := isContinuous_gradCutoffInnerCurrentZero M hP hΩ hN hη hs hf hu
  have r2 := isContinuous_expWeightedGradCutoffInnerHigherCurrents M hP hΩ hN hη hs hf hu
  refine ⟨⟨isContinuous_add c1 r1, ?_⟩, isContinuous_add c2 r2, ?_⟩
  · rw [hM.integral_add c1 r1, I1']; ring
  · rw [hM.integral_add c2 r2, I2']; ring

end CouplingWeightedCurrentEstimate
end MonopoleEquations
