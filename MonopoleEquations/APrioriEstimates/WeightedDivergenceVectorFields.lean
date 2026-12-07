import MonopoleEquations.APrioriEstimates.ExponentialWeightFunctions
import MonopoleEquations.ConnectionsAndCurvature.CutoffFieldDivergenceIntegral
open scoped RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ExponentialDecayWeight
open CutoffFieldDivergence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

def divergenceSmul (G : OrthonormalFrameMetric 𝒜) (η : X → ℝ) (w : 𝒜.LocalFamily RealFourSpace) : 𝒜.LocalFamily ℝ := fun a x =>
  𝒜.localize η a x * divergence (G.frame a) (0 : Connection ℝ) (w a) x + ⟪covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize η a) x, w a x⟫

def IsVectorFieldOn (G : OrthonormalFrameMetric 𝒜) (O : Set X) (w : 𝒜.LocalFamily RealFourSpace) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (w a) (𝒜.chartTargetOver O a)) ∧
    ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, w a x = pullbackTensorMap (G.transitionRotation a b x) 1 (w b (𝒜.transition a b x))

theorem divergenceSmul_eq_zero_of_not_mem_chartTargetOver (G : OrthonormalFrameMetric 𝒜) {η : X → ℝ} (w : 𝒜.LocalFamily RealFourSpace) {O : Set X} (hs : tsupport η ⊆ O) {a : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (h : x ∉ 𝒜.chartTargetOver O a) : divergenceSmul G η w a x = 0 := by
  rcases mem_chartTargetOver_or_mem_chartTargetOffTSupport hs hx with h' | h'
  · exact absurd h' h
  · simp [divergenceSmul, localize_eq_zero_of_mem_chartTargetOffTSupport h', covariantDeriv_localize_eq_zero _ h']

theorem covariantDeriv_comp (e : Frame) {τ : RealFourSpace → ℝ} {u : ℝ → ℝ} {u' : ℝ} {x : RealFourSpace} (hτ : DifferentiableAt ℝ τ x)
    (hu : HasDerivAt u u' (τ x)) :
    covariantDeriv e (0 : Connection ℝ) (fun y => u (τ y)) x = u' • covariantDeriv e (0 : Connection ℝ) τ x := by
  ext i
  have := (hu.comp_hasFDerivAt x hτ.hasFDerivAt).fderiv
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, PiLp.smul_apply]
  rw [show (fun y => u (τ y)) = u ∘ τ from rfl, this]
  simp

theorem tsupport_comp_subset_setOf_pos {τ : X → ℝ} (hτ : Continuous τ) {u : ℝ → ℝ} (hu : ∀ t ≤ 1 / 4, u t = 0) :
    tsupport (fun p => u (τ p)) ⊆ {p | 0 < τ p} := by
  refine (closure_minimal (t := {p | 1 / 4 ≤ τ p}) (fun p hp => ?_)
    (isClosed_le continuous_const hτ)).trans fun p (hp : 1 / 4 ≤ τ p) => show 0 < τ p by linarith
  by_contra h
  exact hp (hu _ (le_of_lt (not_le.1 h)))

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem isContinuous_divergenceSmul_and_integral_eq_zero [MeasurableSpace X] [BorelSpace X] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact IntegralPropertiesHold] [Fact ScalarIdentities] [Fact IntegralDivergenceEqZero] (G : OrthonormalFrameMetric 𝒜) {O : Set X} {η : X → ℝ} {w : 𝒜.LocalFamily RealFourSpace}
    (hO : IsOpen O) (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) (hs : tsupport η ⊆ O) (hw : IsVectorFieldOn G O w) :
    𝒜.IsContinuous (divergenceSmul G η w) ∧ G.integral (divergenceSmul G η w) = 0 := by
  have hCo := hasSmoothSectionCalculus G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hCA := (hasMetricConnectionCalculus_of_fact G).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCo.trivial_isOrthogonalCocycle (hasMetricConnectionCalculus_of_fact G).2.1
  have h1 := isSmoothSection_cutoffField G hO hη hs hw.1 hw.2
  have h0 := integralDivergenceEqZero G _ h1
  have hd := hCo.trivial_isSmoothSection_iff.1 (hCA.isSmoothSection_divergence h1)
  have e : ∀ a, ∀ x ∈ 𝒜.chartTarget a, divergenceSmul G η w a x = divergence (G.frame a) (0 : Connection ℝ) (cutoffField 𝒜 O η w a) x :=
    fun a x hx => (divergence_cutoffField_eq G hO hη hs hw.1 a x hx).symm
  refine ⟨⟨fun a b x hx => ?_, fun a => (hd.1 a).continuousOn.congr (e a)⟩, ?_⟩
  · rw [e a x hx.1, e b _ (chart_symm_transition_and_mem_chartTarget hx).2]
    exact hd.2 a b x hx
  · rw [← h0]
    exact (integralPropertiesHold G).integral_congr e

theorem isVectorFieldOn_covariantDeriv [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] (G : OrthonormalFrameMetric 𝒜) {O : Set X} (hO : IsOpen O) {F : 𝒜.LocalFamily ℝ}
    (hF : ∀ a, ContDiffOn ℝ ∞ (F a) (𝒜.chartTargetOver O a))
    (hc : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, F a x = F b (𝒜.transition a b x)) :
    IsVectorFieldOn G O fun a => covariantDeriv (G.frame a) (0 : Connection ℝ) (F a) := by
  have hA := atlasPropertiesHold 𝒜
  refine ⟨fun a => contDiffOn_covariantDeriv ⟨hA.isOpen_chartImage O hO a, (G.frame_isSmoothOn a).contDiffOn.mono inter_subset_left,
    fun x hx => (G.frame_isSmoothOn a).isInvertible x hx.1⟩ contDiffOn_const (hF a), fun a b x hx => ?_⟩
  have ev : F a =ᶠ[𝓝 x] fun y => F b (𝒜.transition a b y) := by
    filter_upwards [((hA.isOpen_overlap a b).inter (hA.isOpen_chartImage O hO a)).mem_nhds hx] with y hy
    exact hc a b y hy
  have hd : DifferentiableAt ℝ (F b) (𝒜.transition a b x) :=
    ((hF b).contDiffAt ((hA.isOpen_chartImage O hO b).mem_nhds ((transition_mem_chartTargetOver_iff hx.1).2 hx.2))).differentiableAt (by simp)
  show covariantDeriv (G.frame a) (0 : Connection ℝ) (F a) x = _
  rw [(covariantDeriv_congr ev).eq_of_nhds]
  ext i
  have := (Fact.out : LocalIsometryNaturality).directionalDeriv_comp (G.frame_isLocalIsometry a b) x hx.1 hd i
  simp [covariantDeriv, covariantDerivAlong, this, pullbackTensorMap]

theorem norm_covariantDeriv_comp_depth_le [Fact AtlasPropertiesHold] {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (S : ConformalStructureData B) {R : ℝ}
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.depth) (hd : S.GradNormLeOn S.depth {p | -3 ≤ S.depth p ∧ S.depth p ≤ R} 1)
    {u : ℝ → ℝ} {u' : ℝ} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a)
    (hu : HasDerivAt u u' (𝒜.localize S.depth a x)) (h : u' = 0 ∨ 𝒜.localize S.depth a x ≤ R) (v : RealFourSpace) :
    |⟪covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => u (S.depth p)) a) x, v⟫| ≤ |u'| * ‖v‖ := by
  have hA := atlasPropertiesHold 𝒜
  have d1 : DifferentiableAt ℝ (𝒜.localize S.depth a) x :=
    (((hA.isSmooth_localize hτ) a).contDiffAt ((hA.isOpen_chartTarget a).mem_nhds hx.1)).differentiableAt (by simp)
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [show 𝒜.localize (fun p => u (S.depth p)) a = fun y => u (𝒜.localize S.depth a y) from rfl, covariantDeriv_comp _ d1 hu,
    norm_smul, Real.norm_eq_abs]
  rcases h with rfl | h
  · simp
  · have h0 : 0 < 𝒜.localize S.depth a x := hx.2
    exact mul_le_of_le_one_right (abs_nonneg _)
      (hd a x ⟨hx.1, show -3 ≤ 𝒜.localize S.depth a x by linarith, h⟩)

end ExponentialDecayWeight
end MonopoleEquations
