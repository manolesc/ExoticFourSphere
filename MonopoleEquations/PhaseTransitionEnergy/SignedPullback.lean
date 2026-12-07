import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SignedPullback

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem mem_chart_chartIndex_source (p : X) : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec

theorem isOpen_chartTargetOver {Ω : Set X} (hΩ : IsOpen Ω) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Ω a) :=
  (𝒜.chart a).isOpen_inter_preimage_symm hΩ

theorem chart_mem_chartTargetOver {Ω : Set X} {p : X} (hp : p ∈ Ω) {a : Fin 𝒜.numCharts} (ha : p ∈ (𝒜.chart a).source) :
    𝒜.chart a p ∈ 𝒜.chartTargetOver Ω a := by
  refine ⟨(𝒜.chart a).map_source ha, ?_⟩
  show (𝒜.chart a).symm (𝒜.chart a p) ∈ Ω
  rw [(𝒜.chart a).left_inv ha]; exact hp

theorem signedPullback_apply {Z : Type} {ψ : Z → X} {σ : Fin 𝒜.numCharts → Z → ℝ} {U : 𝒜.LocalFamily ℝ} (z : Z) :
    𝒜.signedPullback ψ σ U z = σ (𝒜.chartIndex (ψ z)) z * U (𝒜.chartIndex (ψ z)) (𝒜.chart (𝒜.chartIndex (ψ z)) (ψ z)) := rfl

theorem signedPullback_eq_of_mem_source {Z : Type} [TopologicalSpace Z] {Ω : Set X} {ψ : Z → X} {Q : Set Z}
    {σ : Fin 𝒜.numCharts → Z → ℝ} {U : 𝒜.LocalFamily ℝ}
    (hmaps : ∀ z ∈ Q, ψ z ∈ Ω) (hbr : B.IsContinuousSignBranch ψ Q σ) (hU : B.IsOddBoundedSmooth Ω U)
    (a : Fin 𝒜.numCharts) (z : Z) (hz : z ∈ Q) (ha : ψ z ∈ (𝒜.chart a).source) :
    𝒜.signedPullback ψ σ U z = σ a z * U a (𝒜.chart a (ψ z)) := by
  obtain ⟨b, hbd⟩ : ∃ b, b = 𝒜.chartIndex (ψ z) := ⟨_, rfl⟩
  have hb : ψ z ∈ (𝒜.chart b).source := hbd ▸ mem_chart_chartIndex_source _
  have hx : 𝒜.chart a (ψ z) ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a := by
    refine ⟨⟨(𝒜.chart a).map_source ha, ?_⟩, chart_mem_chartTargetOver (hmaps z hz) ha⟩
    show (𝒜.chart a).symm (𝒜.chart a (ψ z)) ∈ (𝒜.chart b).source
    rw [(𝒜.chart a).left_inv ha]; exact hb
  have hodd := hU.eq_conjImagISign_mul_transition a b _ hx
  have hψ : 𝒜.transition a b (𝒜.chart a (ψ z)) = 𝒜.chart b (ψ z) := by
    simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart a).left_inv ha]
  rw [hψ] at hodd
  rw [signedPullback_apply, ← hbd, hbr.eq_mul_conjImagISign a b z hz ha hb, hodd]; ring

theorem abs_signedPullback_le_one {Z : Type} [TopologicalSpace Z] {Ω : Set X} {ψ : Z → X} {Q : Set Z}
    {σ : Fin 𝒜.numCharts → Z → ℝ} {U : 𝒜.LocalFamily ℝ}
    (hmaps : ∀ z ∈ Q, ψ z ∈ Ω) (hbr : B.IsContinuousSignBranch ψ Q σ) (hU : B.IsOddBoundedSmooth Ω U) (z : Z) (hz : z ∈ Q) :
    |𝒜.signedPullback ψ σ U z| ≤ 1 := by
  rw [signedPullback_apply, abs_mul]
  have h1 : |σ (𝒜.chartIndex (ψ z)) z| = 1 := by
    rcases hbr.eq_one_or_eq_neg_one _ z hz (mem_chart_chartIndex_source _) with h | h <;> rw [h] <;> norm_num
  rw [h1, one_mul]
  exact hU.abs_le_one _ _ (chart_mem_chartTargetOver (hmaps z hz) (mem_chart_chartIndex_source _))

theorem signedPullback_eventuallyEq_chart {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (M : CompatibleMetric B) {Ω : Set X}
    {ζ : X → ℝ} {ψ : Z → X} {Q K : Set Z} {C : ℝ} {σ : Fin 𝒜.numCharts → Z → ℝ} {U : 𝒜.LocalFamily ℝ}
    (hfit : M.IsControlledMap Ω ζ ψ Q K C) (hbr : B.IsContinuousSignBranch ψ Q σ) (hU : B.IsOddBoundedSmooth Ω U)
    (a : Fin 𝒜.numCharts) (z0 : Z) (h0 : z0 ∈ Q) (ha : ψ z0 ∈ (𝒜.chart a).source) :
    𝒜.signedPullback ψ σ U =ᶠ[𝓝 z0] fun z => σ a z0 * U a ((𝒜.chart a ∘ ψ) z) := by
  have hS : IsOpen (Q ∩ ψ ⁻¹' (𝒜.chart a).source) :=
    hfit.continuousOn.isOpen_inter_preimage hfit.isOpen (𝒜.chart a).open_source
  have h0S : z0 ∈ Q ∩ ψ ⁻¹' (𝒜.chart a).source := ⟨h0, ha⟩
  have hc : ContinuousAt (σ a) z0 := (hbr.continuousOn a).continuousAt (hS.mem_nhds h0S)
  filter_upwards [hS.mem_nhds h0S, hc.eventually (Ioo_mem_nhds
    (show σ a z0 - 1 < σ a z0 by linarith) (show σ a z0 < σ a z0 + 1 by linarith))] with z hzS hz1
  rw [signedPullback_eq_of_mem_source hfit.mapsTo hbr hU a z hzS.1 hzS.2]
  have : σ a z = σ a z0 := by
    rcases hbr.eq_one_or_eq_neg_one a z hzS.1 hzS.2 with h | h <;> rcases hbr.eq_one_or_eq_neg_one a z0 h0 ha with h' | h' <;>
      simp only [h, h'] at hz1 ⊢ <;> linarith [hz1.1, hz1.2]
  rw [this]; rfl

end SignedPullback
end MonopoleEquations

namespace MonopoleEquations
namespace SignedPullback

theorem fderiv_eq_inner_covariantDeriv_coframe (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) (hinv : (e x).IsInvertible) (w : RealFourSpace) :
    fderiv ℝ u x w = ⟪(covariantDeriv e (0 : Connection ℝ) u x : RealFourSpace), e.coframe x w⟫ := by
  have hw : e x (e.coframe x w) = w := by
    obtain ⟨E, hE⟩ := hinv
    simp only [Frame.coframe, ← hE, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
  conv_lhs => rw [← hw, ← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (e.coframe x w)]
  simp [map_sum, map_smul, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, PiLp.inner_apply]

theorem abs_fderiv_le_norm_covariantDeriv_mul (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) (hinv : (e x).IsInvertible) (w : RealFourSpace) :
    |fderiv ℝ u x w| ≤ ‖covariantDeriv e (0 : Connection ℝ) u x‖ * ‖e.coframe x w‖ := by
  rw [fderiv_eq_inner_covariantDeriv_coframe e u x hinv w]
  exact abs_real_inner_le_norm _ _

end SignedPullback
end MonopoleEquations

namespace MonopoleEquations
namespace SignedPullback

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set X}
  {ζ : X → ℝ} {ψ : Z → X} {Q K : Set Z} {C : ℝ} {σ : Fin 𝒜.numCharts → Z → ℝ} {U : 𝒜.LocalFamily ℝ}

theorem contDiffAt_chart_comp_and_localFamily (M : CompatibleMetric B) (hΩ : IsOpen Ω) (hfit : M.IsControlledMap Ω ζ ψ Q K C) (hU : B.IsOddBoundedSmooth Ω U)
    (a : Fin 𝒜.numCharts) (z : Z) (hz : z ∈ Q) (ha : ψ z ∈ (𝒜.chart a).source) :
    ContDiffAt ℝ 1 (𝒜.chart a ∘ ψ) z ∧ ContDiffAt ℝ ∞ (U a) ((𝒜.chart a ∘ ψ) z) := by
  have hS : IsOpen (Q ∩ ψ ⁻¹' (𝒜.chart a).source) :=
    hfit.continuousOn.isOpen_inter_preimage hfit.isOpen (𝒜.chart a).open_source
  exact ⟨(hfit.contDiffOn_chart_comp a).contDiffAt (hS.mem_nhds ⟨hz, ha⟩),
    (hU.contDiffOn a).contDiffAt ((isOpen_chartTargetOver hΩ a).mem_nhds (chart_mem_chartTargetOver (hfit.mapsTo z hz) ha))⟩

theorem hasFDerivAt_signedPullback (M : CompatibleMetric B) (hΩ : IsOpen Ω) (hfit : M.IsControlledMap Ω ζ ψ Q K C) (hbr : B.IsContinuousSignBranch ψ Q σ)
    (hU : B.IsOddBoundedSmooth Ω U) (a : Fin 𝒜.numCharts) (z : Z) (hz : z ∈ Q) (ha : ψ z ∈ (𝒜.chart a).source) :
    HasFDerivAt (𝒜.signedPullback ψ σ U)
      (σ a z • (fderiv ℝ (U a) ((𝒜.chart a ∘ ψ) z)).comp (fderiv ℝ (𝒜.chart a ∘ ψ) z)) z := by
  obtain ⟨hg, hu⟩ := contDiffAt_chart_comp_and_localFamily M hΩ hfit hU a z hz ha
  have h1 := ((hu.differentiableAt (by simp)).hasFDerivAt.comp z
    (hg.differentiableAt one_ne_zero).hasFDerivAt).const_mul (σ a z)
  exact h1.congr_of_eventuallyEq (signedPullback_eventuallyEq_chart M hfit hbr hU a z hz ha)

theorem contDiffOn_signedPullback (M : CompatibleMetric B) (hΩ : IsOpen Ω) (hfit : M.IsControlledMap Ω ζ ψ Q K C) (hbr : B.IsContinuousSignBranch ψ Q σ)
    (hU : B.IsOddBoundedSmooth Ω U) : ContDiffOn ℝ 1 (𝒜.signedPullback ψ σ U) Q := by
  intro z hz
  have hb := mem_chart_chartIndex_source (𝒜 := 𝒜) (ψ z)
  obtain ⟨hg, hu⟩ := contDiffAt_chart_comp_and_localFamily M hΩ hfit hU _ z hz hb
  have h1 : ContDiffAt ℝ 1 (fun y => σ (𝒜.chartIndex (ψ z)) z * U (𝒜.chartIndex (ψ z)) ((𝒜.chart (𝒜.chartIndex (ψ z)) ∘ ψ) y)) z :=
    contDiffAt_const.mul ((hu.of_le (by simp)).comp z hg)
  exact (h1.congr_of_eventuallyEq (signedPullback_eventuallyEq_chart M hfit hbr hU _ z hz hb)).contDiffWithinAt

end SignedPullback
end MonopoleEquations

namespace MonopoleEquations
namespace SignedPullback

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set X}
  {ζ : X → ℝ} {ψ : Z → X} {Q K : Set Z} {C : ℝ} {σ : Fin 𝒜.numCharts → Z → ℝ} {U : 𝒜.LocalFamily ℝ}

theorem norm_fderiv_signedPullback_add_le_density (M : CompatibleMetric B) (hΩ : IsOpen Ω) (hC : 0 ≤ C) (hfit : M.IsControlledMap Ω ζ ψ Q K C)
    (hbr : B.IsContinuousSignBranch ψ Q σ) (hU : B.IsOddBoundedSmooth Ω U) (z : Z) (hzK : z ∈ K) :
    ‖fderiv ℝ (𝒜.signedPullback ψ σ U) z‖ + (1 - 𝒜.signedPullback ψ σ U z ^ 2) ≤
      (C + 1) * 𝒜.globalize (M.cutoffPhaseTransitionDensity ζ U) (ψ z) := by
  have hz : z ∈ Q := hfit.subset hzK
  set b := 𝒜.chartIndex (ψ z) with hbd
  have hb : ψ z ∈ (𝒜.chart b).source := mem_chart_chartIndex_source _
  have hσ : σ b z = 1 ∨ σ b z = -1 := hbr.eq_one_or_eq_neg_one b z hz hb
  have hσ1 : |σ b z| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ2 : σ b z ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set x := 𝒜.chart b (ψ z) with hxd
  have hinv : (M.frame b x).IsInvertible := (M.frame_isSmoothOn b).isInvertible x ((𝒜.chart b).map_source hb)
  have hUx : |U b x| ≤ 1 := hU.abs_le_one b x (chart_mem_chartTargetOver (hfit.mapsTo z hz) hb)
  have h1U : 0 ≤ 1 - U b x ^ 2 := by
    have := (sq_le_one_iff_abs_le_one (U b x)).2 hUx; linarith
  have hD : ‖fderiv ℝ (𝒜.signedPullback ψ σ U) z‖ ≤ C * ‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) x‖ := by
    rw [(hasFDerivAt_signedPullback M hΩ hfit hbr hU b z hz hb).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun v => ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, hσ1, one_mul]
    calc |fderiv ℝ (U b) ((𝒜.chart b ∘ ψ) z) (fderiv ℝ (𝒜.chart b ∘ ψ) z v)|
        ≤ ‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) x‖ *
            ‖(M.frame b).coframe x (fderiv ℝ (𝒜.chart b ∘ ψ) z v)‖ :=
          abs_fderiv_le_norm_covariantDeriv_mul (M.frame b) (U b) x hinv _
      _ ≤ ‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) x‖ * (C * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hfit.norm_coframe_fderiv_le b z hzK hb v) (norm_nonneg _)
      _ = C * ‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) x‖ * ‖v‖ := by ring
  have hglue : 𝒜.globalize (M.cutoffPhaseTransitionDensity ζ U) (ψ z) =
      ‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) x‖ + (1 - U b x ^ 2) := by
    have e1 : 𝒜.globalize (M.cutoffPhaseTransitionDensity ζ U) (ψ z) = M.cutoffPhaseTransitionDensity ζ U b x := rfl
    have e2 : 𝒜.localize ζ b x = 1 := by
      simp only [FiniteAtlas.localize, Function.comp_apply, hxd, (𝒜.chart b).left_inv hb, hfit.cutoff_eq_one z hzK]
    rw [e1, CompatibleMetric.cutoffPhaseTransitionDensity, e2]; ring
  have hpull : 𝒜.signedPullback ψ σ U z ^ 2 = U b x ^ 2 := by
    rw [signedPullback_apply, mul_pow, hσ2, one_mul]
  rw [hglue, hpull]
  nlinarith [mul_nonneg hC h1U, norm_nonneg (covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) x)]

end SignedPullback

theorem signedPullbackProperties : SignedPullbackProperties := by
  intro X _ _ _ _ _ r s V _ _ P 𝒜 B M Z _ _ Ω ζ ψ Q K C σ U hΩ _ hC hfit hbr hU
  exact ⟨SignedPullback.contDiffOn_signedPullback M hΩ hfit hbr hU, SignedPullback.abs_signedPullback_le_one hfit.mapsTo hbr hU,
    fun a z hz ha => SignedPullback.signedPullback_eq_of_mem_source hfit.mapsTo hbr hU a z hz ha,
    SignedPullback.norm_fderiv_signedPullback_add_le_density M hΩ hC hfit hbr hU⟩

instance instFactSignedPullbackProperties : Fact SignedPullbackProperties := ⟨signedPullbackProperties⟩

end MonopoleEquations
