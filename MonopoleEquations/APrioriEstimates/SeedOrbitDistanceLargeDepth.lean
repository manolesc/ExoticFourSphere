import MonopoleEquations.APrioriEstimates.SeedOrbitDistanceBoundedDepth
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace APrioriDepthEstimates

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem distSeedOrbit_le_half_of_bound_lt_depth [Fact GlobalUnitaryGaugePatching] [Fact PinnedPerturbationAdmissible] [Fact ScalarsCurrentsChartIndependent] [Fact AtlasPropertiesHold] [Fact LocalMaxAndSecondDerivInCoordinates]
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (ht : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) {Ω Y : Set X} {ζ lam : X → ℝ}
    {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} {C j R K₁ W ε v η : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hP : S.APrioriHypotheses Ω Y ζ lam Xp C j R K₁ W ε v η) (hj : 2 ≤ j) (hcfg : S.metric.IsSmoothConfiguration c)
    (hsol : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c) {δ δ₁ m K : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hδ₁ : δ ≤ δ₁) (hm : 0 < m) (hK0 : 0 ≤ K) (hK₁ : K / m + 1 ≤ K₁)
    (hPin : ∀ e U f lam a φ, IsUnitaryGaugeSolution e U f lam a φ → ∀ x ∈ U,
      ‖φ x‖ ≤ δ₁ → m * ‖seedCovariantDeriv e f φ x‖ ^ 2 + (m * lam x ^ 2 -
        K * (‖quarterComplexGradient e f x‖ ^ 2 + ‖e.connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature e f x‖)) * ‖φ x‖ ^ 2 ≤
      divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x)
    (hNear : S.IsNearSeedOrbit c {p | 0 ≤ S.depth p} δ)
    (hII : ∀ p, 3 / 2 ≤ S.depth p → S.depth p ≤ R → ∀ a, p ∈ (𝒜.chart a).source → distSeedOrbit (c.matterField a (𝒜.chart a p)) ≤ δ / 2) :
    ∀ p, R < S.depth p → ∀ a, p ∈ (𝒜.chart a).source → distSeedOrbit (c.matterField a (𝒜.chart a p)) ≤ δ / 2 := by
  intro p hp a hpa
  have hA := hP.quantitativeControl
  have hok := hA.qualitative
  have hR := hP.add_ten_le
  have hadm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hτc := hok.contMDiff_depth.continuous
  have hO : IsOpen {q | 0 < S.depth q} := isOpen_lt continuous_const hτc
  have hOΩ : {q | 0 < S.depth q} ⊆ Ω := fun q hq =>
    DepthCutoffSupport.mem_of_cutoff_eq_one S hok (hok.cutoff_eq_one_of_neg_one_le_depth q (by have : 0 < S.depth q := hq; linarith))
  have hNO : S.IsNearSeedOrbit c {q | 0 < S.depth q} δ₀ := fun a x hx =>
    (hNear a x ⟨hx.1, le_of_lt (show 0 < S.depth ((𝒜.chart a).symm x) from hx.2)⟩).trans_le hδ₀
  obtain ⟨α, φ, hUGF, hUGSol, -⟩ :=
    (@Fact.out GlobalUnitaryGaugePatching _) δ₀ n ht X 𝒜 B S Ω hok c {q | 0 < S.depth q} hcfg hO hOΩ hNO
  have hlΩ := DepthCutoffSupport.mem_of_apply_ne_one S hok hj hP.isCouplingBoost
  have hSol := DepthCutoffSupport.isPinnedSolutionOn_of_isPerturbedSolution S ht hok hP.isCouplingBoost.contMDiff hlΩ hP.isInteriorPerturbation hsol hO
    (fun q hq => le_of_lt (by have : 0 < S.depth q := hq; linarith))
  have hUG := hUGSol lam (fun q hq =>
    ⟨hok.cutoff_eq_one_of_neg_one_le_depth q (by have : 0 < S.depth q := hq; linarith), hP.isCouplingBoost.one_le q⟩) hSol
  have hucont : Continuous (fun q => smoothStepUp R (S.depth q)) :=
    Real.smoothTransition.continuous.comp ((continuous_const.mul (hτc.sub continuous_const)).add
      continuous_const)
  have husupp : tsupport (fun q => smoothStepUp R (S.depth q)) ⊆ Ω := by
    refine DepthCutoffSupport.tsupport_subset_of_le_depth S hok (a := R - 1 / 4) (by linarith) fun q hq => ?_
    by_contra h; push Not at h; exact hq (smoothStepUp_eq_zero_of_le_sub h.le)
  have hCur := ((@Fact.out ScalarsCurrentsChartIndependent _) δ₀ n ht X 𝒜 B S Ω hok).1 c hcfg
  have hF := (hCur.2.2 _ hucont husupp).2.2.1
  have hxa : 𝒜.chart a p ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hpa
  obtain ⟨b, y, hy, hmax⟩ := hadm.exists_forall_le hF a (𝒜.chart a p) hxa
  have hloc : ∀ b, ∀ z, 𝒜.localize (fun q => smoothStepUp R (S.depth q)) b z = smoothStepUp R (S.depth ((𝒜.chart b).symm z)) :=
    fun _ _ => rfl
  have hd0 : ∀ v, 0 ≤ distSeedOrbit v := fun v => infDist_nonneg
  set q := (𝒜.chart b).symm y with hq
  have hqs : q ∈ (𝒜.chart b).source := (𝒜.chart b).map_target hy
  have hqy : 𝒜.chart b q = y := (𝒜.chart b).right_inv hy
  have hmaxv : 𝒜.localize (fun q => smoothStepUp R (S.depth q)) b y * distSeedOrbit (c.matterField b y) ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [hloc, ← hq]
    rcases le_or_gt (S.depth q) R with h1 | h1
    · rcases le_or_gt (S.depth q) (R - 1 / 4) with h2 | h2
      · rw [smoothStepUp_eq_zero_of_le_sub h2, zero_mul]; positivity
      · have := hII q (by linarith) h1 b hqs
        rw [hqy] at this
        have h3 : distSeedOrbit (c.matterField b y) ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (hd0 _) this 2
        nlinarith [smoothStepUp_le_one R (S.depth q), smoothStepUp_nonneg R (S.depth q), sq_nonneg (distSeedOrbit (c.matterField b y))]
    · have hyO : y ∈ 𝒜.chartTargetOver {q | 0 < S.depth q} b := ⟨hy, show 0 < S.depth q by linarith⟩
      have hyN : y ∈ 𝒜.chartTargetOver {q | R < S.depth q} b := ⟨hy, show R < S.depth q from h1⟩
      have hOb := hadm.isOpen_chartImage _ hO b
      have hNb := hadm.isOpen_chartImage {q | R < S.depth q} (isOpen_lt (continuous_const (y := R)) hτc) b
      have hlt := fun z (hz : z ∈ 𝒜.chartTargetOver {q | 0 < S.depth q} b) => (hUGF.norm_lt_and_norm_eq_distSeedOrbit b z hz).2
      have hlm : IsLocalMax (fun z => ‖φ b z‖ ^ 2) y := by
        filter_upwards [hOb.mem_nhds hyO, hNb.mem_nhds hyN] with z hzO hzN
        have h2 := hmax b z hzN.1
        rw [hloc, hloc, smoothStepUp_eq_one_of_le (le_of_lt hzN.2), smoothStepUp_eq_one_of_le (le_of_lt hyN.2), one_mul, one_mul] at h2
        rw [hlt z hzO, hlt y hyO]; exact h2
      have hcd : ContDiffAt ℝ 2 (fun z => ‖φ b z‖ ^ 2) y :=
        (ContDiffAt.norm_sq ℝ ((hUG b).isUnitaryGauge.contDiffOn_spinor.contDiffAt (hOb.mem_nhds hyO))).of_le
          (WithTop.coe_le_coe.2 le_top)
      have hmp := ((@Fact.out LocalMaxAndSecondDerivInCoordinates _).covariantDeriv_eq_zero_and_nonpos_of_isLocalMax (S.metric.frame_isSmoothOn b) y hy hcd hlm).2
      have hφδ : ‖φ b y‖ ≤ δ₁ := by
        rw [hlt y hyO]
        exact ((hNear b y ⟨hy, le_of_lt (show 0 < S.depth q by linarith)⟩).trans_le hδ₁).le
      have hpin := hPin _ _ _ _ _ _ (hUG b) y hyO hφδ
      have hlam := hP.isCouplingBoost.bound_le_sq b y ⟨hy, show R - 3 ≤ S.depth q by linarith⟩
      have hmK : K + m ≤ m * K₁ := by
        have := mul_le_mul_of_nonneg_left hK₁ hm.le
        rw [mul_add, mul_div_cancel₀ _ hm.ne'] at this; linarith
      set T := ‖quarterComplexGradient (S.metric.frame b) (𝒜.localize S.conformalFactor b) y‖ ^ 2 + ‖(S.metric.frame b).connectionFormJKPart y‖ ^ 2 +
        ‖quarterTwistSelfDualCurvature (S.metric.frame b) (𝒜.localize S.conformalFactor b) y‖ with hT
      have hT0 : 0 ≤ T := by positivity
      have hlam' : K₁ * (1 + T) ≤ 𝒜.localize lam b y ^ 2 := by
        convert hlam using 2; rw [hT]; ring
      have hbr : m ≤ m * 𝒜.localize lam b y ^ 2 - K * T := by
        nlinarith [mul_le_mul_of_nonneg_left hlam' hm.le, mul_le_mul_of_nonneg_right hmK
          (by linarith : (0 : ℝ) ≤ 1 + T), mul_nonneg hm.le hT0, hK0]
      have hs : ‖φ b y‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖seedCovariantDeriv (S.metric.frame b) (𝒜.localize S.conformalFactor b) (φ b) y‖, sq_nonneg ‖φ b y‖]
      have hz : distSeedOrbit (c.matterField b y) = 0 := by
        rw [← hlt y hyO]; nlinarith [norm_nonneg (φ b y)]
      rw [hz]; simp; positivity
  have htar := hmax a (𝒜.chart a p) hxa
  rw [hloc, (𝒜.chart a).left_inv hpa, smoothStepUp_eq_one_of_le hp.le, one_mul] at htar
  have h2 := htar.trans hmaxv
  have hδ2 : 0 ≤ δ / 2 := by positivity
  nlinarith [hd0 (c.matterField a (𝒜.chart a p))]

end APrioriDepthEstimates
end MonopoleEquations
