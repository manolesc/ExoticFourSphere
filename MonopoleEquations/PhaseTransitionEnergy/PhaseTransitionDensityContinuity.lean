import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PhaseTransitionDensityContinuity

theorem conjImagISign_eq (p : ℍ) : conjImagISign p = p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2 := by
  simp [conjImagISign, conjImMatrix, imCoords, imaginaryUnits, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

theorem continuous_conjImagISign : Continuous conjImagISign := by
  rw [show conjImagISign = fun p : ℍ => p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2 from funext conjImagISign_eq]
  exact (((Quaternion.continuous_re.pow 2).add (Quaternion.continuous_imI.pow 2)).sub
    (Quaternion.continuous_imJ.pow 2)).sub (Quaternion.continuous_imK.pow 2)

theorem coords_sq_sum_eq_one_of_mem_unitary {r s : ℕ} {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    k.1.re ^ 2 + k.1.imI ^ 2 + k.1.imJ ^ 2 + k.1.imK ^ 2 = 1 := by
  have h := congrArg (fun q : SpinGaugeMonoid r s => q.1.re) (Unitary.star_mul_self_of_mem hk)
  simp [Quaternion.re_mul] at h
  nlinarith [h]

theorem conjImagISign_eq_one_or_neg_one {r s : ℕ} {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (h : NormalizesImagI k.1) :
    conjImagISign k.1 = 1 ∨ conjImagISign k.1 = -1 := by
  have hn := coords_sq_sum_eq_one_of_mem_unitary hk
  rw [conjImagISign_eq]
  rcases h with ⟨hJ, hK⟩ | ⟨hR, hI⟩
  · left; rw [hJ, hK] at hn ⊢; nlinarith [hn]
  · right; rw [hR, hI] at hn ⊢; nlinarith [hn]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem transition_mem_chartTargetOver {Ω : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver Ω b := by
  obtain ⟨⟨_, hxs⟩, _, hΩ⟩ := hx
  refine ⟨(𝒜.chart b).map_source hxs, ?_⟩
  show (𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm x)) ∈ Ω
  rw [(𝒜.chart b).left_inv hxs]; exact hΩ

theorem localize_transition {α : Type} (f : X → α) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize f b (𝒜.transition a b x) = 𝒜.localize f a x := by
  show f ((𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm x))) = f ((𝒜.chart a).symm x)
  rw [(𝒜.chart b).left_inv hx.2]

theorem conjImagISign_eq_pm_one_and_locally_const (B : LiftedPrincipalBundle P 𝒜) {Ω : Set X} {a b : Fin 𝒜.numCharts} (hO : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a))
    (hN : B.NormalizesImagIOn Ω) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) :
    (conjImagISign (B.liftedTransition a b x).1 = 1 ∨ conjImagISign (B.liftedTransition a b x).1 = -1) ∧
      ∀ᶠ y in 𝓝 x, conjImagISign (B.liftedTransition a b y).1 = conjImagISign (B.liftedTransition a b x).1 := by
  have pm : ∀ y ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, conjImagISign (B.liftedTransition a b y).1 = 1 ∨ conjImagISign (B.liftedTransition a b y).1 = -1 :=
    fun y hy => conjImagISign_eq_one_or_neg_one (B.liftedTransition_mem_unitary a b y hy.1) (hN a b y hy)
  refine ⟨pm x hx, ?_⟩
  have hov : 𝒜.overlap a b ∈ 𝓝 x := Filter.mem_of_superset (hO.mem_nhds hx) inter_subset_left
  have hc : ContinuousAt (fun y => conjImagISign (B.liftedTransition a b y).1) x :=
    continuous_conjImagISign.continuousAt.comp (continuous_fst.continuousAt.comp
      ((B.contDiffOn_liftedTransition a b).continuousOn.continuousAt hov))
  filter_upwards [hc (Metric.ball_mem_nhds (conjImagISign (B.liftedTransition a b x).1) one_pos), hO.mem_nhds hx]
    with y hy hyS
  simp only [mem_preimage, Metric.mem_ball, Real.dist_eq] at hy
  rcases pm y hyS with h1 | h1 <;> rcases pm x hx with h2 | h2 <;> simp only [h1, h2] at hy ⊢ <;>
    (try norm_num at hy)

theorem norm_covariantDeriv_eq_of_isOddBoundedSmooth [Fact LocalIsometryNaturality] (M : CompatibleMetric B) {Ω : Set X} {U : 𝒜.LocalFamily ℝ} {a b : Fin 𝒜.numCharts}
    (hU : B.IsOddBoundedSmooth Ω U) (hOb : IsOpen (𝒜.chartTargetOver Ω b)) (hO : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a))
    (hN : B.NormalizesImagIOn Ω) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) :
    ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x‖ = ‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) (𝒜.transition a b x)‖ := by
  obtain ⟨hpm, hev⟩ := conjImagISign_eq_pm_one_and_locally_const B hO hN hx
  set σ := conjImagISign (B.liftedTransition a b x).1 with hσ
  have heq : U a =ᶠ[𝓝 x] fun y => σ • U b (𝒜.transition a b y) := by
    filter_upwards [hev, hO.mem_nhds hx] with y hy hyS
    rw [hU.eq_conjImagISign_mul_transition a b y hyS, hy, smul_eq_mul]
  have hd : DifferentiableAt ℝ (U b) (𝒜.transition a b x) :=
    ((hU.contDiffOn b).contDiffAt (hOb.mem_nhds (transition_mem_chartTargetOver hx))).differentiableAt (by simp)
  have hI := (M.isTransition a b).isLocalIsometry
  have key : covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x =
      σ • pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) (𝒜.transition a b x)) := by
    rw [(covariantDeriv_congr heq).eq_of_nhds]
    ext i
    have hdc := (Fact.out : LocalIsometryNaturality).directionalDeriv_comp hI x hx.1 hd i
    simp only [covariantDeriv, covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero,
      Frame.directionalDeriv_const_smul, hdc, pullbackTensorMap, piLpCLM_apply, PiLp.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, piLpProj_apply,
      ContinuousLinearMap.one_apply]
  rw [key, norm_smul, ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (hI.norm_frameChange_apply x hx.1) (fun v => by simp)).1]
  rcases hpm with h | h <;> simp [h]

theorem isCompatible_cutoffPhaseTransitionDensity [Fact LocalIsometryNaturality] (M : CompatibleMetric B) {Ω : Set X} {ζ : X → ℝ} {U : 𝒜.LocalFamily ℝ}
    (hsupp : tsupport ζ ⊆ Ω) (hU : B.IsOddBoundedSmooth Ω U) (hUO : ∀ a, IsOpen (𝒜.chartTargetOver Ω a))
    (hO : ∀ a b, IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a)) (hN : B.NormalizesImagIOn Ω) : 𝒜.IsCompatible (M.cutoffPhaseTransitionDensity ζ U) := by
  intro a b x hx
  show 𝒜.localize ζ a x ^ 2 * (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x‖ + (1 - U a x ^ 2)) =
    𝒜.localize ζ b (𝒜.transition a b x) ^ 2 *
      (‖covariantDeriv (M.frame b) (0 : Connection ℝ) (U b) (𝒜.transition a b x)‖ + (1 - U b (𝒜.transition a b x) ^ 2))
  rw [localize_transition ζ hx]
  by_cases hz : 𝒜.localize ζ a x = 0
  · simp [hz]
  have hxO : x ∈ 𝒜.chartTargetOver Ω a := ⟨hx.1, hsupp (subset_tsupport _ hz)⟩
  have hσ : conjImagISign (B.liftedTransition a b x).1 ^ 2 = 1 := by
    rcases (conjImagISign_eq_pm_one_and_locally_const B (hO a b) hN ⟨hx, hxO⟩).1 with h | h <;> rw [h] <;> norm_num
  rw [norm_covariantDeriv_eq_of_isOddBoundedSmooth M hU (hUO b) (hO a b) hN ⟨hx, hxO⟩, hU.eq_conjImagISign_mul_transition a b x ⟨hx, hxO⟩, mul_pow, hσ, one_mul]

theorem continuousOn_cutoffPhaseTransitionDensity (M : CompatibleMetric B) {Ω : Set X} {ζ : X → ℝ} {U : 𝒜.LocalFamily ℝ} (hζ : Continuous ζ)
    (hsupp : tsupport ζ ⊆ Ω) (hU : B.IsOddBoundedSmooth Ω U) (hUO : ∀ a, IsOpen (𝒜.chartTargetOver Ω a)) (a : Fin 𝒜.numCharts) :
    ContinuousOn (M.cutoffPhaseTransitionDensity ζ U a) (𝒜.chartTarget a) := by
  intro x hx
  have hlc : ContinuousOn (𝒜.localize ζ a) (𝒜.chartTarget a) := hζ.comp_continuousOn (𝒜.chart a).continuousOn_symm
  by_cases hxt : (𝒜.chart a).symm x ∈ tsupport ζ
  · have hxO : x ∈ 𝒜.chartTargetOver Ω a := ⟨hx, hsupp hxt⟩
    have hUa : ContinuousOn (U a) (𝒜.chartTargetOver Ω a) := (hU.contDiffOn a).continuousOn
    have hcov : ContinuousOn (covariantDeriv (M.frame a) (0 : Connection ℝ) (U a)) (𝒜.chartTargetOver Ω a) :=
      (contDiffOn_covariantDeriv ((M.frame_isSmoothOn a).mono (hUO a) inter_subset_left) contDiffOn_const
        (hU.contDiffOn a)).continuousOn
    have : ContinuousOn (fun y => 𝒜.localize ζ a y ^ 2 *
        (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) y‖ + (1 - U a y ^ 2))) (𝒜.chartTargetOver Ω a) :=
      ((hlc.mono inter_subset_left).pow 2).mul (hcov.norm.add (continuousOn_const.sub (hUa.pow 2)))
    exact (this.continuousAt ((hUO a).mem_nhds hxO)).continuousWithinAt
  · have hopen : IsOpen (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (tsupport ζ)ᶜ) :=
      (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
        (isClosed_tsupport ζ).isOpen_compl
    have hz : M.cutoffPhaseTransitionDensity ζ U a =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds ⟨hx, hxt⟩] with y hy
      simp [CompatibleMetric.cutoffPhaseTransitionDensity, FiniteAtlas.localize, image_eq_zero_of_notMem_tsupport hy.2]
    exact (continuousAt_const.congr hz.symm).continuousWithinAt

theorem cutoffPhaseTransitionDensity_nonneg (M : CompatibleMetric B) {Ω : Set X} {ζ : X → ℝ} {U : 𝒜.LocalFamily ℝ}
    (hsupp : tsupport ζ ⊆ Ω) (hU : B.IsOddBoundedSmooth Ω U) : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ M.cutoffPhaseTransitionDensity ζ U a x := by
  intro a x hx
  show 0 ≤ 𝒜.localize ζ a x ^ 2 * (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x‖ + (1 - U a x ^ 2))
  by_cases hz : 𝒜.localize ζ a x = 0
  · simp [hz]
  have hxO : x ∈ 𝒜.chartTargetOver Ω a := ⟨hx, hsupp (subset_tsupport _ hz)⟩
  obtain ⟨h1, h2⟩ := abs_le.mp (hU.abs_le_one a x hxO)
  have : U a x ^ 2 ≤ 1 := by nlinarith
  exact mul_nonneg (sq_nonneg _) (add_nonneg (norm_nonneg _) (by linarith))
end
end PhaseTransitionDensityContinuity

theorem oddFunctionDensityContinuous [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] : OddFunctionDensityContinuous := by
  intro X _ _ _ _ _ r s V _ _ P 𝒜 B M Ω ζ U hΩ hN hζ hsupp hU
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hUO : ∀ a, IsOpen (𝒜.chartTargetOver Ω a) := hA.isOpen_chartImage Ω hΩ
  have hO : ∀ a b, IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) := fun a b => (hA.isOpen_overlap a b).inter (hUO a)
  exact ⟨⟨PhaseTransitionDensityContinuity.isCompatible_cutoffPhaseTransitionDensity M hsupp hU hUO hO hN,
      fun a => PhaseTransitionDensityContinuity.continuousOn_cutoffPhaseTransitionDensity M hζ hsupp hU hUO a⟩,
    PhaseTransitionDensityContinuity.cutoffPhaseTransitionDensity_nonneg M hsupp hU, fun a b x hx => PhaseTransitionDensityContinuity.conjImagISign_eq_pm_one_and_locally_const B (hO a b) hN hx⟩

instance instFactOddFunctionDensityContinuous [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] : Fact OddFunctionDensityContinuous :=
  ⟨oddFunctionDensityContinuous⟩

theorem cutoffDataDependOnlyOnFrames : CutoffDataDependOnlyOnFrames := by
  intro X _ _ _ r s V _ _ P r' s' V' _ _ P' 𝒜 B B' M M' Ω ζ f he hk
  have hμ : M'.frameGeometry.frameVolumeMeasure = M.frameGeometry.frameVolumeMeasure := by simp only [CompatibleMetric.frameGeometry, OrthonormalFrameMetric.frameVolumeMeasure, he]
  have hint : ∀ g : 𝒜.LocalFamily ℝ, M'.frameGeometry.integral g = M.frameGeometry.integral g := fun g => by
    simp only [OrthonormalFrameMetric.integral, hμ]
  have hmm : ∀ U, M'.cutoffPhaseTransitionDensity ζ U = M.cutoffPhaseTransitionDensity ζ U := fun U => by
    funext a x; simp only [CompatibleMetric.cutoffPhaseTransitionDensity, he]
  refine ⟨fun C β ε ℓ h => ?_, fun lam h U hU => ?_⟩
  · obtain ⟨opn, norm, smζ, smf, ζ01, supp, fbd, dζ, ε01, kv, vol, volN, lev⟩ := h
    refine ⟨opn, fun a b x hx => ?_, smζ, smf, ζ01, supp, fbd, ?_, ε01, ?_, ?_, ?_, ?_⟩
    · unfold NormalizesImagI; rw [hk a b x hx.1]; exact norm a b x hx
    · simpa only [he] using dζ
    · simpa only [he, CompatibleMetric.twistCurvatureComponentZero] using kv
    · rw [hμ]; exact vol
    · rw [hμ]; exact volN
    · rw [hμ]; exact lev
  · have hB : B.IsOddBoundedSmooth Ω U :=
      ⟨hU.contDiffOn, fun a b x hx => by rw [← hk a b x hx.1]; exact hU.eq_conjImagISign_mul_transition a b x hx, hU.abs_le_one⟩
    rw [hint, hmm]; exact h U hB

instance instFactCutoffDataDependOnlyOnFrames : Fact CutoffDataDependOnlyOnFrames := ⟨cutoffDataDependOnlyOnFrames⟩

end MonopoleEquations
