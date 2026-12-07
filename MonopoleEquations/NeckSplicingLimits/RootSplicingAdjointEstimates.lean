import MonopoleEquations.NeckSplicingLimits.ModGaugeConvergenceLinearity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RootSplicingLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

section
theorem adjointChiralCodiffOperator_smul [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (β : RealFourSpace → ℝ)
    (σ : RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace) (hβ : DifferentiableAt ℝ β x) (hσ : DifferentiableAt ℝ σ x) :
    P.adjointChiralCodiffOperator e A (fun y => β y • σ y) x = β x • P.adjointChiralCodiffOperator e A σ x - ∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i (σ x) := by
  obtain ⟨-, hDm, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  rw [hDm e A (fun y => β y • σ y) x (hβ.smul hσ), hDm e A σ x hσ]
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_smul hβ hσ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_neg, smul_add]
  abel

theorem adjointChiralCodiffOperator_eq_zero_of_eventuallyEq [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (σ : RealFourSpace → DeformationTargetFiber r s V)
    (x : RealFourSpace) (h : σ =ᶠ[𝓝 x] 0) : P.adjointChiralCodiffOperator e A σ x = 0 := by
  obtain ⟨-, hDm, -⟩ := (Fact.out : DeformationOperatorLocalCalculus) r s V P (fun _ => 0) hP
  have hd : DifferentiableAt ℝ σ x :=
    (differentiableAt_const (0 : DeformationTargetFiber r s V)).congr_of_eventuallyEq h
  have h1 : fderiv ℝ σ x = 0 := by
    rw [h.fderiv_eq]; exact fderiv_const_apply _
  have h2 : σ x = 0 := h.eq_of_nhds
  rw [hDm e A σ x hd]
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h1, h2]

theorem norm_sum_smul_adjointDeformationSymbol_le (e : Frame) (β : RealFourSpace → ℝ) (x : RealFourSpace) (w : DeformationTargetFiber r s V) :
    ‖∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i w‖ ≤ (∑ i, ‖P.adjointDeformationSymbol i‖) * ‖covariantDeriv e (0 : Connection ℝ) β x‖ * ‖w‖ := by
  have hc : ∀ i, ‖e.directionalDeriv i β x‖ ≤ ‖covariantDeriv e (0 : Connection ℝ) β x‖ := fun i => by
    have := PiLp.norm_apply_le (covariantDeriv e (0 : Connection ℝ) β x) i
    simpa [covariantDeriv, covariantDerivAlong] using this
  calc ‖∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i w‖ ≤ ∑ i, ‖e.directionalDeriv i β x • P.adjointDeformationSymbol i w‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖covariantDeriv e (0 : Connection ℝ) β x‖ * (‖P.adjointDeformationSymbol i‖ * ‖w‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hc i) ((P.adjointDeformationSymbol i).le_opNorm w) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i, ‖P.adjointDeformationSymbol i‖) * ‖covariantDeriv e (0 : Connection ℝ) β x‖ * ‖w‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by beta_reduce; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_sub {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x - g a x :=
  ⟨fun a b x hx => by beta_reduce; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).sub (hg.2 a)⟩

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by beta_reduce; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous fun _ _ => c :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_const_mul {f : 𝒜.LocalFamily ℝ} (c : ℝ) (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by beta_reduce; rw [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

theorem exists_isNormBoundedBy_of_isSmoothSection [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) (u : 𝒜.LocalFamily W)
    (hu : κ.IsSmoothSection u) : ∃ C, 0 ≤ C ∧ 𝒜.IsNormBoundedBy u C := by
  have hat : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hcf := (((@Fact.out HasSmoothSectionCalculus _) G κ κ).isSmooth_norm_sq hκ hu).1
  by_cases h : ∃ a, ∃ x ∈ 𝒜.chartTarget a, True
  · obtain ⟨a, x, hx, -⟩ := h
    obtain ⟨b, y, hy, hmax⟩ := hat.exists_forall_le hcf a x hx
    exact ⟨‖u b y‖, norm_nonneg _, fun c z hz => hmax c z hz⟩
  · exact ⟨0, le_rfl, fun a x hx => (h ⟨a, x, hx, trivial⟩).elim⟩

variable [MeasurableSpace X] [BorelSpace X] {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_nonneg [Fact IntegralPropertiesHold] (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] (u : 𝒜.LocalFamily W) :
    0 ≤ M.l2NormSq u :=
  ((@Fact.out IntegralPropertiesHold _) M.frameGeometry).integral_nonneg fun a x _ => sq_nonneg _

theorem sq_l2Inner_le_l2NormSq_mul_l2NormSq [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) (R u : 𝒜.LocalFamily W)
    (hR : κ.IsSmoothSection R) (hu : κ.IsSmoothSection u) : M.l2Inner R u ^ 2 ≤ M.l2NormSq R * M.l2NormSq u := by
  have hm := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hc := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry κ κ
  have hi := (hc.isSmooth_inner hκ hR hu).1
  have hnR := (hc.isSmooth_norm_sq hκ hR).1
  have hnu := (hc.isSmooth_norm_sq hκ hu).1
  have hp := isContinuous_mul hnR hnu
  have h1 : M.l2Inner R u ≤ M.frameGeometry.integral fun a x => ‖R a x‖ * ‖u a x‖ :=
    hm.integral_mono hi hp fun a x _ => real_inner_le_norm _ _
  have h2 : -M.l2Inner R u ≤ M.frameGeometry.integral fun a x => ‖R a x‖ * ‖u a x‖ := by
    have e := hm.integral_const_mul (-1) fun a x => ⟪R a x, u a x⟫
    have h3 := hm.integral_mono (isContinuous_const_mul (-1) hi) hp fun a x _ => by
      have := abs_real_inner_le_norm (R a x) (u a x)
      have := neg_abs_le (⟪R a x, u a x⟫)
      linarith [abs_nonneg (⟪R a x, u a x⟫)]
    unfold CompatibleMetric.l2Inner
    linarith
  have h4 := hm.integral_mul_sq_le_mul_integral_sq hnR hnu
  have h5 : |M.l2Inner R u| ≤ M.frameGeometry.integral fun a x => ‖R a x‖ * ‖u a x‖ := abs_le.2 ⟨by linarith, h1⟩
  calc M.l2Inner R u ^ 2 = |M.l2Inner R u| ^ 2 := (sq_abs _).symm
    _ ≤ (M.frameGeometry.integral fun a x => ‖R a x‖ * ‖u a x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    _ ≤ M.l2NormSq R * M.l2NormSq u := h4

theorem tendsto_l2Inner_cutoff_smul [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (β : X → ℝ) (hβc : Continuous β) (hβ01 : ∀ q, 0 ≤ β q ∧ β q ≤ 1)
    (u v : 𝒜.LocalFamily W) (huv : 𝒜.IsContinuous fun a x => ⟪u a x, v a x⟫) (K : ℝ) (hu : 𝒜.IsNormBoundedBy u K)
    (hv : 𝒜.IsNormBoundedBy v K) :
    |M.l2Inner (fun a x => 𝒜.localize β a x • u a x) (fun a x => 𝒜.localize β a x • v a x) - M.l2Inner u v| ≤
      2 * K ^ 2 * M.frameGeometry.integral (𝒜.localize fun q => 1 - β q) := by
  have hm := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hat : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hb : 𝒜.IsContinuous (𝒜.localize β) := hat.continuous_localize hβc
  have hb1 : 𝒜.IsContinuous (𝒜.localize fun q => 1 - β q) := hat.continuous_localize (continuous_const.sub hβc)
  have e : M.l2Inner (fun a x => 𝒜.localize β a x • u a x) (fun a x => 𝒜.localize β a x • v a x) =
      M.frameGeometry.integral fun a x => 𝒜.localize β a x * 𝒜.localize β a x * ⟪u a x, v a x⟫ := by
    unfold CompatibleMetric.l2Inner
    congr 1; funext a x
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hbb := isContinuous_mul (isContinuous_mul hb hb) huv
  have hD := isContinuous_sub hbb huv
  rw [e, show M.l2Inner u v = M.frameGeometry.integral fun a x => ⟪u a x, v a x⟫ from rfl, ← hm.integral_sub hbb huv]
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |𝒜.localize β a x * 𝒜.localize β a x * ⟪u a x, v a x⟫ - ⟪u a x, v a x⟫| ≤
      2 * K ^ 2 * 𝒜.localize (fun q => 1 - β q) a x := by
    intro a x hx
    have hb0 : 0 ≤ 𝒜.localize β a x := (hβ01 _).1
    have hb1' : 𝒜.localize β a x ≤ 1 := (hβ01 _).2
    have hl : 𝒜.localize (fun q => 1 - β q) a x = 1 - 𝒜.localize β a x := rfl
    have hK : |⟪u a x, v a x⟫| ≤ K * K :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hu a x hx) (hv a x hx) (norm_nonneg _)
        ((norm_nonneg _).trans (hu a x hx)))
    rw [hl, show 𝒜.localize β a x * 𝒜.localize β a x * ⟪u a x, v a x⟫ - ⟪u a x, v a x⟫ =
      (𝒜.localize β a x * 𝒜.localize β a x - 1) * ⟪u a x, v a x⟫ by ring, abs_mul]
    have h1 : |𝒜.localize β a x * 𝒜.localize β a x - 1| ≤ 2 * (1 - 𝒜.localize β a x) := by
      rw [abs_le]; constructor <;> nlinarith
    calc |𝒜.localize β a x * 𝒜.localize β a x - 1| * |⟪u a x, v a x⟫| ≤ (2 * (1 - 𝒜.localize β a x)) * (K * K) :=
          mul_le_mul h1 hK (abs_nonneg _) (by linarith)
      _ = 2 * K ^ 2 * (1 - 𝒜.localize β a x) := by ring
  have hR := isContinuous_const_mul (2 * K ^ 2) hb1
  have e2 := hm.integral_const_mul (2 * K ^ 2) (𝒜.localize fun q => 1 - β q)
  have i1 := hm.integral_mono hD hR fun a x hx => (le_abs_self _).trans (hpt a x hx)
  have i2 := hm.integral_mono (isContinuous_const_mul (-1) hD) hR fun a x hx => by
    have := neg_abs_le (𝒜.localize β a x * 𝒜.localize β a x * ⟪u a x, v a x⟫ - ⟪u a x, v a x⟫)
    have := hpt a x hx
    linarith
  have e3 := hm.integral_const_mul (-1) fun a x =>
    𝒜.localize β a x * 𝒜.localize β a x * ⟪u a x, v a x⟫ - ⟪u a x, v a x⟫
  rw [abs_le]; constructor <;> linarith

theorem integral_one_sub_nonneg_and_sq_le [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] (M : CompatibleMetric B) (β : X → ℝ) (hβc : Continuous β)
    (hβ01 : ∀ q, 0 ≤ β q ∧ β q ≤ 1) :
    0 ≤ M.frameGeometry.integral (𝒜.localize fun q => 1 - β q) ∧ M.frameGeometry.integral (𝒜.localize fun q => 1 - β q) ^ 2 ≤
      M.l2NormSq (𝒜.localize fun q => 1 - β q) * M.frameGeometry.integral (fun _ _ => 1) := by
  have hm := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hat : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hb1 : 𝒜.IsContinuous (𝒜.localize fun q => 1 - β q) := hat.continuous_localize (continuous_const.sub hβc)
  refine ⟨hm.integral_nonneg fun a x _ => by
    show 0 ≤ 1 - β _; linarith [(hβ01 ((𝒜.chart a).symm x)).2], ?_⟩
  have h := hm.integral_mul_sq_le_mul_integral_sq hb1 (isContinuous_const 1)
  have e1 : (fun a x => 𝒜.localize (fun q => 1 - β q) a x * (1 : ℝ)) = 𝒜.localize fun q => 1 - β q := by
    funext a x; ring
  have e2 : (fun (a : Fin 𝒜.numCharts) (x : RealFourSpace) => (1 : ℝ) ^ 2) = fun _ _ => 1 := by funext a x; ring
  have e3 : M.l2NormSq (𝒜.localize fun q => 1 - β q) =
      M.frameGeometry.integral fun a x => 𝒜.localize (fun q => 1 - β q) a x ^ 2 := by
    unfold CompatibleMetric.l2NormSq; congr 1; funext a x; rw [Real.norm_eq_abs, sq_abs]
  rw [e1, e2] at h
  rw [e3]; exact h

theorem l2NormSq_le_of_norm_le_cutoff_add_covariantDeriv [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (M : CompatibleMetric B) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (R : 𝒜.LocalFamily W) (hR : 𝒜.IsContinuous fun a x => ‖R a x‖ ^ 2)
    (β : X → ℝ) (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β) (c1 c2 : ℝ)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖R a x‖ ≤ c1 * (1 - 𝒜.localize β a x) + c2 * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖)
    (hβ01 : ∀ q, 0 ≤ β q ∧ β q ≤ 1) :
    M.l2NormSq R ≤ 2 * c1 ^ 2 * M.l2NormSq (𝒜.localize fun q => 1 - β q) +
      2 * c2 ^ 2 * M.l2NormSq (fun a => covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a)) := by
  have hm := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hat : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hct := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  obtain ⟨-, hconn0, hconn⟩ := (@Fact.out HasMetricConnectionCalculus _) M.frameGeometry
  have hcapi := hconn (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hct.trivial_isOrthogonalCocycle (hconn0 (W := ℝ))
  have hsec : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize β) := hct.trivial_isSmoothSection_iff.2 ⟨hat.isSmooth_localize hβ, hat.isCompatible_localize β⟩
  have hcov := hcapi.isSmoothSection_covariantDeriv hsec
  have hct2 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
  have hcf2 : 𝒜.IsContinuous fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ ^ 2 :=
    (hct2.isSmooth_norm_sq (hct.cotangentTensor_isOrthogonalCocycle hct.trivial_isOrthogonalCocycle) hcov).2.1
  have hb1 : 𝒜.IsContinuous (𝒜.localize fun q => 1 - β q) := hat.continuous_localize (continuous_const.sub hβ.continuous)
  have hcf1 : 𝒜.IsContinuous fun a x => ‖𝒜.localize (fun q => 1 - β q) a x‖ ^ 2 := by
    have := isContinuous_mul hb1 hb1
    refine ⟨fun a b x hx => ?_, fun a => ?_⟩
    · simp only [Real.norm_eq_abs, sq_abs]; rw [hb1.1 a b x hx]
    · exact ((hb1.2 a).norm).pow 2
  have hsum := hm.integral_add (isContinuous_const_mul (2 * c1 ^ 2) hcf1) (isContinuous_const_mul (2 * c2 ^ 2) hcf2)
  rw [hm.integral_const_mul, hm.integral_const_mul] at hsum
  have hmono := hm.integral_mono hR (isContinuous_add (isContinuous_const_mul (2 * c1 ^ 2) hcf1) (isContinuous_const_mul (2 * c2 ^ 2) hcf2))
    fun a x hx => by
      have h1 := h a x hx
      have hl : ‖𝒜.localize (fun q => 1 - β q) a x‖ ^ 2 = (1 - 𝒜.localize β a x) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [hl]
      have h0 := norm_nonneg (R a x)
      have h2 : ‖R a x‖ ^ 2 ≤ (c1 * (1 - 𝒜.localize β a x) +
          c2 * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      nlinarith [sq_nonneg (c1 * (1 - 𝒜.localize β a x) - c2 * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖)]
  unfold CompatibleMetric.l2NormSq
  rw [← hsum]
  exact hmono
end


section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem integral_congr_of_frame_eq [MeasurableSpace X] (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) :
    G.integral f = G'.integral f := by
  have hμ : G.frameVolumeMeasure = G'.frameVolumeMeasure := by simp only [OrthonormalFrameMetric.frameVolumeMeasure, h]
  simp only [OrthonormalFrameMetric.integral, hμ]

theorem frameGeometry_frame {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) : M.frameGeometry.frame = M.frame := rfl

theorem ofSameSpinTransitions_frame {B B₂ : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B₂) : (M.ofSameSpinTransitions h).frame = M.frame := rfl

theorem ofSameSpinTransitions_integral [MeasurableSpace X] {B B₂ : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B₂) (f : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral f = M.frameGeometry.integral f :=
  integral_congr_of_frame_eq _ _ (by rw [frameGeometry_frame, frameGeometry_frame, ofSameSpinTransitions_frame]) f

theorem ofSameSpinTransitions_l2NormSq [MeasurableSpace X] {B B₂ : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B₂) {W : Type}
    [NormedAddCommGroup W] (u : 𝒜.LocalFamily W) : (M.ofSameSpinTransitions h).l2NormSq u = M.l2NormSq u := ofSameSpinTransitions_integral M h _

theorem ofSameSpinTransitions_localDeformationAdjoint {B B₂ : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B₂) (A : Fin 𝒜.numCharts → GaugePotential r s)
    (u : 𝒜.LocalFamily (DeformationTargetFiber r s V)) : (M.ofSameSpinTransitions h).localDeformationAdjoint A u = M.localDeformationAdjoint A u := by
  funext a; simp only [CompatibleMetric.localDeformationAdjoint, ofSameSpinTransitions_frame]

theorem ofSameSpinTransitions_l2Inner [MeasurableSpace X] {B B₂ : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B₂) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) :
    (M.ofSameSpinTransitions h).l2Inner u v = M.l2Inner u v := ofSameSpinTransitions_integral M h _

theorem metric_l2Inner [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) :
    (B'.metric M t).l2Inner u v = (M t).l2Inner u v := ofSameSpinTransitions_l2Inner _ _ u v

theorem norm_adjointChiralCodiffOperator_smul_sub_le [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) (β : RealFourSpace → ℝ) (σ : RealFourSpace → DeformationTargetFiber r s V)
    (U : DeformationDomainFiber r s V) (x : RealFourSpace) (hβ : DifferentiableAt ℝ β x) (hσ : DifferentiableAt ℝ σ x)
    (hU : P.adjointChiralCodiffOperator e A σ x = U) (hβ01 : 0 ≤ β x ∧ β x ≤ 1) (K1 K2 : ℝ) (h1 : ‖σ x‖ ≤ K1)
    (h2 : ‖U‖ ≤ K2) :
    ‖P.adjointChiralCodiffOperator e A (fun y => β y • σ y) x - U‖ ≤
      K2 * (1 - β x) + ((∑ i, ‖P.adjointDeformationSymbol i‖) * K1) * ‖covariantDeriv e (0 : Connection ℝ) β x‖ := by
  rw [adjointChiralCodiffOperator_smul hP e A β σ x hβ hσ, hU]
  have e1 : β x • U - ∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i (σ x) - U =
      (β x - 1) • U - ∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i (σ x) := by
    rw [sub_smul, one_smul]; abel
  rw [e1]
  have h3 := norm_sum_smul_adjointDeformationSymbol_le (P := P) e β x (σ x)
  have hG : 0 ≤ ∑ i, ‖P.adjointDeformationSymbol i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hc : 0 ≤ ‖covariantDeriv e (0 : Connection ℝ) β x‖ := norm_nonneg _
  have h4 : |β x - 1| * ‖U‖ ≤ K2 * (1 - β x) := by
    rw [abs_of_nonpos (by linarith [hβ01.2])]
    nlinarith [norm_nonneg U, hβ01.2]
  have h5 : (∑ i, ‖P.adjointDeformationSymbol i‖) * ‖covariantDeriv e (0 : Connection ℝ) β x‖ * ‖σ x‖ ≤
      (∑ i, ‖P.adjointDeformationSymbol i‖) * K1 * ‖covariantDeriv e (0 : Connection ℝ) β x‖ := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hG hc)
    linarith
  calc ‖(β x - 1) • U - ∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i (σ x)‖
      ≤ ‖(β x - 1) • U‖ + ‖∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i (σ x)‖ := norm_sub_le _ _
    _ = |β x - 1| * ‖U‖ + ‖∑ i, e.directionalDeriv i β x • P.adjointDeformationSymbol i (σ x)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ K2 * (1 - β x) + (∑ i, ‖P.adjointDeformationSymbol i‖) * K1 * ‖covariantDeriv e (0 : Connection ℝ) β x‖ :=
        add_le_add h4 (h3.trans h5)

theorem norm_thickenedAdjointOperator_smul_le [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (p : ThickeningChoice 𝒜 r s V) (β : 𝒜.LocalFamily ℝ)
    (σ : 𝒜.LocalFamily (DeformationTargetFiber r s V)) (γ : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hβ : DifferentiableAt ℝ (β a) x) (hσ : DifferentiableAt ℝ (σ a) x)
    (hU : P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (σ a) x = orthogonalSumMk (p.wordCombination M c γ.1 a x).fst (p.wordCombination M c γ.2 a x).snd)
    (hβ01 : 0 ≤ β a x ∧ β a x ≤ 1) (K1 K2 : ℝ) (h1 : ‖σ a x‖ ≤ K1)
    (h2 : ‖orthogonalSumMk (p.wordCombination M c γ.1 a x).fst (p.wordCombination M c γ.2 a x).snd‖ ≤ K2) :
    ‖p.thickenedAdjointOperator M c (fun a y => β a y • σ a y, γ) a x‖ ≤
      K2 * (1 - β a x) + ((∑ i, ‖P.adjointDeformationSymbol i‖) * K1) * ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (β a) x‖ := by
  have h := norm_adjointChiralCodiffOperator_smul_sub_le hP (M.frame a) (c.potential a) (β a) (σ a) _ x hβ hσ hU hβ01 K1 K2 h1 h2
  have e : p.thickenedAdjointOperator M c (fun a y => β a y • σ a y, γ) a x = P.adjointChiralCodiffOperator (M.frame a) (c.potential a)
      (fun y => β a y • σ a y) x - orthogonalSumMk (p.wordCombination M c γ.1 a x).fst (p.wordCombination M c γ.2 a x).snd := rfl
  rw [e]
  exact h

theorem norm_thickenedAdjointOperator_le {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (p : ThickeningChoice 𝒜 r s V) (σ : 𝒜.LocalFamily (DeformationTargetFiber r s V))
    (γ : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    ‖p.thickenedAdjointOperator M c (σ, γ) a x‖ ≤ ‖M.localDeformationAdjoint c.potential σ a x‖ + ‖p.wordCombination M c γ.1 a x‖ + ‖p.wordCombination M c γ.2 a x‖ := by
  have e : p.thickenedAdjointOperator M c (σ, γ) a x = M.localDeformationAdjoint c.potential σ a x -
      orthogonalSumMk (p.wordCombination M c γ.1 a x).fst (p.wordCombination M c γ.2 a x).snd := rfl
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖orthogonalSumMk (p.wordCombination M c γ.1 a x).fst (p.wordCombination M c γ.2 a x).snd‖ ≤
      ‖(p.wordCombination M c γ.1 a x).fst‖ + ‖(p.wordCombination M c γ.2 a x).snd‖ := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    change ‖(p.wordCombination M c γ.1 a x).fst‖ ^ 2 + ‖(p.wordCombination M c γ.2 a x).snd‖ ^ 2 ≤ _
    nlinarith [norm_nonneg (p.wordCombination M c γ.1 a x).fst, norm_nonneg (p.wordCombination M c γ.2 a x).snd]
  have h2 := WithLp.norm_fst_le _ (p.wordCombination M c γ.1 a x)
  have h3 := WithLp.norm_snd_le _ (p.wordCombination M c γ.2 a x)
  linarith

theorem abs_sub_lt_of_abs_sub_lt_half {a b c L η : ℝ} (h1 : |a - L| < η / 2) (h2 : |L - b| ≤ η / 2) :
    |a + c - (b + c)| ≤ η := by
  have := abs_add_le (a - L) (L - b)
  rw [show a - L + (L - b) = a + c - (b + c) by ring] at this
  linarith

theorem lt_sq_of_le_mul_add_mul_of_le {R n1 n2 ε η K2 GK CR : ℝ} (hR : R ≤ 2 * K2 ^ 2 * n1 + 2 * GK ^ 2 * n2)
    (h1 : n1 ≤ ε) (h2 : n2 ≤ ε) (hCR : CR = 2 * K2 ^ 2 + 2 * GK ^ 2) (hη : 0 < η)
    (hε : ε ≤ η ^ 2 / (2 * CR + 2)) : R < η ^ 2 := by
  have hCR0 : 0 ≤ CR := by rw [hCR]; positivity
  have h3 : R ≤ CR * ε := by
    rw [hCR]; nlinarith [sq_nonneg K2, sq_nonneg GK]
  have h4 : CR * ε ≤ CR * (η ^ 2 / (2 * CR + 2)) := mul_le_mul_of_nonneg_left hε hCR0
  have h5 : CR * (η ^ 2 / (2 * CR + 2)) < η ^ 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg η, mul_pos hη hη]
  linarith
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} [MeasurableSpace X] [BorelSpace X] {B : LiftedPrincipalBundle P 𝒜}

theorem sq_l2Inner_le_mul_l2OneNormSq_of_l2NormSq_le [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (M : CompatibleMetric B) (hκ : B.positiveFieldCocycle.IsOrthogonalCocycle) (R : 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (hR : B.positiveFieldCocycle.IsSmoothSection R) (η : ℝ) (hn : M.l2NormSq R ≤ η ^ 2) (A : Fin 𝒜.numCharts → GaugePotential r s)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hu : B.positiveFieldCocycle.IsSmoothSection u) : M.l2Inner R u ^ 2 ≤ η ^ 2 * M.l2OneNormSq A u := by
  have h1 := sq_l2Inner_le_l2NormSq_mul_l2NormSq M _ hκ R u hR hu
  have h2 := l2NormSq_nonneg M u
  have h3 := l2NormSq_nonneg M (M.localCovariantDeriv A u)
  have h4 : M.l2NormSq u ≤ M.l2OneNormSq A u := by unfold CompatibleMetric.l2OneNormSq; linarith
  calc M.l2Inner R u ^ 2 ≤ M.l2NormSq R * M.l2NormSq u := h1
    _ ≤ η ^ 2 * M.l2OneNormSq A u := mul_le_mul hn h4 h2 (sq_nonneg η)
end

end RootSplicingLimit
end MonopoleEquations
