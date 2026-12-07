import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.LinearizationLimits.LFourElementaryInequalities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace LFourCovariantDerivBound
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} {Γ : Fin 𝒜.numCharts → Connection W} {u : 𝒜.LocalFamily W} {K : ℝ}

theorem integral_norm_covariantDeriv_pow_four_le [Fact IntegrationByPartsIdentities] [Fact ScalarIdentities] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]
    (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ) (hu : κ.IsSmoothSection u) (hb : 𝒜.IsNormBoundedBy u K) :
    G.integral (fun a x => ‖covariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 4) ≤
      128 * K ^ 2 * G.integral (fun a x => ‖iteratedCovariantDerivTwo (G.frame a) (Γ a) (u a) x‖ ^ 2) +
        2 * K ^ 2 * G.integral (fun a x => ‖divCovariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 2) := by
  have mA := Fact.out (p := IntegralPropertiesHold) G
  have c0 := Fact.out (p := HasSmoothSectionCalculus) G κ κ
  have c1 := Fact.out (p := HasSmoothSectionCalculus) G (κ.cotangentTensor G) κ
  have c2 := Fact.out (p := HasSmoothSectionCalculus) G ((κ.cotangentTensor G).cotangentTensor G) κ
  have n0 := (Fact.out (p := HasMetricConnectionCalculus) G).2.2 κ Γ κ Γ hκ hΓ
  have sc := (Fact.out : ScalarIdentities)
  have horth₁ := c0.cotangentTensor_isOrthogonalCocycle hκ
  have horth₂ := c1.cotangentTensor_isOrthogonalCocycle horth₁
  have hw := n0.isSmoothSection_covariantDeriv hu
  have hn := c1.isSmooth_norm_sq horth₁ hw
  have hs := c1.isSmoothSection_smul hn.2.1.1 hn.2.2 hw
  have hI := (Fact.out (p := IntegrationByPartsIdentities) G κ Γ hκ hΓ).1 u _ hu hs
  have hd := (c0.isSmooth_inner hκ hu (n0.isSmoothSection_divergence hs)).1
  have h4 := isContinuous_pow 4 hn.1
  have hh := (c2.isSmooth_norm_sq horth₂ (n0.isSmoothSection_secondCovariantDeriv hu)).2.1
  have hL := (c0.isSmooth_norm_sq hκ (n0.isSmoothSection_traceSecondCovariantDeriv hu)).2.1
  have e1 : G.integral (fun a x => ‖covariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 4) = G.integral (fun a x =>
      ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, ‖covariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 2 • covariantDeriv (G.frame a) (Γ a) (u a) x⟫) :=
    mA.integral_congr fun a x _ => by
      simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hm := mA.integral_mono (isContinuous_const_mul (-1) hd)
    (isContinuous_add (isContinuous_const_mul (1 / 2) h4) (isContinuous_add (isContinuous_const_mul (64 * K ^ 2) hh) (isContinuous_const_mul (K ^ 2) hL))) (fun a x hx => by
      have ho := (G.frame_isSmoothOn a).isOpen.mem_nhds hx
      have d1 := ((hw.1 a).contDiffAt ho).differentiableAt (by simp)
      have d2 := ((hn.2.2 a).contDiffAt ho).differentiableAt (by simp)
      rw [sc.divergence_smul d2 d1, neg_one_mul]
      have k := sc.norm_covariantDeriv_normSq_le (e := G.frame a) (n0.cotangentTensor_isMetricConnection.isMetricOn a) x hx d1
      have := neg_inner_sum_smul_add_le (L := divCovariantDeriv (G.frame a) (Γ a) (u a) x) (hb a x hx) (norm_nonneg _) k
      simpa [covariantDerivAlong, iteratedCovariantDerivTwo, divCovariantDeriv] using this)
  rw [mA.integral_add (isContinuous_const_mul _ h4) (isContinuous_add (isContinuous_const_mul _ hh) (isContinuous_const_mul _ hL)), mA.integral_add (isContinuous_const_mul _ hh) (isContinuous_const_mul _ hL),
    mA.integral_const_mul, mA.integral_const_mul, mA.integral_const_mul, mA.integral_const_mul] at hm
  linarith

theorem integral_norm_secondCovariantDeriv_sq_le [Fact IntegrationByPartsIdentities] [Fact ScalarIdentities] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]
    (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ) (hu : κ.IsSmoothSection u) (hb : 𝒜.IsNormBoundedBy u K) {ρ : 𝒜.LocalFamily ℝ}
    (hρ : 𝒜.IsContinuous ρ)
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, ‖curvature (G.frame a) (Γ a) x i j‖ ≤ ρ a x ∧ |(G.frame a).contractedCurvature x i j| ≤ ρ a x)
    {N : ℝ} (hN : 0 < N) :
    3 / 4 * G.integral (fun a x => ‖iteratedCovariantDerivTwo (G.frame a) (Γ a) (u a) x‖ ^ 2) ≤
      N⁻¹ * G.integral (fun a x => ‖covariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 4) +
        (G.integral (fun a x => ‖divCovariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 2) +
          (256 * N + 16 * K ^ 2) * G.integral (fun a x => ρ a x ^ 2)) := by
  have mA := Fact.out (p := IntegralPropertiesHold) G
  have c0 := Fact.out (p := HasSmoothSectionCalculus) G κ κ
  have c1 := Fact.out (p := HasSmoothSectionCalculus) G (κ.cotangentTensor G) κ
  have c2 := Fact.out (p := HasSmoothSectionCalculus) G ((κ.cotangentTensor G).cotangentTensor G) κ
  have n0 := (Fact.out (p := HasMetricConnectionCalculus) G).2.2 κ Γ κ Γ hκ hΓ
  have sc := (Fact.out : ScalarIdentities)
  have horth₁ := c0.cotangentTensor_isOrthogonalCocycle hκ
  have horth₂ := c1.cotangentTensor_isOrthogonalCocycle horth₁
  have n1 := (Fact.out (p := HasMetricConnectionCalculus) G).2.2 (κ.cotangentTensor G) _ κ Γ horth₁ n0.cotangentTensor_isMetricConnection
  have hw := n0.isSmoothSection_covariantDeriv hu
  have hR := n0.isSmoothSection_curvature hu
  have i0 := Fact.out (p := IntegrationByPartsIdentities) G κ Γ hκ hΓ
  have i1 := Fact.out (p := IntegrationByPartsIdentities) G (κ.cotangentTensor G) _ horth₁ n0.cotangentTensor_isMetricConnection
  have I1 := i1.2.1 _ _ hw hw
  have I2 := i0.1 _ _ (n0.isSmoothSection_traceSecondCovariantDeriv hu) hw
  have I3 := i1.1 _ _ hw hR
  have f1 := (c1.isSmooth_inner horth₁ (n1.isSmoothSection_traceSecondCovariantDeriv hw) hw).1
  have f2 := (c1.isSmooth_inner horth₁ (n0.isSmoothSection_covariantDeriv (n0.isSmoothSection_traceSecondCovariantDeriv hu)) hw).1
  have f3 := (c1.isSmooth_inner horth₁ hw (n1.isSmoothSection_divergence hR)).1
  have f4 := (c2.isSmooth_inner horth₂ (n1.isSmoothSection_covariantDeriv hw) hR).1
  have h4 := isContinuous_pow 4 (c1.isSmooth_norm_sq horth₁ hw).1
  have hh := (c2.isSmooth_norm_sq horth₂ (n0.isSmoothSection_secondCovariantDeriv hu)).2.1
  have hr := isContinuous_pow 2 hρ
  have hm := mA.integral_mono (isContinuous_sub f4 (isContinuous_sub (isContinuous_sub f1 f2) f3))
    (isContinuous_add (isContinuous_const_mul N⁻¹ h4) (isContinuous_add (isContinuous_const_mul (1 / 4) hh) (isContinuous_const_mul (256 * N + 16 * K ^ 2) hr)))
    (fun a x hx => by
      have a1 := neg_inner_sub_sub_le_of_eq_add_sum (hc a x hx) (w := covariantDeriv (G.frame a) (Γ a) (u a) x)
        (g := covariantDeriv (G.frame a) (Γ a) (divCovariantDeriv (G.frame a) (Γ a) (u a)) x)
        (sc.traceSecondCovariantDeriv_eq_divergence (G.frame_isSmoothOn a) (hΓ.isMetricOn a).contDiffOn (hu.1 a) x hx)
      have a2 := norm_toLp_apply_sq_le_sixteen_mul (fun i j => (hc a x hx i j).1) (hb a x hx)
      have a3 := inner_le_quarter_norm_sq_add_norm_sq (iteratedCovariantDerivTwo (G.frame a) (Γ a) (u a) x) (WithLp.toLp 2 fun i => WithLp.toLp 2
        fun j => curvature (G.frame a) (Γ a) x i j (u a x) : CotangentTensor (CotangentTensor W))
      have a4 := thirtyTwo_mul_le_inv_mul_sq_add hN (ρ a x) (‖covariantDeriv (G.frame a) (Γ a) (u a) x‖ ^ 2)
      rw [real_inner_comm (covariantDeriv (G.frame a) (Γ a) (u a) x) (divergence _ _ _ _)] at a1
      rw [← pow_mul] at a4
      simp only [iteratedCovariantDerivTwo] at a3 ⊢
      linarith)
  rw [mA.integral_add (isContinuous_const_mul _ h4) (isContinuous_add (isContinuous_const_mul _ hh) (isContinuous_const_mul _ hr)), mA.integral_add (isContinuous_const_mul _ hh) (isContinuous_const_mul _ hr),
    mA.integral_const_mul, mA.integral_const_mul, mA.integral_const_mul, mA.integral_sub f4 (isContinuous_sub (isContinuous_sub f1 f2) f3),
    mA.integral_sub (isContinuous_sub f1 f2) f3, mA.integral_sub f1 f2, I1, I2, I3] at hm
  simp only [real_inner_self_eq_norm_sq, iteratedCovariantDerivTwo, divCovariantDeriv] at hm ⊢
  linarith
end LFourCovariantDerivBound
open LFourCovariantDerivBound

theorem l4GradientBoundOfBoundedSection [Fact IntegrationByPartsIdentities] [Fact ScalarIdentities] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] :
    L4GradientBoundOfBoundedSection := by
  intro K
  refine ⟨512 * (K ^ 2 + 1) * (K + (256 * (512 * (K ^ 2 + 1)) + 16 * K ^ 2) * K) / 2 + 3 * K ^ 3, ?_⟩
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M _ W _ _ _ κ Γ ρ hκ hΓ hρ h2 hc u hu hb hl
  have mA := Fact.out (p := IntegralPropertiesHold) M.frameGeometry
  have hN : (0 : ℝ) < 512 * (K ^ 2 + 1) := by positivity
  have A := integral_norm_covariantDeriv_pow_four_le M.frameGeometry hκ hΓ hu hb
  have B := integral_norm_secondCovariantDeriv_sq_le M.frameGeometry hκ hΓ hu hb hρ hc hN
  have h2' : M.frameGeometry.integral (fun a x => ρ a x ^ 2) ≤ K := by
    simpa [CompatibleMetric.l2NormSq] using h2
  have hl' : M.frameGeometry.integral (fun a x => ‖divCovariantDeriv (M.frameGeometry.frame a) (Γ a) (u a) x‖ ^ 2) ≤ K := hl
  refine le_of_le_mul_add_of_le_inv_mul_add rfl (X := M.frameGeometry.integral (fun a x => ‖iteratedCovariantDerivTwo (M.frameGeometry.frame a) (Γ a) (u a) x‖ ^ 2))
    (mA.integral_nonneg fun _ _ _ => sq_nonneg _) (A.trans ?_) (B.trans ?_)
  · nlinarith [mul_le_mul_of_nonneg_left hl' (sq_nonneg K)]
  · have := mul_le_mul_of_nonneg_left h2'
      (show 0 ≤ 256 * (512 * (K ^ 2 + 1)) + 16 * K ^ 2 by positivity)
    exact add_le_add le_rfl (add_le_add hl' this)

instance instFactL4GradientBoundOfBoundedSection
    [Fact IntegrationByPartsIdentities] [Fact ScalarIdentities] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] : Fact L4GradientBoundOfBoundedSection :=
  ⟨l4GradientBoundOfBoundedSection⟩
end MonopoleEquations
