import MonopoleEquations.LinearizationLimits.SmoothCutoffIntegralBound
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaledBumpFunction
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_sum {ι : Type} (S : Finset ι) {f : ι → 𝒜.LocalFamily ℝ} (hf : ∀ i ∈ S, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous (fun a x => ∑ i ∈ S, f i a x) :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i hi => (hf i hi).1 a b x hx,
   fun a => continuousOn_finset_sum S fun i hi => (hf i hi).2 a⟩

theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous (fun a x => c * f a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

theorem sum_eq_single_of_pairwiseDisjoint {S : Finset X} {h : X → X → ℝ} {Z Vs : X → Set X} (hZ : ∀ p, Z p ⊆ Vs p)
    (hdisj : (↑S : Set X).PairwiseDisjoint Vs) (h0 : ∀ p q, q ∉ Z p → h p q = 0) {p q : X}
    (hp : p ∈ S) (hq : q ∈ Z p) : ∑ p' ∈ S, h p' q = h p q :=
  Finset.sum_eq_single_of_mem p hp fun p' hp' hne => h0 p' q fun hq' =>
    Set.disjoint_left.1 (hdisj hp' hp hne) (hZ p' hq') (hZ p hq)

theorem sum_nonneg_and_le_one_of_pairwiseDisjoint {S : Finset X} {h : X → X → ℝ} {Z Vs : X → Set X} (hZ : ∀ p, Z p ⊆ Vs p)
    (hdisj : (↑S : Set X).PairwiseDisjoint Vs) (h0 : ∀ p q, q ∉ Z p → h p q = 0)
    (h01 : ∀ p q, 0 ≤ h p q ∧ h p q ≤ 1) (q : X) : 0 ≤ ∑ p ∈ S, h p q ∧ ∑ p ∈ S, h p q ≤ 1 := by
  by_cases hq : ∃ p ∈ S, q ∈ Z p
  · obtain ⟨p, hp, hqp⟩ := hq
    rw [sum_eq_single_of_pairwiseDisjoint hZ hdisj h0 hp hqp]; exact h01 p q
  · push_neg at hq
    rw [Finset.sum_eq_zero fun p hp => h0 p q (hq p hp)]; exact ⟨le_rfl, zero_le_one⟩

theorem covariantDeriv_one_sub_sum (e : Frame) {ι : Type} (S : Finset ι) {g : ι → RealFourSpace → ℝ} {x : RealFourSpace}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    covariantDeriv e (0 : Connection ℝ) (fun y => 1 - ∑ i ∈ S, g i y) x = -∑ i ∈ S, covariantDeriv e (0 : Connection ℝ) (g i) x := by
  have hd : HasFDerivAt (fun y => 1 - ∑ i ∈ S, g i y) (0 - ∑ i ∈ S, fderiv ℝ (g i) x) x :=
    (hasFDerivAt_const 1 x).sub (HasFDerivAt.fun_sum fun i _ => (hg i).hasFDerivAt)
  ext j
  rw [covariantDeriv_zero_apply, hd.fderiv]
  simp [covariantDeriv_zero_apply]

theorem norm_covariantDeriv_one_sub_sum_sq_le (e : Frame) {ι : Type} (S : Finset ι) {g : ι → RealFourSpace → ℝ} {x : RealFourSpace}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    ‖covariantDeriv e (0 : Connection ℝ) (fun y => 1 - ∑ i ∈ S, g i y) x‖ ^ 2 ≤
      (S.card : ℝ) * ∑ i ∈ S, ‖covariantDeriv e (0 : Connection ℝ) (g i) x‖ ^ 2 := by
  rw [covariantDeriv_one_sub_sum e S hg, norm_neg]
  calc ‖∑ i ∈ S, covariantDeriv e (0 : Connection ℝ) (g i) x‖ ^ 2 ≤ (∑ i ∈ S, ‖covariantDeriv e (0 : Connection ℝ) (g i) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

end ScaledBumpFunction

theorem pointsHaveZeroCapacity_holds [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] : PointsHaveZeroCapacity := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP S ε hε
  classical
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hG : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  obtain ⟨Vs, hVs, hdisj⟩ := S.finite_toSet.t2_separation
  set n : ℝ := (S.card : ℝ) with hn_def
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set η := ε / (n + 1) ^ 2
  have hη : 0 < η := by positivity
  choose h N Z hsm h01 hNo hpN hN1 hNZ hZO hZ0 hI1 hI2 using
    fun p => ScaledBumpFunction.exists_smooth_cutoff_integral_le M p (hVs p).2 (hVs p).1 hη
  have hsum := ScaledBumpFunction.sum_nonneg_and_le_one_of_pairwiseDisjoint hZO hdisj hZ0 h01
  set β : X → ℝ := fun q => 1 - ∑ p ∈ S, h p q
  have hβs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β := contMDiff_const.sub (contMDiff_finsetSum fun p _ => hsm p)
  refine ⟨β, hβs, fun q => ⟨by linarith [(hsum q).2], by linarith [(hsum q).1]⟩,
    ⟨⋃ p ∈ S, N p, isOpen_biUnion fun p _ => hNo p, fun p hp => mem_biUnion hp (hpN p), ?_⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, hqN⟩ := mem_iUnion₂.1 hq
    show 1 - ∑ p ∈ S, h p q = 0
    rw [ScaledBumpFunction.sum_eq_single_of_pairwiseDisjoint hZO hdisj hZ0 hp (hNZ p hqN), hN1 p q hqN]; ring
  · have hc : ∀ p, 𝒜.IsContinuous (𝒜.localize (h p)) := fun p => hA.continuous_localize (hsm p).continuous
    show M.frameGeometry.integral (fun a x => ‖𝒜.localize (fun q => 1 - β q) a x‖ ^ 2) ≤ ε
    calc M.frameGeometry.integral (fun a x => ‖𝒜.localize (fun q => 1 - β q) a x‖ ^ 2)
        ≤ M.frameGeometry.integral (fun a x => ∑ p ∈ S, 𝒜.localize (h p) a x) := by
          refine hG.integral_mono ?_ (ScaledBumpFunction.isContinuous_sum S fun p _ => hc p) ?_
          · exact hA.continuous_localize (f := fun q => ‖1 - β q‖ ^ 2)
              ((continuous_const.sub hβs.continuous).norm.pow 2)
          · intro a x _
            show ‖1 - β ((𝒜.chart a).symm x)‖ ^ 2 ≤ ∑ p ∈ S, h p ((𝒜.chart a).symm x)
            have := hsum ((𝒜.chart a).symm x)
            simp only [β, sub_sub_cancel, Real.norm_eq_abs, abs_of_nonneg this.1]
            exact pow_le_of_le_one this.1 this.2 two_ne_zero
      _ = ∑ p ∈ S, M.frameGeometry.integral (𝒜.localize (h p)) := hG.integral_finset_sum S fun p _ => hc p
      _ ≤ ∑ _p ∈ S, η := Finset.sum_le_sum fun p _ => hI1 p
      _ = n * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ε := by
          simp only [η]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hε.le (by positivity : (0:ℝ) ≤ n ^ 2 + n + 1)]
  · have hc : ∀ p, 𝒜.IsContinuous (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (h p) a) x‖ ^ 2) :=
      fun p => ScaledBumpFunction.isContinuous_norm_covariantDeriv_sq hA M (hsm p)
    show M.frameGeometry.integral (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ ^ 2) ≤ ε
    calc M.frameGeometry.integral (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ ^ 2)
        ≤ M.frameGeometry.integral (fun a x => n * ∑ p ∈ S, ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (h p) a) x‖ ^ 2) := by
          refine hG.integral_mono (ScaledBumpFunction.isContinuous_norm_covariantDeriv_sq hA M hβs)
            (ScaledBumpFunction.isContinuous_const_mul n (ScaledBumpFunction.isContinuous_sum S fun p _ => hc p)) ?_
          intro a x hx
          have hd : ∀ p, DifferentiableAt ℝ (𝒜.localize (h p) a) x := fun p =>
            ((hA.isSmooth_localize (hsm p) a).contDiffAt ((hA.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
          exact ScaledBumpFunction.norm_covariantDeriv_one_sub_sum_sq_le (M.frame a) S hd
      _ = n * ∑ p ∈ S, M.frameGeometry.integral (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (h p) a) x‖ ^ 2) := by
          rw [hG.integral_const_mul, hG.integral_finset_sum S fun p _ => hc p]
      _ ≤ n * ∑ _p ∈ S, η := by gcongr with p hp; exact hI2 p
      _ = n * (n * η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ε := by
          simp only [η]
          rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hε.le (by positivity : (0:ℝ) ≤ 2 * n + 1)]

instance instFactCutoffOnAtlas [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] : Fact PointsHaveZeroCapacity := ⟨pointsHaveZeroCapacity_holds⟩

end MonopoleEquations
