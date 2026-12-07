import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing

namespace CutoffGradient

theorem exists_abs_deriv_smoothStep_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |deriv smoothStep x| ≤ K := by
  have hcd : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff (n := ⊤)
  have c1 : Continuous (deriv smoothStep) := hcd.continuous_deriv (by simp)
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c1.continuousOn
  have hz : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv smoothStep =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    rcases not_and_or.1 hx with h | h
    · have : ∀ᶠ y in 𝓝 x, y < 0 := eventually_lt_nhds (by linarith)
      have e : smoothStep =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [this] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
      filter_upwards [e.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq]; simp
    · have : ∀ᶠ y in 𝓝 x, 1 < y := eventually_gt_nhds (by linarith)
      have e : smoothStep =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [this] with y hy using Real.smoothTransition.one_of_one_le hy.le
      filter_upwards [e.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq]; simp
  refine ⟨max K1 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have := hK1 x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have h1 := hz x hx
    rw [h1.self_of_nhds]; simp

def UnitValueBoundedDerivAtZero (M : ℝ) (f : RealFourSpace → ℝ) : Prop :=
  ∃ f' : RealFourSpace →L[ℝ] ℝ, HasFDerivAt f f' 0 ∧ ‖f'‖ ≤ M ∧ 0 ≤ f 0 ∧ f 0 ≤ 1

lemma UnitValueBoundedDerivAtZero.mul {M N : ℝ} {f g : RealFourSpace → ℝ} (hf : UnitValueBoundedDerivAtZero M f) (hg : UnitValueBoundedDerivAtZero N g) :
    UnitValueBoundedDerivAtZero (M + N) (fun y => f y * g y) := by
  obtain ⟨f', hf, hfM, hf0, hf1⟩ := hf
  obtain ⟨g', hg, hgN, hg0, hg1⟩ := hg
  refine ⟨f 0 • g' + g 0 • f', hf.mul hg, ?_, mul_nonneg hf0 hg0, mul_le_one₀ hf1 hg0 hg1⟩
  calc ‖f 0 • g' + g 0 • f'‖ ≤ ‖f 0 • g'‖ + ‖g 0 • f'‖ := norm_add_le _ _
    _ = |f 0| * ‖g'‖ + |g 0| * ‖f'‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * N + 1 * M := by
        rw [abs_of_nonneg hf0, abs_of_nonneg hg0]
        exact add_le_add (mul_le_mul hf1 hgN (norm_nonneg _) zero_le_one)
          (mul_le_mul hg1 hfM (norm_nonneg _) zero_le_one)
    _ = M + N := by ring

lemma UnitValueBoundedDerivAtZero.of_eventuallyEq {M : ℝ} {f g : RealFourSpace → ℝ} (hf : UnitValueBoundedDerivAtZero M f) (e : g =ᶠ[𝓝 0] f) : UnitValueBoundedDerivAtZero M g := by
  obtain ⟨f', h, hM, h0, h1⟩ := hf
  refine ⟨f', h.congr_of_eventuallyEq e, hM, ?_, ?_⟩ <;> rw [e.self_of_nhds] <;> assumption

lemma UnitValueBoundedDerivAtZero.mono {M N : ℝ} {f : RealFourSpace → ℝ} (hf : UnitValueBoundedDerivAtZero M f) (h : M ≤ N) : UnitValueBoundedDerivAtZero N f := by
  obtain ⟨f', h1, hM, h0, h2⟩ := hf
  exact ⟨f', h1, hM.trans h, h0, h2⟩

lemma UnitValueBoundedDerivAtZero.ite_one_sub (P : Prop) [Decidable P] {M : ℝ} {f : RealFourSpace → ℝ} (hf : UnitValueBoundedDerivAtZero M f) (hM : 0 ≤ M) :
    UnitValueBoundedDerivAtZero M (fun y => if P then 1 - f y else 1) := by
  by_cases hP : P
  · have e : (fun y => if P then 1 - f y else 1) = fun y => 1 - f y := funext fun y => if_pos hP
    rw [e]
    obtain ⟨f', h, hM', h0, h1⟩ := hf
    refine ⟨-f', h.const_sub 1, by rw [norm_neg]; exact hM', by linarith, by linarith⟩
  · have e : (fun y => if P then 1 - f y else 1) = fun _ => (1 : ℝ) := funext fun y => if_neg hP
    rw [e]
    exact ⟨0, hasFDerivAt_const 1 0, by simpa using hM, zero_le_one, le_rfl⟩

lemma UnitValueBoundedDerivAtZero.smoothStep_comp {K M : ℝ} (hK : ∀ t, |deriv smoothStep t| ≤ K) {h : RealFourSpace → ℝ} {h' : RealFourSpace →L[ℝ] ℝ}
    (hh : HasFDerivAt h h' 0) (hM : ‖h'‖ ≤ M) : UnitValueBoundedDerivAtZero (K * M) (fun y => smoothStep (h y)) := by
  have hd : HasDerivAt smoothStep (deriv smoothStep (h 0)) (h 0) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  refine ⟨deriv smoothStep (h 0) • h', hd.comp_hasFDerivAt (0 : RealFourSpace) hh, ?_,
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hK _) hM (norm_nonneg _) ((abs_nonneg _).trans (hK 0))

theorem eventually_prongCutoff_eq_one (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (cut : TubeModelGeometry.CutoffCoordinateBounds) (x : RealFourSpace) (hx : x ∈ a.innerRegion) :
    ∀ᶠ y in 𝓝 x, a.prongCutoff y = 1 := by
  have hdom := ok.domain_estimate a.collar ok.isAdaptedExtendedCollar
  have hxU : x ∈ BubbleGluing.domainAwayFromTube a.constantData.constants a.collar := hdom.2.1 hx
  have hx0 : x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing := hxU.1
  have hrel := (ok.relative_estimate.2.2 a.collar ok.isAdaptedExtendedCollar).2.2 (9 / 2) (by norm_num) x hx0.1 hx0.2.1
    (fun y hy hr => lt_of_lt_of_le (by norm_num) (hx.2.2.2 y hy hr))
  filter_upwards [hrel] with y hy
  unfold DeformationData.prongCutoff
  split_ifs with h
  · have hs := h.choose_spec
    have h45 : 9 / 2 < evenCoordsNorm h.choose := hy _ hs.1 hs.2
    exact (cut.2.1 (TubeModelGeometry.evenCoordsToComplex h.choose)).2.2.2.2.2.2.2.2.2 (by unfold evenCoordsNorm at h45; linarith)
  · rfl

theorem unitValueBoundedDerivAtZero_geometricCutoff_comp (a : DeformationData) (C₁ K : ℝ) (ok : a.IsAdmissible C₁) (osc : SmallOscillationOnCharts a) (hL : 0 < a.depth)
    (hK0 : 0 ≤ K) (hK : ∀ t, |deriv smoothStep t| ≤ K) (s : ℝ) (x₀ : RealFourSpace) (kv : Prop) (φ : RealFourSpace → RealFourSpace)
    (e' : Frame) (hq : IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) x₀ a.constant a.boundConstant kv φ e') :
    UnitValueBoundedDerivAtZero (K / 10 ^ 6 * (5 + 16 * |a.constantData.kappa|⁻¹)) (fun ξ => a.geometricCutoff s (φ ξ)) := by
  have hball : ball (0 : RealFourSpace) 1 ∈ 𝓝 (0 : RealFourSpace) := ball_mem_nhds 0 one_pos
  have h0b : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  have hosc := osc (DeformationData.widthParameter s) (a.schedule s) x₀ kv φ e' hq
  obtain ⟨-, -, -, -, -, -, -, -, -, hLam, -⟩ := hq
  have hD : ∀ i, HasFDerivAt (a.constantData.logScales (DeformationData.widthParameter s) i ∘ φ) (fderiv ℝ (a.constantData.logScales (DeformationData.widthParameter s) i ∘ φ) 0) 0 ∧
      ‖fderiv ℝ (a.constantData.logScales (DeformationData.widthParameter s) i ∘ φ) 0‖ ≤ 1 / 10 ^ 6 := fun i =>
    ⟨(((hLam i).1.contDiffAt hball).differentiableAt (by simp)).hasFDerivAt, (hLam i).2.2 0 h0b⟩
  have d0 : HasFDerivAt (fun ξ => Real.log (BubblingData.height (φ ξ))) (fderiv ℝ (a.constantData.logScales (DeformationData.widthParameter s) 0 ∘ φ) 0) 0 :=
    (hD 0).1
  have d1 : HasFDerivAt (fun ξ => Real.log (a.lengthOffset + a.constantData.baseDepth (φ ξ)))
    (fderiv ℝ (a.constantData.logScales (DeformationData.widthParameter s) 1 ∘ φ) 0) 0 := (hD 1).1
  have d2 : HasFDerivAt (fun ξ => Real.log (a.constantData.oppositeHeight (DeformationData.widthParameter s) (φ ξ)))
    (fderiv ℝ (a.constantData.logScales (DeformationData.widthParameter s) 2 ∘ φ) 0) 0 := (hD 2).1
  have d3 : HasFDerivAt (fun ξ => Real.log (a.constantData.widthAt (DeformationData.widthParameter s) (φ ξ)))
    (fderiv ℝ (a.constantData.logScales (DeformationData.widthParameter s) 3 ∘ φ) 0) 0 := (hD 3).1
  have b0 := (hD 0).2
  have b1 := (hD 1).2
  have b2 := (hD 2).2
  have b3 := (hD 3).2
  have hk : 0 < a.constantData.kappa := ok.constant_bounds.2.2.2.2.2.2.2.2.1
  have gS : UnitValueBoundedDerivAtZero (K * (1 / 10 ^ 6) + K * (1 / 10 ^ 6) + K * (1 / 10 ^ 6)) (fun ξ => a.seamCutoff (φ ξ)) :=
    ((UnitValueBoundedDerivAtZero.smoothStep_comp hK ((d0.sub_const (3 * Real.log a.depth)).add_const 2) b0).mul
      (UnitValueBoundedDerivAtZero.smoothStep_comp hK (d0.const_sub (7 / 2 * Real.log a.depth + 2)) (by rw [norm_neg]; exact b0))).mul
      (UnitValueBoundedDerivAtZero.smoothStep_comp hK (d1.const_sub (Real.log a.depthThreshold + 2)) (by rw [norm_neg]; exact b1))
  obtain ⟨-, p1, p2, p3, p4, p5⟩ := hosc 0 h0b
  have hbe : 0 ≤ a.constantData.baseDepth (φ 0) := (ok.lowest_order_estimate.2.2.2 _ p5).2.1
  have hah' : a.constantData.oppositeHeight (DeformationData.widthParameter s) (φ 0) = a.constantData.widthAt (DeformationData.widthParameter s) (φ 0) - a.constantData.baseDepth (φ 0) - BubblingData.height (φ 0) := rfl
  have hle : BubblingData.height (φ 0) ≤ a.constantData.widthAt (DeformationData.widthParameter s) (φ 0) := by linarith
  have hle2 : a.constantData.oppositeHeight (DeformationData.widthParameter s) (φ 0) ≤ a.constantData.widthAt (DeformationData.widthParameter s) (φ 0) := by linarith
  have hcoef : 0 ≤ 4 * |a.constantData.kappa|⁻¹ * (2 / 10 ^ 6) := by positivity
  have expb : ∀ (u v : ℝ) (D D' : RealFourSpace →L[ℝ] ℝ), 0 < u → u ≤ v → ‖D‖ ≤ 1 / 10 ^ 6 → ‖D'‖ ≤ 1 / 10 ^ 6 →
      ‖(4 / a.constantData.kappa) • (Real.exp (Real.log u - Real.log v) • (D - D'))‖ ≤ 4 * |a.constantData.kappa|⁻¹ * (2 / 10 ^ 6) := by
    intro u v D D' hu huv hD hD'
    have he : Real.exp (Real.log u - Real.log v) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [Real.log_le_log hu huv])
    have hn : ‖D - D'‖ ≤ 2 / 10 ^ 6 := (norm_sub_le _ _).trans (by linarith)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc Real.exp (Real.log u - Real.log v) * ‖D - D'‖ ≤ 1 * (2 / 10 ^ 6) :=
          mul_le_mul he hn (norm_nonneg _) zero_le_one
      _ = 2 / 10 ^ 6 := one_mul _
  have gK0 := (((UnitValueBoundedDerivAtZero.smoothStep_comp hK ((d1.sub_const (Real.log (a.constantData.kappa * √a.depth))).add_const 3) b1).mul
      (UnitValueBoundedDerivAtZero.smoothStep_comp (M := 1 / 10 ^ 6) hK ((d1.const_sub (Real.log (a.constantData.kappa * a.depth))).add_const 3)
        (by rw [norm_neg]; exact b1))).mul
      (UnitValueBoundedDerivAtZero.smoothStep_comp hK (((d0.sub d3).exp.const_mul (4 / a.constantData.kappa)).sub_const 2)
        (expb _ _ _ _ p1 hle b0 b3))).mul
      (UnitValueBoundedDerivAtZero.smoothStep_comp hK (((d2.sub d3).exp.const_mul (4 / a.constantData.kappa)).sub_const 2)
        (expb _ _ _ _ p3 hle2 b2 b3))
  have eK : (fun ξ => a.dislocationCutoff (DeformationData.widthParameter s) (φ ξ)) =ᶠ[𝓝 0] fun ξ =>
      smoothStep (Real.log (a.lengthOffset + a.constantData.baseDepth (φ ξ)) - Real.log (a.constantData.kappa * √a.depth) + 3) *
      smoothStep (Real.log (a.constantData.kappa * a.depth) - Real.log (a.lengthOffset + a.constantData.baseDepth (φ ξ)) + 3) *
      smoothStep (4 / a.constantData.kappa * Real.exp (Real.log (BubblingData.height (φ ξ)) - Real.log (a.constantData.widthAt (DeformationData.widthParameter s) (φ ξ))) - 2) *
      smoothStep (4 / a.constantData.kappa * Real.exp (Real.log (a.constantData.oppositeHeight (DeformationData.widthParameter s) (φ ξ)) -
        Real.log (a.constantData.widthAt (DeformationData.widthParameter s) (φ ξ))) - 2) := by
    filter_upwards [hball] with ξ hξ
    obtain ⟨-, q1, q2, q3, q4, -⟩ := hosc ξ hξ
    have hs : 0 < a.constantData.kappa * √a.depth := mul_pos hk (Real.sqrt_pos.2 hL)
    have hkL : 0 < a.constantData.kappa * a.depth := mul_pos hk hL
    have e4 : ∀ q : ℝ, 4 * q / a.constantData.kappa = 4 / a.constantData.kappa * q := fun q => by ring
    simp only [DeformationData.dislocationCutoff]
    rw [Real.log_div q2.ne' hs.ne', Real.log_div hkL.ne' q2.ne', Real.exp_sub, Real.exp_sub,
      Real.exp_log q1, Real.exp_log q4, Real.exp_log q3, e4, e4]
  have gK := gK0.of_eventuallyEq eK
  have hKd : 0 ≤ K * (1 / 10 ^ 6) := mul_nonneg hK0 (by norm_num)
  have hKm : 0 ≤ K * (4 * |a.constantData.kappa|⁻¹ * (2 / 10 ^ 6)) := mul_nonneg hK0 hcoef
  have gZ := (UnitValueBoundedDerivAtZero.ite_one_sub (s ≤ 1 / 6) gS (by linarith)).mul (UnitValueBoundedDerivAtZero.ite_one_sub (s ≤ 4 / 6) gK (by linarith))
  exact gZ.mono (le_of_eq (by ring))

theorem norm_fderiv_cutoff_comp_le (a : DeformationData) (C₁ K : ℝ) (ok : a.IsAdmissible C₁) (osc : SmallOscillationOnCharts a) (cut : TubeModelGeometry.CutoffCoordinateBounds) (hL : 0 < a.depth)
    (hK0 : 0 ≤ K) (hK : ∀ t, |deriv smoothStep t| ≤ K) (s : ℝ) (x : RealFourSpace) (φ φ' : RealFourSpace → RealFourSpace)
    (hg : IsSmoothLiftedChart a s x φ φ') : ‖fderiv ℝ (a.cutoff s ∘ φ') 0‖ ≤ 1 + K * (5 + 16 * |a.constantData.kappa|⁻¹) := by
  obtain ⟨hx, ⟨kv, e', hq⟩, h0, hc, -, hth⟩ := hg
  have hG := unitValueBoundedDerivAtZero_geometricCutoff_comp a C₁ K ok osc hL hK0 hK s (a.pathGeometricChart s x) kv φ e' hq
  have hT := eventually_prongCutoff_eq_one a C₁ ok cut x hx
  have hball : ball (0 : RealFourSpace) 1 ∈ 𝓝 (0 : RealFourSpace) := ball_mem_nhds 0 one_pos
  have hcont : ContinuousAt φ' 0 := hc.continuousOn.continuousAt hball
  have hT' : ∀ᶠ y in 𝓝 (φ' 0), a.prongCutoff y = 1 := by rw [h0]; exact hT
  have e : (a.cutoff s ∘ φ') =ᶠ[𝓝 0] fun ξ => a.geometricCutoff s (φ ξ) := by
    filter_upwards [hcont.eventually hT', hball] with ξ h1 h2
    show a.prongCutoff (φ' ξ) * a.geometricCutoff s (a.pathGeometricChart s (φ' ξ)) = a.geometricCutoff s (φ ξ)
    rw [h1, one_mul, hth ξ h2]
  obtain ⟨f', hf, hM, -, -⟩ := hG.of_eventuallyEq e
  rw [hf.fderiv]
  have hX : 0 ≤ K * (5 + 16 * |a.constantData.kappa|⁻¹) := mul_nonneg hK0 (by positivity)
  nlinarith

end CutoffGradient

open CutoffGradient in
theorem cutoffGradientBounded_of_smallOscillation [Fact SmallOscillationOnChartsHolds] [Fact TubeModelGeometry.CutoffCoordinateBounds] : CutoffGradientBounded := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_deriv_smoothStep_le
  intro c κ CB Ks C C₁
  obtain ⟨A, _, h1⟩ := (Fact.out : SmallOscillationOnChartsHolds) c κ CB Ks C C₁
  have hX : 0 ≤ K * (5 + 16 * |κ|⁻¹) := mul_nonneg hK0 (by positivity)
  refine ⟨1 + K * (5 + 16 * |κ|⁻¹), by linarith, fun R C₀ η θ => ?_⟩
  filter_upwards [h1 R C₀ η θ] with R₁ g
  filter_upwards [g, eventually_gt_atTop 0] with L k hL a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  have osc := k a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  subst e2 e11
  exact norm_fderiv_cutoff_comp_le a C₁ K ok osc Fact.out hL hK0 hK

instance instFactCoordGradientBoundHolds [Fact SmallOscillationOnChartsHolds] [Fact TubeModelGeometry.CutoffCoordinateBounds] : Fact CutoffGradientBounded :=
  ⟨cutoffGradientBounded_of_smallOscillation⟩

end MonopoleEquations.BubbleGluing
