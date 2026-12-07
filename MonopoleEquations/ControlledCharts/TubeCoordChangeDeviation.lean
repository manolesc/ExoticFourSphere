import MonopoleEquations.ControlledCharts.PolynomialExponentialBounds
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma eventually_parameters_of_eventually {P : Parameters → Prop} (h : ∀ᶠ k in smallRadiusThenLargeLength, P k) : ∀ᶠ c in constantChoiceFilter, P c.parameters := by
  rw [eventually_constantChoiceFilter_iff]
  filter_upwards [h] with k hk
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hk

lemma eventually_mem_Ioo_zero_one : ∀ᶠ k in smallRadiusThenLargeLength, 0 < k.cutoffRadius ∧ k.cutoffRadius < 1 := by
  unfold smallRadiusThenLargeLength
  rw [Filter.eventually_bind]
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with c hc
  rw [eventually_map]
  exact Eventually.of_forall fun _ => hc

lemma isSmoothNear_of_isSmoothNear_uncurry {F : ℝ → ComplexTwoSpace → ℝ} {t : ℝ} {u : ComplexTwoSpace} (h : IsSmoothNear (fun z : ℝ × ComplexTwoSpace => F z.1 z.2) (t, u)) :
    IsSmoothNear (F t) u := by
  have hc : Tendsto (fun v : ComplexTwoSpace => (t, v)) (𝓝 u) (𝓝 (t, u)) :=
    ((continuous_const.prodMk continuous_id).tendsto u)
  filter_upwards [hc.eventually h] with v hv
  exact hv.comp v (contDiffAt_const.prodMk contDiffAt_id)

lemma isSmoothNear_tubeCoordChangeDeviation_zero (k : Parameters) (hT : TubeCoordChangeRegularOnDivisor k) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) : IsSmoothNear (tubeCoordChangeDeviation k) (0, w) := by
  have hall : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), ∀ D : TubeFace, ContDiffAt ℝ ∞ (tubeCoordChangeFactor k D) y ∧ ContDiffAt ℝ ∞ (tubeCoordChangeSnd k D) y ∧
      tubeCoordChangeFactor k D y ∈ Complex.slitPlane := by
    rw [eventually_all]
    intro D
    obtain ⟨hM, hW, hM1, -⟩ := hT D w h0 h1
    have hs : ∀ᶠ y in 𝓝 ((0, w) : ComplexTwoSpace), tubeCoordChangeFactor k D y ∈ Complex.slitPlane :=
      hM.self_of_nhds.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by rw [hM1]; simp))
    filter_upwards [hM, hW, hs] with y a b c using ⟨a, b, c⟩
  filter_upwards [hall] with y hy
  apply contDiffAt_pi.2
  intro D
  obtain ⟨hM, hW, hs⟩ := hy D
  exact (((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp y hM).prodMk (hW.sub contDiffAt_snd)

lemma tubeCoordChangeDeviation_zero_of_ne_zero_of_ne_one (k : Parameters) (hT : TubeCoordChangeRegularOnDivisor k) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) : tubeCoordChangeDeviation k (0, w) = 0 := by
  funext D
  obtain ⟨-, -, hM1, hW1, -⟩ := hT D w h0 h1
  simp [tubeCoordChangeDeviation, hM1, hW1]

lemma mul_derivBound_le_mul_exp_neg_quarter (CN CI ML CE K2' a α x A q : ℝ) (hCN : 0 ≤ CN) (hCI : 0 ≤ CI) (hCE : 0 ≤ CE)
    (hK2 : 0 ≤ K2') (ha : 0 ≤ a) (hα0 : 0 ≤ α) (hαa : α ≤ a) (hx0 : 0 ≤ x)
    (hx : x ≤ Real.exp (A / 2) * Real.exp (-(49 / 100 * a))) (hq0 : 0 ≤ q) (hq : q ≤ ML) :
    CN * (CI * (q * (CE * ((1 + α) ^ 20 * x)))) * (12 ! * smoothStepDerivBound * (a * K2' + 1) ^ 12) ≤
      (CN * CI * ML * CE * 12 ! * smoothStepDerivBound * (K2' + 1) ^ 12 * Real.exp (A / 2) * polyExpBoundConstant) * Real.exp (-(a / 4)) := by
  have hKs := norm_iteratedFDeriv_smoothStep_le.1
  have h1 : (1 + α) ^ 20 ≤ (1 + a) ^ 20 := by gcongr
  have h3 : (a * K2' + 1) ^ 12 ≤ (K2' + 1) ^ 12 * (1 + a) ^ 12 := by
    rw [← mul_pow]; gcongr; nlinarith
  have hML : 0 ≤ ML := hq0.trans hq
  have h5 : (1 + a) ^ 32 * x ≤ Real.exp (A / 2) * (polyExpBoundConstant * Real.exp (-(a / 4))) := by
    calc (1 + a) ^ 32 * x ≤ (1 + a) ^ 32 * (Real.exp (A / 2) * Real.exp (-(49 / 100 * a))) := by gcongr
      _ = Real.exp (A / 2) * ((1 + a) ^ 32 * Real.exp (-(49 / 100 * a))) := by ring
      _ ≤ Real.exp (A / 2) * (polyExpBoundConstant * Real.exp (-(a / 4))) :=
          mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_le a ha) (Real.exp_pos _).le
  calc CN * (CI * (q * (CE * ((1 + α) ^ 20 * x)))) * (12 ! * smoothStepDerivBound * (a * K2' + 1) ^ 12)
      ≤ CN * (CI * (ML * (CE * ((1 + a) ^ 20 * x)))) * (12 ! * smoothStepDerivBound * ((K2' + 1) ^ 12 * (1 + a) ^ 12)) := by
        gcongr
    _ = (CN * CI * ML * CE * 12 ! * smoothStepDerivBound * (K2' + 1) ^ 12) * ((1 + a) ^ 32 * x) := by ring
    _ ≤ (CN * CI * ML * CE * 12 ! * smoothStepDerivBound * (K2' + 1) ^ 12) * (Real.exp (A / 2) * (polyExpBoundConstant * Real.exp (-(a / 4)))) := by
        gcongr
    _ = _ := by ring

end MonopoleEquations.TubeChartEstimates
