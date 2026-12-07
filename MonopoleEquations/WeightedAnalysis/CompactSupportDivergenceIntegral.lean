import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneDivergence

theorem le_abs_add_one_mul_of_sq_le_mul_sq {t K q : ℝ} (hq : 0 ≤ q) (h : t ^ 2 ≤ K * q ^ 2) :
    t ≤ (|K| + 1) * q := by
  by_contra hc
  rw [not_le] at hc
  have h1 : 0 ≤ (|K| + 1) * q := by positivity
  have h2 : ((|K| + 1) * q) ^ 2 < t ^ 2 := by nlinarith
  have h3 : K * q ^ 2 ≤ |K| * q ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg q)
  nlinarith [sq_nonneg q, abs_nonneg K, sq_nonneg (|K| * q)]

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem sq_lengthScale_mul_norm_fderiv_le_scaledJetNormSq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    (lengthScale z * ‖fderiv ℝ f z‖) ^ 2 ≤ scaledJetNormSq 1 f z := by
  unfold scaledJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, norm_iteratedFDeriv_one]
  nlinarith [sq_nonneg (lengthScale z ^ 0 * ‖iteratedFDeriv ℝ 0 f z‖)]

theorem rpow_two_mul_neg_four_eq_sq {r : ℝ} (hr : 0 ≤ r) : r ^ (2 * (-4 : ℝ)) = (r ^ (-4 : ℝ)) ^ 2 := by
  rw [show 2 * (-4 : ℝ) = (-4) * 2 by norm_num, Real.rpow_mul hr]
  norm_cast

theorem bounds_of_isRapidlyDecaying_lengthScale_mul [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] (g : ℂ → ℝ)
    (hG : IsRapidlyDecaying fun z => lengthScale z * g z) : ContDiffOn ℝ ∞ g originComplement ∧ ∃ K, 0 ≤ K ∧ ∀ z ∈ originComplement,
      ‖fderiv ℝ g z‖ ≤ K * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) ∧ |g z| ≤ K * (slowWeight z ^ (-4 : ℝ) / lengthScale z) := by
  obtain ⟨-, -, hgeo3, -, -, hell, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨-, -, -, hinv, -⟩ := (Fact.out : WeightClassProperties)
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  obtain ⟨-, -, -, -, -, -, hw⟩ := (Fact.out : ScaledJetCalculus) ℝ ℝ ℝ 1
  have geq : g = fun z => (lengthScale z)⁻¹ • (lengthScale z * g z) := by
    funext z; rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (lengthScale_pos z).ne', one_mul]
  have hsm : ContDiffOn ℝ ∞ g originComplement := by
    rw [geq]
    exact (hell.contDiffOn.inv fun z _ => (lengthScale_pos z).ne').smul (hG (-4)).contDiffOn
  refine ⟨hsm, ?_⟩
  obtain ⟨-, ⟨CG, hCG⟩, -⟩ := h4 (-4) _ (hG (-4))
  obtain ⟨CB, hCB⟩ := (hG (-4)).scaledJetNormSq_le 1
  obtain ⟨Cw, hCw⟩ := hw _ (hinv _ hell)
  refine ⟨max (abs (|Cw| * |CB|) + 1) |CG|, le_max_of_le_right (abs_nonneg _), fun z hz => ⟨?_, ?_⟩⟩
  · have hl := lengthScale_pos z
    have hq : 0 ≤ slowWeight z ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith [(hgeo3 z).2.2.1]) _
    have e1 := (hCw _ (hG (-4)).contDiffOn z hz).1
    rw [← geq] at e1
    have e2 := sq_lengthScale_mul_norm_fderiv_le_scaledJetNormSq g z
    have e3 := hCB z hz
    rw [rpow_two_mul_neg_four_eq_sq (by linarith [(hgeo3 z).2.2.1])] at e3
    have hjl0 : 0 ≤ scaledJetNormSq 1 (fun z => lengthScale z * g z) z := by
      unfold scaledJetNormSq; positivity
    have e4 : (lengthScale z * (lengthScale z * ‖fderiv ℝ g z‖)) ^ 2 ≤ (|Cw| * |CB|) * (slowWeight z ^ (-4 : ℝ)) ^ 2 := by
      have : (lengthScale z)⁻¹ ^ 2 * lengthScale z ^ 2 = 1 := by field_simp
      have e5 : lengthScale z ^ 2 * scaledJetNormSq 1 g z ≤ Cw * scaledJetNormSq 1 (fun z => lengthScale z * g z) z := by
        calc lengthScale z ^ 2 * scaledJetNormSq 1 g z ≤ lengthScale z ^ 2 * (Cw * (lengthScale z)⁻¹ ^ 2 * scaledJetNormSq 1 (fun z => lengthScale z * g z) z) :=
              mul_le_mul_of_nonneg_left e1 (by positivity)
          _ = Cw * scaledJetNormSq 1 (fun z => lengthScale z * g z) z := by field_simp
      have e6 : Cw * scaledJetNormSq 1 (fun z => lengthScale z * g z) z ≤ |Cw| * |CB| * (slowWeight z ^ (-4 : ℝ)) ^ 2 := by
        have a1 : Cw * scaledJetNormSq 1 (fun z => lengthScale z * g z) z ≤ |Cw| * scaledJetNormSq 1 (fun z => lengthScale z * g z) z :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hjl0
        have a2 : CB * (slowWeight z ^ (-4 : ℝ)) ^ 2 ≤ |CB| * (slowWeight z ^ (-4 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        have a3 := mul_le_mul_of_nonneg_left (e3.trans a2) (abs_nonneg Cw)
        linarith [a3, a1]
      calc (lengthScale z * (lengthScale z * ‖fderiv ℝ g z‖)) ^ 2 = lengthScale z ^ 2 * (lengthScale z * ‖fderiv ℝ g z‖) ^ 2 := by ring
        _ ≤ lengthScale z ^ 2 * scaledJetNormSq 1 g z := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ ≤ _ := e5.trans e6
    have e7 := le_abs_add_one_mul_of_sq_le_mul_sq hq e4
    calc ‖fderiv ℝ g z‖ ≤ (abs (|Cw| * |CB|) + 1) * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have : ‖fderiv ℝ g z‖ * lengthScale z ^ 2 = lengthScale z * (lengthScale z * ‖fderiv ℝ g z‖) := by ring
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hl := lengthScale_pos z
    have hq : 0 ≤ slowWeight z ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith [(hgeo3 z).2.2.1]) _
    have e1 := hCG z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl] at e1
    calc |g z| ≤ |CG| * (slowWeight z ^ (-4 : ℝ) / lengthScale z) := by
          rw [mul_div_assoc', le_div_iff₀ hl]
          nlinarith [le_abs_self CG]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem norm_fderiv_cutoff_le [Fact ScaledJetCalculus] [Fact CutoffProperties] : ∃ K, 0 ≤ K ∧ ∀ n, ∀ z ∈ originComplement,
    ‖fderiv ℝ (exhaustionCutoff n) z‖ ≤ K / lengthScale z := by
  obtain ⟨-, hc2, -⟩ := (Fact.out : CutoffProperties)
  obtain ⟨C, hC⟩ := hc2 1
  refine ⟨|C| + 1, by positivity, fun n z hz => ?_⟩
  have hl := lengthScale_pos z
  have e := (sq_lengthScale_mul_norm_fderiv_le_scaledJetNormSq (exhaustionCutoff n) z).trans (hC n z hz).1
  have e2 := le_abs_add_one_mul_of_sq_le_mul_sq (t := lengthScale z * ‖fderiv ℝ (exhaustionCutoff n) z‖) (K := C) zero_le_one (by simpa using e)
  rw [le_div_iff₀ hl]
  linarith

theorem integral_fderiv_apply_eq_zero_of_hasCompactSupport (H : ℂ → ℝ) (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (v : ℂ) :
    ∫ z, fderiv ℝ H z v = 0 := by
  have hd : Differentiable ℝ H := hH.differentiable (by simp)
  have h1 : Continuous fun z => fderiv ℝ H z v :=
    ((hH.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h2 : HasCompactSupport fun z => fderiv ℝ H z v := (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ : ℂ => (1 : ℝ))
    (g := H) (v := v) (by simp) (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using hH.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using this

theorem ae_mem_puncturedPlane : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ originComplement := by
  filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
  exact hz

theorem integrable_and_integral_fderiv_apply_eq_zero [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties]
    (g : ℂ → ℝ) (v : ℂ) (hG : IsRapidlyDecaying fun z => lengthScale z * g z) :
    Integrable (fun z => fderiv ℝ g z v) ∧ ∫ z, fderiv ℝ g z v = 0 := by
  obtain ⟨-, -, hgeo3, -, -, -, hrho, -, -, -, hint, -⟩ := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨hc1, -, -⟩ := (Fact.out : CutoffProperties)
  obtain ⟨hsm, K, hK0, hK⟩ := bounds_of_isRapidlyDecaying_lengthScale_mul g hG
  obtain ⟨K', hK'0, hK'⟩ := norm_fderiv_cutoff_le
  have hmeas : ∀ (f : ℂ → ℝ), AEStronglyMeasurable (fun z => fderiv ℝ f z v) volume :=
    fun f => (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  have hI : Integrable (fun z => fderiv ℝ g z v) := by
    refine Integrable.mono' ((hint.const_mul (K * ‖v‖))) (hmeas g) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    calc ‖fderiv ℝ g z v‖ ≤ ‖fderiv ℝ g z‖ * ‖v‖ := (fderiv ℝ g z).le_opNorm v
      _ ≤ K * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hK z hz).1 (norm_nonneg v)
      _ = _ := by ring
  refine ⟨hI, ?_⟩
  set H : ℕ → ℂ → ℝ := fun n z => exhaustionCutoff n z * g z with hHdef
  have hHsm : ∀ n, ContDiff ℝ ∞ (H n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ originComplement
    · exact ((hc1 n).1.contDiffAt).mul (hsm.contDiffAt (isOpen_puncturedPlane.mem_nhds hz))
    · have h0 : z ∉ tsupport (exhaustionCutoff n) := fun h => hz ((hc1 n).2.2.1 h)
      rw [notMem_tsupport_iff_eventuallyEq] at h0
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with w hw
      simp [hHdef, hw]
  have hHc : ∀ n, HasCompactSupport (H n) := fun n => (hc1 n).2.1.mul_right
  have hlim : Tendsto (fun n => ∫ z, fderiv ℝ (H n) z v) atTop (𝓝 (∫ z, fderiv ℝ g z v)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => |fderiv ℝ g z v| + K * K' * ‖v‖ * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2))
      (fun n => hmeas (H n)) (hI.abs.add (hint.const_mul _)) (fun n => ?_) ?_
    · filter_upwards [ae_mem_puncturedPlane] with z hz
      have hl := lengthScale_pos z
      have hdg := differentiableAt_of_contDiffOn_puncturedPlane hsm hz
      have hdc : DifferentiableAt ℝ (exhaustionCutoff n) z := ((hc1 n).1.differentiable (by simp)) z
      have e : fderiv ℝ (H n) z v = exhaustionCutoff n z * fderiv ℝ g z v + g z * fderiv ℝ (exhaustionCutoff n) z v := by
        have hh : HasFDerivAt (fun z => exhaustionCutoff n z * g z) (exhaustionCutoff n z • fderiv ℝ g z + g z • fderiv ℝ (exhaustionCutoff n) z) z :=
          hdc.hasFDerivAt.mul hdg.hasFDerivAt
        rw [show H n = fun z => exhaustionCutoff n z * g z from rfl, hh.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [e, Real.norm_eq_abs]
      have c0 := ((hc1 n).2.2.2 z).1
      have c1 := ((hc1 n).2.2.2 z).2.1
      have b1 : |exhaustionCutoff n z * fderiv ℝ g z v| ≤ |fderiv ℝ g z v| := by
        rw [abs_mul, abs_of_nonneg c0]
        exact mul_le_of_le_one_left (abs_nonneg _) c1
      have b2 : |fderiv ℝ (exhaustionCutoff n) z v| ≤ K' / lengthScale z * ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (exhaustionCutoff n) z).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hK' n z hz) (norm_nonneg v))
      have b3 : |g z * fderiv ℝ (exhaustionCutoff n) z v| ≤ K * (slowWeight z ^ (-4 : ℝ) / lengthScale z) * (K' / lengthScale z * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul (hK z hz).2 b2 (abs_nonneg _) (mul_nonneg hK0 (div_nonneg (Real.rpow_nonneg (by linarith [(hgeo3 z).2.2.1]) _) hl.le))
      have : K * (slowWeight z ^ (-4 : ℝ) / lengthScale z) * (K' / lengthScale z * ‖v‖) =
          K * K' * ‖v‖ * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
        field_simp
      linarith [abs_add_le (exhaustionCutoff n z * fderiv ℝ g z v) (g z * fderiv ℝ (exhaustionCutoff n) z v)]
    · filter_upwards [ae_mem_puncturedPlane] with z hz
      refine tendsto_const_nhds.congr' ?_
      have hU : IsOpen (originComplement ∩ slowWeight ⁻¹' Set.Iio (slowWeight z + 1)) :=
        hrho.contDiffOn.continuousOn.isOpen_inter_preimage isOpen_puncturedPlane isOpen_Iio
      have hzU : z ∈ originComplement ∩ slowWeight ⁻¹' Set.Iio (slowWeight z + 1) := ⟨hz, by simp⟩
      filter_upwards [eventually_ge_atTop ⌈slowWeight z⌉₊] with n hn
      have hn' : slowWeight z ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have : H n =ᶠ[𝓝 z] g := by
        filter_upwards [hU.mem_nhds hzU] with w hw
        have : exhaustionCutoff n w = 1 := ((hc1 n).2.2.2 w).2.2.2.1 hw.1 (by
          have := hw.2; simp only [Set.mem_preimage, Set.mem_Iio] at this; linarith)
        simp [hHdef, this]
      rw [this.fderiv_eq]
  have h0 : ∀ n, ∫ z, fderiv ℝ (H n) z v = 0 := fun n => integral_fderiv_apply_eq_zero_of_hasCompactSupport _ (hHsm n) (hHc n) v
  simp only [h0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

end PuncturedPlaneDivergence
end MonopoleEquations
