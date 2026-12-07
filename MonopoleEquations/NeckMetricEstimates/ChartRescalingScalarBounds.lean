import MonopoleEquations.NeckMetricEstimates.WidthCutoffDerivBounds
import MonopoleEquations.NeckMetricEstimates.LocalChartRegularity
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

theorem hasUniformDerivBounds_comp_smul_ball_one {ι κ' : Type} {ρ₀ r : ℝ} {G : ι → RealFourSpace → ℝ} (hG : HasUniformDerivBounds 14 (fun _ : ι => ball (0 : RealFourSpace) ρ₀) 1 G)
    (f : κ' → ι) (hr0 : 0 < r) (hrρ : r < ρ₀) :
    HasUniformDerivBounds 14 (fun _ : κ' => ball (0 : RealFourSpace) 1) 1 (fun j ξ => G (f j) (r • ξ)) := by
  have hG' : HasUniformDerivBounds 14 (fun _ : κ' => ball (0 : RealFourSpace) ρ₀) 1 (fun j => G (f j)) := by
    obtain ⟨h1, C, hC0, hC⟩ := hG
    exact ⟨fun j x hx => h1 (f j) x hx, C, hC0, fun j x hx k hk => by simpa using hC (f j) x hx k hk⟩
  have := hasUniformDerivBounds_comp_affine (k := 13) (S := fun _ : κ' => ball (0 : RealFourSpace) 1) (fun _ : κ' => ball (0 : RealFourSpace) ρ₀)
    (fun j => G (f j)) (fun _ => (0 : RealFourSpace)) (r • ContinuousLinearMap.id ℝ RealFourSpace) hG' fun j x hx => by
      simpa using smul_mem_ball_of_lt hr0 hrρ hx
  simpa using this

theorem norm_fderiv_comp_smul_le {G : RealFourSpace → ℝ} {C r : ℝ} (hr0 : 0 < r) {ξ : RealFourSpace} (hd : DifferentiableAt ℝ G (r • ξ))
    (hC : ‖fderiv ℝ G (r • ξ)‖ ≤ C) : ‖fderiv ℝ (fun ξ => G (r • ξ)) ξ‖ ≤ C * r := by
  have h2 : HasFDerivAt (fun x : RealFourSpace => r • x) (r • ContinuousLinearMap.id ℝ RealFourSpace) ξ :=
    (hasFDerivAt_id ξ).const_smul r
  have h : HasFDerivAt (fun ξ => G (r • ξ)) (fderiv ℝ G (r • ξ) ∘L (r • ContinuousLinearMap.id ℝ RealFourSpace)) ξ :=
    hd.hasFDerivAt.comp ξ h2
  rw [h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h3 : ‖r • ContinuousLinearMap.id ℝ RealFourSpace‖ ≤ r := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := RealFourSpace)]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  nlinarith [norm_nonneg (fderiv ℝ G (r • ξ))]

theorem abs_height_ratio_le {κ A CB : ℝ} {I : ScaledChart} (hB : BaseConditions κ A CB I) {ζ : RealFourSpace} {s : ℝ} (hζ : ‖ζ‖ ≤ s) (hs : s < 1) :
    |BubblingData.height (liftedUnscaledChart I ζ) / I.centerHeight - 1| ≤ 2 * s := by
  have hηb : (realFourSpaceToComplexPair ζ).2 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith [norm_realFourSpaceToComplexPair_snd_le ζ])
  have hah := height_liftedUnscaledChart I ζ
  have h1 := abs_le.1 ((abs_re_realFourSpaceToComplexPair_fst_le ζ).trans hζ)
  have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_phaseMap_sub_le hB hηb))
  have ha0 : 0 < I.centerHeight := by linarith [hB.chartConstant_le_centerHeight, hB.one_le_chartConstant]
  have hcb := hB.chartConstant_le_centerHeight
  have hs0 : 0 ≤ s := (norm_nonneg ζ).trans hζ
  have e1 : I.centerHeight * (realFourSpaceToComplexPair ζ).1.re ≤ I.centerHeight * s := mul_le_mul_of_nonneg_left h1.2 ha0.le
  have e1' : -(I.centerHeight * s) ≤ I.centerHeight * (realFourSpaceToComplexPair ζ).1.re := by nlinarith
  have e2 : CB * ‖(realFourSpaceToComplexPair ζ).2‖ ≤ CB * s :=
    mul_le_mul_of_nonneg_left ((norm_realFourSpaceToComplexPair_snd_le ζ).trans hζ) (by linarith [hB.one_le_chartConstant])
  have e3 : 20 * (CB * s) ≤ I.centerHeight * s := by nlinarith
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ ha0]; rw [hah]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ ha0]; rw [hah]; nlinarith

def centredDepth (a : Fin 4) (I : ScaledChart) (ζ : RealFourSpace) : ℝ := I.bubblingData.logScales I.exponent a (liftedUnscaledChart I ζ) - I.bubblingData.logScales I.exponent a I.center

end MonopoleEquations.ChartRescaling

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ChartRescaling IsSmoothNearCalculus UniformDerivBoundsComposition

theorem chartMapScalarBounds_of_profileJetBounds [Fact ProfileJetBounds] : ChartMapScalarBounds := by
  intro κ A CB hCB
  have hPB : ProfileJetBounds := Fact.out
  have hLs := smoothStepDiffQuotientBound_nonneg
  set ρ₀ : ℝ := 1 / (1000 * (smoothStepDiffQuotientBound + 1)) with hρ₀
  have hρ0 : 0 < ρ₀ := by positivity
  have hρ : ρ₀ ≤ 1 / 1000 := by
    rw [hρ₀]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000 := by
    rw [hρ₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hL : ∀ a, HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => centredDepth a I.1) :=
    fun a => hasUniformDerivBounds_logScales_sub hPB hCB hρ hρL hρ0 a
  have hCa : ∀ a : Fin 4, ∃ C, 0 ≤ C ∧ ∀ I : AdmissibleScaledChart κ A CB, ∀ ζ ∈ ball (0 : RealFourSpace) ρ₀,
      ‖fderiv ℝ (centredDepth a I.1) ζ‖ ≤ C := fun a => by
    obtain ⟨-, C, hC0, hC⟩ := hL a
    exact ⟨C, hC0, fun I ζ hζ => norm_fderiv_le_of_norm_iteratedFDeriv_one_le (by simpa using hC I ζ hζ 1 (by norm_num))⟩
  choose Cf hCf0 hCf using hCa
  set C := ∑ a, Cf a with hCd
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun a _ => hCf0 a
  have hCle : ∀ a, Cf a ≤ C := fun a => Finset.single_le_sum (fun b _ => hCf0 b) (Finset.mem_univ a)
  have hm : (0 : ℝ) < min (ρ₀ / 2) (1 / (10 ^ 6 * (C + 1))) :=
    lt_min (by positivity) (div_pos one_pos (mul_pos (by norm_num) (by linarith)))
  filter_upwards [Ioo_mem_nhdsGT hm] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have hrρ : r < ρ₀ := lt_of_lt_of_le hr1 ((min_le_left _ _).trans (by linarith))
  have hrC : C * r ≤ 1 / 10 ^ 6 := by
    have h := hr1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos (by norm_num) (by linarith))] at h
    nlinarith
  have hr1' : r ≤ 1 := by linarith
  have gd : ∀ I : AdmissibleChart κ A CB r, IsAdmissibleAtSomeScale κ A CB I.1 := fun I => ⟨r, hr0, hr1', I.2⟩
  let f : AdmissibleChart κ A CB r → AdmissibleScaledChart κ A CB := fun I => ⟨I.1, gd I⟩
  have hrI : ∀ I : AdmissibleChart κ A CB r, I.1.scale = r := fun I => I.2.numericalHypotheses_and_params_eq.2.2.2
  have hφ : ∀ I : AdmissibleChart κ A CB r, ∀ ξ, I.1.chartMap ξ = liftedUnscaledChart I.1 (r • ξ) := fun I ξ => by rw [chartMap_eq_liftedUnscaledChart_smul, hrI]
  have hLam : ∀ I : AdmissibleChart κ A CB r, ∀ a, I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap =
      fun ξ => centredDepth a I.1 (r • ξ) + I.1.bubblingData.logScales I.1.exponent a I.1.center := fun I a => by
    funext ξ; simp only [Function.comp, hφ, centredDepth, sub_add_cancel]
  have key : ∀ I : AdmissibleChart κ A CB r, ∀ a, ∀ ξ ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) ξ ∧
      ‖fderiv ℝ (I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) ξ‖ ≤ 1 / 10 ^ 6 := by
    intro I a ξ hξ
    have hz := smul_mem_ball_of_lt hr0 hrρ hξ
    have hsm : IsSmoothNear (centredDepth a I.1) (r • ξ) := (hL a).1 (f I) _ hz
    have hs2 : IsSmoothNear (fun ξ => centredDepth a I.1 (r • ξ)) ξ :=
      isSmoothNear_comp (F := centredDepth a I.1) (h := fun ξ : RealFourSpace => r • ξ) hsm (isSmoothNear_of_contDiff (contDiff_const_smul r) ξ)
    rw [hLam]
    refine ⟨isSmoothNear_add hs2 (isSmoothNear_const _ _), ?_⟩
    rw [fderiv_add_const]
    exact (norm_fderiv_comp_smul_le hr0 ((contDiffAt_of_isSmoothNear hsm).differentiableAt (by simp)) ((hCf a (f I) _ hz).trans (hCle a))).trans hrC
  refine ⟨fun I => ?_, fun a => ?_, ?_, ?_, ?_⟩
  · have hB := baseConditions_of_isAdmissibleAtSomeScale (gd I) hCB
    have hr0I : 0 < I.1.scale := by rw [hrI]; exact hr0
    have hr1I : I.1.scale ≤ 1 := by rw [hrI]; exact hr1'
    have hrρI : I.1.scale < ρ₀ := by rw [hrI]; exact hrρ
    have h0 : I.1.chartMap 0 = I.1.center := by rw [hφ, smul_zero, liftedUnscaledChart_zero I.1 hB.chartMap_zero]
    refine ⟨h0, fun ξ hξ => (contDiffAt_localChart hB hr0I.le hr1I hξ).contDiffWithinAt,
      fun ξ hξ => (contDiffAt_chartMap hB hr0I.le hr1I hξ).contDiffWithinAt, fun ξ hξ => ?_, fun ξ hξ =>
        ⟨?_, isInvertible_fderiv_localChart hB hr0I hr1I hξ, ?_, fun σ hσ => isRegularPoint_localChart hB hρ hρL hr0I hrρI hξ hσ,
          fun a => ⟨(key I a ξ hξ).1, (key I a ξ hξ).2, ?_⟩⟩⟩
    · rw [hφ]; exact (smallBallPointConditions_of_mem_ball hB hρ hρL (smul_mem_ball_of_lt hr0 hrρ hξ)).mem_gluingRegion
    · rw [hφ]
      refine abs_height_ratio_le hB ?_ (by linarith)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      have := mem_ball_zero_iff.1 hξ
      nlinarith [norm_nonneg ξ]
    · rw [realFourSpaceToComplexPair_localChart_snd]; exact realFourSpaceToComplexPair_smul_snd_mem_ball hr0I.le hr1I hξ
    · have hmv := norm_sub_le_of_norm_fderiv_le_on_ball (f := I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) (C := 1 / 10 ^ 6) (R := 1)
        (fun y hy => (contDiffAt_of_isSmoothNear (key I a y hy).1).differentiableAt (by simp)) (fun y hy => (key I a y hy).2) hξ
      simp only [Function.comp, h0] at hmv
      rw [← Real.norm_eq_abs]
      have := mem_ball_zero_iff.1 hξ
      nlinarith [norm_nonneg ξ]
  · exact hasUniformDerivBounds_congr (hasUniformDerivBounds_comp_smul_ball_one (hL a) f hr0 hrρ) fun I ξ => by simp only [hφ, centredDepth, f]
  · exact hasUniformDerivBounds_congr (hasUniformDerivBounds_comp_smul_ball_one (hasUniformDerivBounds_interpolationWeight hPB hCB hρ hρL hρ0) f hr0 hrρ) fun I ξ => by simp only [hφ, f]
  · exact hasUniformDerivBounds_congr (hasUniformDerivBounds_comp_smul_ball_one (hasUniformDerivBounds_widthCutoff hPB hCB hρ hρL hρ0) f hr0 hrρ) fun I ξ => by simp only [hφ, f]
  · exact hasUniformDerivBounds_congr (hasUniformDerivBounds_comp_smul_ball_one (hasUniformDerivBounds_potentialPerturbation_add_log hPB hCB hρ hρL hρ0) f hr0 hrρ) fun I ξ => by simp only [hφ, f]

instance instFactChartMapScalarBoundsOfProfileJetBounds [Fact ProfileJetBounds] : Fact ChartMapScalarBounds := ⟨chartMapScalarBounds_of_profileJetBounds⟩

end MonopoleEquations.BubbleGluing
