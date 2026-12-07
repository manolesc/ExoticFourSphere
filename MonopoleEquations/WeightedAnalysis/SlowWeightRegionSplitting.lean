import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeVariationDecay

theorem norm_lt_or_one_lt_norm_of_five_lt_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) (h : 5 < slowWeight z) : ‖z‖ < 1 / 4 ∨ 1 < ‖z‖ := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := hne
  have hW := (Fact.out : ScaleFunctionsProperties)
  obtain ⟨c0, c1, -, -⟩ := hW.2.1 z
  have hn : 0 < ‖z‖ := by linarith
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 1 + ‖z‖ ^ 2 by positivity)
  have ht0 := Real.sqrt_nonneg (1 + ‖z‖ ^ 2)
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by nlinarith
  have hinv : ‖z‖⁻¹ ≤ 4 := by rw [inv_eq_one_div, div_le_iff₀ hn]; linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hn)
  rw [Real.log_inv] at hl
  have hlog0 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hn.le h2
  have hp := mul_nonneg (sub_nonneg.2 c1) (neg_nonneg.2 hlog0)
  unfold slowWeight at h
  nlinarith

theorem isRapidlyDecaying_of_eqOn_cover [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f h₁ h₂ : ℂ → A)
    (O O' : Set ℂ) (hf : ContDiffOn ℝ ∞ f originComplement) (hO : IsOpen O) (hO' : IsOpen O')
    (hc : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (h1 : Set.EqOn f h₁ O) (h2 : Set.EqOn f h₂ O')
    (r1 : IsRapidlyDecaying h₁) (r2 : IsRapidlyDecaying h₂) : IsRapidlyDecaying f := by
  intro p
  exact ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.2.2.2.2.2.2.1 f p O O' h₁ h₂ hf hO hO' hc h1 h2 (r1 p) (r2 p)

theorem exists_forall_slowWeight_lt_mem_union [Fact ScaleFunctionsProperties] : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ {z : ℂ | ‖z‖ < 1 / 4} ∪ {z : ℂ | 1 < ‖z‖} :=
  ⟨5, fun z _ h => norm_lt_or_one_lt_norm_of_five_lt_slowWeight z h⟩

theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z := by
  have := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  linarith

theorem scaledJetNormSq_const_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (z : ℂ) :
    scaledJetNormSq k (fun _ : ℂ => (0 : A)) z = 0 := by
  simp [scaledJetNormSq]

theorem isRapidlyDecaying_weight_smul_of_eq_zero_on_open [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (m : ℂ → ℝ) (O : Set ℂ) (hf : IsRapidlyDecaying f) (hm : IsWeight m) (hO : IsOpen O) (h0 : ∀ z ∈ O, f z = 0)
    (M : ℝ) (hM : ∀ z ∈ originComplement, z ∉ O → m z ^ 2 ≤ M) : IsRapidlyDecaying fun z => m z • f z := by
  intro p
  have hJ := (Fact.out : ScaledJetCalculus) A A A
  refine ⟨hm.contDiffOn.smul (hf p).contDiffOn, fun k => ?_⟩
  obtain ⟨C₁, hC₁⟩ := (hf p).scaledJetNormSq_le k
  obtain ⟨C, hC⟩ := (hJ k).2.2.2.2.2.2 m hm
  refine ⟨|C| * max M 0 * max C₁ 0, fun z hz => ?_⟩
  have hr : 0 < slowWeight z ^ (2 * p) := Real.rpow_pos_of_pos (slowWeight_pos z) _
  by_cases hzO : z ∈ O
  · have he : (fun w => m w • f w) =ᶠ[𝓝 z] fun _ => (0 : A) := by
      filter_upwards [hO.mem_nhds hzO] with w hw
      simp [h0 w hw]
    rw [(hJ k).2.1 _ _ z he, scaledJetNormSq_const_zero]
    positivity
  · have h1 := (hC f (hf p).contDiffOn z hz).1
    have hjl := ((hJ k).1 f (hf p).contDiffOn).2 z |>.1
    have hmM := hM z hz hzO
    have e0 : C * m z ^ 2 ≤ |C| * max M 0 :=
      calc C * m z ^ 2 ≤ |C| * m z ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ ≤ |C| * max M 0 := mul_le_mul_of_nonneg_left (hmM.trans (le_max_left _ _)) (abs_nonneg _)
    have e1 : C * m z ^ 2 * scaledJetNormSq k f z ≤ |C| * max M 0 * scaledJetNormSq k f z := mul_le_mul_of_nonneg_right e0 hjl
    have e2 : scaledJetNormSq k f z ≤ max C₁ 0 * slowWeight z ^ (2 * p) :=
      (hC₁ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
    have e3 : |C| * max M 0 * scaledJetNormSq k f z ≤ |C| * max M 0 * (max C₁ 0 * slowWeight z ^ (2 * p)) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := e1
      _ ≤ _ := e3
      _ = _ := by ring

theorem scaledJetNormSq_le_sum_of_norm_le_one [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : ℂ → A) (k : ℕ)
    (Ct : ℕ → ℝ) (hCt : ∀ j, ScaledDerivBoundNearOrigin 0 j (Ct j) g) (z : ℂ) (hz : z ∈ originComplement) (h1 : ‖z‖ ≤ 1) :
    scaledJetNormSq k g z ≤ ∑ j ∈ Finset.range (k + 1), (2 ^ j * Ct j) ^ 2 := by
  have hW := (Fact.out : ScaleFunctionsProperties)
  have hz0 : z ≠ 0 := hz
  have hl := (hW.2.2.2.1 z hz).1
  have hl0 := (hW.2.2.1 z).1
  unfold scaledJetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  have ht := hCt j z hz0 h1
  rw [Real.rpow_zero, mul_one] at ht
  have hD : 0 ≤ ‖iteratedFDeriv ℝ j g z‖ := norm_nonneg _
  have e1 : lengthScale z ^ j ≤ (2 * ‖z‖) ^ j := pow_le_pow_left₀ hl0.le hl j
  have e2 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ 2 ^ j * Ct j := by
    calc lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖ ≤ (2 * ‖z‖) ^ j * ‖iteratedFDeriv ℝ j g z‖ :=
          mul_le_mul_of_nonneg_right e1 hD
      _ = 2 ^ j * (‖z‖ ^ j * iteratedFDerivNorm j g z) := by rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ j * Ct j := mul_le_mul_of_nonneg_left ht (by positivity)
  exact pow_le_pow_left₀ (by positivity) e2 2

theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight
  have := Real.one_le_cosh z.re
  have := Real.one_le_cosh z.im
  nlinarith

theorem exists_scaledJetNormSq_le_of_one_lt_norm [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledJetPointwiseBound] (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : ContDiffOn ℝ ∞ g originComplement) (k : ℕ)
    (Cf : ℕ → ℝ) (hCf : ∀ j, WeightedL2BoundAwayFromOrigin 0 j (Cf j) g) : ∃ B, ∀ z ∈ originComplement, 1 < ‖z‖ → scaledJetNormSq k g z ≤ B := by
  have hW := (Fact.out : ScaleFunctionsProperties)
  let E : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebraL2 2 2 := ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2).symm : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebraL2 2 2)
  let E' : GaugeAmbientAlgebraL2 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra 2 2 : GaugeAmbientAlgebraL2 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2)
  have hJ1 := (Fact.out : ScaledJetCalculus) (GaugeAmbientAlgebraL2 2 2) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)
  have hJ2 := (Fact.out : ScaledJetCalculus) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebraL2 2 2) (GaugeAmbientAlgebraL2 2 2)
  obtain ⟨CL, hCL⟩ := ((Fact.out : ScaledJetPointwiseBound) (GaugeAmbientAlgebraL2 2 2) k).1
  set f₁ : ℂ → GaugeAmbientAlgebraL2 2 2 := fun w => E (g w) with hf₁
  have hf₁s : ContDiffOn ℝ ∞ f₁ originComplement := E.contDiff.comp_contDiffOn hg
  have hgf : g = fun w => E' (f₁ w) := by
    funext w; simp [f₁, E, E']
  let S : Set ℂ := {z | 1 / 2 ≤ ‖z‖}
  let F : ℂ → ℝ := fun w => ∑ j ∈ Finset.range (k + 4 + 1), coshWeight w * Real.exp (0 * ‖w‖) * iteratedFDerivNorm j g w ^ 2
  have hFi : IntegrableOn F S := integrable_finsetSum _ fun j _ => (hCf j).1
  have hF0 : ∀ w, 0 ≤ F w := fun w => Finset.sum_nonneg fun j _ => by
    have := one_le_coshWeight w; positivity
  have hFS : ∫ w in S, F w ≤ ∑ j ∈ Finset.range (k + 4 + 1), Cf j := by
    rw [integral_finsetSum _ fun j _ => (hCf j).1]
    exact Finset.sum_le_sum fun j _ => (hCf j).2
  refine ⟨‖E'‖ ^ 2 * (|CL| * (2 * ‖E‖ ^ 2 * ∑ j ∈ Finset.range (k + 4 + 1), Cf j)), fun z hz h1 => ?_⟩
  have hlz : lengthScale z = 1 := ((hW.2.2.1 z).2.2.2.2.2.2 h1.le).1
  have hball : ∀ w ∈ ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f₁ w / lengthScale w ^ 2 ≤ 2 * ‖E‖ ^ 2 * F w := by
    intro w hw
    rw [hlz, mem_ball, dist_eq_norm] at hw
    have hwn : 7 / 8 < ‖w‖ := by
      have := norm_sub_norm_le z w
      rw [norm_sub_rev] at hw
      linarith
    have hwO : w ∈ originComplement := by
      show w ≠ 0
      intro h; rw [h, norm_zero] at hwn; linarith
    have hlw1 : lengthScale w ≤ 1 := ((hW.2.2.1 w).2.1)
    have hlw0 : 0 < lengthScale w := (hW.2.2.1 w).1
    have hlw : 7 / 8 ≤ lengthScale w := by
      have := (hW.2.2.2.1 w hwO).2.1
      have : (7 / 8 : ℝ) ≤ min ‖w‖ 1 := le_min hwn.le (by norm_num)
      linarith
    have e1 : scaledJetNormSq (k + 4) f₁ w ≤ ‖E‖ ^ 2 * scaledJetNormSq (k + 4) g w := (hJ2 (k + 4)).2.2.2.2.1 E g hg w hwO
    have e2 : scaledJetNormSq (k + 4) g w ≤ F w := by
      unfold scaledJetNormSq
      refine Finset.sum_le_sum fun j _ => ?_
      have hD : 0 ≤ ‖iteratedFDeriv ℝ j g w‖ := norm_nonneg _
      have hlj : lengthScale w ^ j ≤ 1 := pow_le_one₀ hlw0.le hlw1
      have hlj0 : 0 ≤ lengthScale w ^ j := by positivity
      have hW1 := one_le_coshWeight w
      have e3 : lengthScale w ^ j * ‖iteratedFDeriv ℝ j g w‖ ≤ iteratedFDerivNorm j g w := by
        calc _ ≤ 1 * ‖iteratedFDeriv ℝ j g w‖ := mul_le_mul_of_nonneg_right hlj hD
          _ = iteratedFDerivNorm j g w := one_mul _
      have e4 : (lengthScale w ^ j * ‖iteratedFDeriv ℝ j g w‖) ^ 2 ≤ iteratedFDerivNorm j g w ^ 2 :=
        pow_le_pow_left₀ (by positivity) e3 2
      rw [zero_mul, Real.exp_zero, mul_one]
      nlinarith [sq_nonneg (iteratedFDerivNorm j g w)]
    have hjl0 : 0 ≤ scaledJetNormSq (k + 4) f₁ w := ((hJ1 (k + 4)).1 f₁ hf₁s).2 w |>.1
    have hl2 : (49 / 64 : ℝ) ≤ lengthScale w ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have : scaledJetNormSq (k + 4) f₁ w ≤ ‖E‖ ^ 2 * F w := e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
    have hEF : 0 ≤ ‖E‖ ^ 2 * F w := by have := hF0 w; positivity
    nlinarith
  have hsub : ball z (lengthScale z / 8) ⊆ S := by
    intro w hw
    rw [hlz, mem_ball, dist_eq_norm] at hw
    show 1 / 2 ≤ ‖w‖
    have := norm_sub_norm_le z w
    rw [norm_sub_rev] at hw
    linarith
  have hI : ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f₁ w / lengthScale w ^ 2 ≤
      2 * ‖E‖ ^ 2 * ∑ j ∈ Finset.range (k + 4 + 1), Cf j := by
    have hGi : IntegrableOn (fun w => 2 * ‖E‖ ^ 2 * F w) S := hFi.const_mul _
    calc ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f₁ w / lengthScale w ^ 2
        ≤ ∫ w in ball z (lengthScale z / 8), 2 * ‖E‖ ^ 2 * F w := by
          refine integral_mono_of_nonneg ?_ (hGi.mono_set hsub) ?_
          · refine Filter.Eventually.of_forall fun w => ?_
            have := ((hJ1 (k + 4)).1 f₁ hf₁s).2 w |>.1
            positivity
          · exact (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hball)
      _ ≤ ∫ w in S, 2 * ‖E‖ ^ 2 * F w := by
          refine setIntegral_mono_set hGi ?_ (Filter.Eventually.of_forall hsub)
          exact Filter.Eventually.of_forall fun w => by have := hF0 w; positivity
      _ = 2 * ‖E‖ ^ 2 * ∫ w in S, F w := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hFS (by positivity)
  have hI0 : 0 ≤ ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f₁ w / lengthScale w ^ 2 :=
    integral_nonneg fun w => by have := ((hJ1 (k + 4)).1 f₁ hf₁s).2 w |>.1; positivity
  have h2 := hCL f₁ hf₁s z hz
  have h3 : scaledJetNormSq k g z ≤ ‖E'‖ ^ 2 * scaledJetNormSq k f₁ z := by
    rw [hgf]; exact (hJ1 k).2.2.2.2.1 E' f₁ hf₁s z hz
  have h4 : scaledJetNormSq k f₁ z ≤ |CL| * (2 * ‖E‖ ^ 2 * ∑ j ∈ Finset.range (k + 4 + 1), Cf j) :=
    h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self CL) hI0).trans (mul_le_mul_of_nonneg_left hI (abs_nonneg _)))
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))

theorem isScaledDerivBounded_zero_of_weightedAlgebraMap [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledJetPointwiseBound] [Fact ScaledDerivBoundedCalculus] (y : Fin 4 → ℝ)
    (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : WeightedAlgebraMap y 1 g) : IsScaledDerivBounded 0 g := by
  have hT := (Fact.out : ScaledDerivBoundedCalculus) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)
  refine ⟨hg.contDiffOn, fun k => ?_⟩
  choose Ct hCt using hg.exists_bound_near_origin
  choose Cf hCf using hg.exists_bound_away_from_origin
  have hs1 : ContDiffOn ℝ ∞ (fun w => g w - 1) originComplement := hg.contDiffOn.sub contDiffOn_const
  obtain ⟨B, hB⟩ := exists_scaledJetNormSq_le_of_one_lt_norm (fun w => g w - 1) hs1 k Cf hCf
  obtain ⟨Cc, hCc⟩ := (hT.1 (1 : GaugeAmbientAlgebra 2 2)).scaledJetNormSq_le k
  refine ⟨max (∑ j ∈ Finset.range (k + 1), (2 ^ j * Ct j) ^ 2) (2 * B + 2 * Cc), fun z hz => ?_⟩
  rw [mul_zero, Real.rpow_zero, mul_one]
  by_cases h1 : ‖z‖ ≤ 1
  · exact (scaledJetNormSq_le_sum_of_norm_le_one g k Ct (fun j => (hCt j).2) z hz h1).trans (le_max_left _ _)
  · push Not at h1
    have he : g = (fun w => g w - 1) + fun _ => (1 : GaugeAmbientAlgebra 2 2) := by funext w; simp
    have h2 := scaledJetNormSq_add_le hs1 (contDiffOn_const (c := (1 : GaugeAmbientAlgebra 2 2))) k hz
    rw [← he] at h2
    have h3 := hCc z hz
    rw [mul_zero, Real.rpow_zero, mul_one] at h3
    have h4 := hB z hz h1
    exact h2.trans (by linarith [le_max_right (∑ j ∈ Finset.range (k + 1), (2 ^ j * Ct j) ^ 2) (2 * B + 2 * Cc)])
end PlanarGaugeVariationDecay
end MonopoleEquations
