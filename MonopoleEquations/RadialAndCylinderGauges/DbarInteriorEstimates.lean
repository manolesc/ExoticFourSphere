import MonopoleEquations.RadialAndCylinderGauges.DbarBumpSMulEstimates
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DbarLocalEstimates
open PlanarFieldEquations

theorem norm_dbar_bumpSMul_le_indicator {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J)
    (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' K : ℝ} (hr : χ.rOut < ρ')
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) (z : ℂ) :
    ‖dbar J (bumpSMul χ z₀ f) z‖ ≤ (ball z₀ ρ').indicator (fun z => ‖dbar J f z‖ + 2 * K * ‖f z‖) z := by
  by_cases hz : dist z z₀ < ρ'
  · rw [Set.indicator_of_mem (mem_ball.2 hz)]
    have e : dbar J (bumpSMul χ z₀ f) z = χ (z - z₀) • dbar J f z +
        (fderiv ℝ χ (z - z₀) 1 • f z - fderiv ℝ χ (z - z₀) Complex.I • J (f z)) := by
      simp only [dbar, derivAlongReal, derivAlongImag, fderiv_bumpSMul_apply χ z₀ f hf hz, map_add, map_smul, smul_sub]
      abel
    rw [e]
    have hc0 : 0 ≤ χ (z - z₀) := χ.nonneg
    have hc1 : χ (z - z₀) ≤ 1 := χ.le_one
    have ha : ‖fderiv ℝ χ (z - z₀) 1‖ ≤ K := by
      refine ((fderiv ℝ χ (z - z₀)).le_opNorm 1).trans ?_
      simpa using hK (z - z₀)
    have hb : ‖fderiv ℝ χ (z - z₀) Complex.I‖ ≤ K := by
      refine ((fderiv ℝ χ (z - z₀)).le_opNorm _).trans ?_
      simpa using hK (z - z₀)
    calc _ ≤ ‖χ (z - z₀) • dbar J f z‖ + (‖fderiv ℝ χ (z - z₀) 1 • f z‖ +
          ‖fderiv ℝ χ (z - z₀) Complex.I • J (f z)‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ 1 * ‖dbar J f z‖ + (K * ‖f z‖ + K * ‖f z‖) := by
          rw [norm_smul, norm_smul, norm_smul, norm_apply_of_isOrthogonalComplexStructure hJ, Real.norm_of_nonneg hc0]
          gcongr
      _ = _ := by ring
  · have hz' : χ.rOut < dist z z₀ := by linarith [not_lt.1 hz]
    rw [Set.indicator_of_notMem (fun h => hz (mem_ball.1 h))]
    simp [dbar, derivAlongReal, derivAlongImag, fderiv_bumpSMul_eq_zero_of_rOut_lt_dist χ z₀ f hz']

theorem integral_deriv_sq_and_norm_pow_four_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (χ : ContDiffBump (0 : ℂ)) {ρ ρ' K Cs : ℝ} (hr : χ.rOut < ρ')
    (hrin : χ.rIn = ρ) (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) (hK0 : 0 ≤ K) {z₀ : ℂ} {f : ℂ → E}
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) {M : ℝ} (hM : 0 ≤ M) (hL2 : DbarIntegralIdentities)
    (h1i : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball z₀ ρ')) (h1b : ∫ z in ball z₀ ρ', ‖f z‖ ^ 2 ≤ M)
    (h2i : IntegrableOn (fun z => ‖dbar J f z‖ ^ 2) (ball z₀ ρ')) (h2b : ∫ z in ball z₀ ρ', ‖dbar J f z‖ ^ 2 ≤ M) :
    ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 f z ^ 2 ≤ (4 * (2 + 8 * K ^ 2) + |Cs| * (8 + 128 * K ^ 4)) * M ∧ ∫ z in ball z₀ ρ, ‖f z‖ ^ 4 ≤ (4 * (2 + 8 * K ^ 2) + |Cs| * (8 + 128 * K ^ 4)) * M ^ 2 := by
  have hA : 0 ≤ 2 + 8 * K ^ 2 := by positivity
  have hB : 0 ≤ |Cs| * (8 + 128 * K ^ 4) := by positivity
  set g := bumpSMul χ z₀ f with hg_def
  have hg : ContDiff ℝ ∞ g := contDiff_bumpSMul χ z₀ f hr hf
  have hout : ∀ z, χ.rOut < dist z z₀ → g z = 0 ∧ fderiv ℝ g z = 0 := fun z hz =>
    ⟨(bumpSMul_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f hz).eq_of_nhds, fderiv_bumpSMul_eq_zero_of_rOut_lt_dist χ z₀ f hz⟩
  have hin : ∀ z ∈ ball z₀ ρ, g z = f z ∧ fderiv ℝ g z = fderiv ℝ f z := fun z hz =>
    ⟨(bumpSMul_eventuallyEq_of_dist_lt_rIn χ z₀ f (by rw [hrin]; exact mem_ball.1 hz)).eq_of_nhds,
      (bumpSMul_eventuallyEq_of_dist_lt_rIn χ z₀ f (by rw [hrin]; exact mem_ball.1 hz)).fderiv_eq⟩
  have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hdtc : Continuous (derivAlongReal g) := hfd.clm_apply continuous_const
  have hdhc : Continuous (derivAlongImag g) := hfd.clm_apply continuous_const
  have hdbc : Continuous (dbar J g) := hdtc.sub (J.continuous.comp hdhc)
  have hgc : Continuous g := hg.continuous
  have hdb0 : ∀ z, χ.rOut < dist z z₀ → dbar J g z = 0 := fun z hz => by
    simp [dbar, derivAlongReal, derivAlongImag, (hout z hz).2]
  have hgcs : HasCompactSupport g := hasCompactSupport_of_eq_zero_of_lt_dist g z₀ χ.rOut fun z hz => (hout z hz).1
  have hdb := fun z => norm_dbar_bumpSMul_le_indicator hJ χ z₀ f hr hf hK z
  have hgn := fun z => norm_bumpSMul_le_indicator χ z₀ f hr z
  have intdb : ∀ n : ℕ, n ≠ 0 → Integrable (fun z => ‖dbar J g z‖ ^ n) := fun n hn =>
    integrable_of_eq_zero_of_lt_dist _ (hdbc.norm.pow n) z₀ χ.rOut fun z hz => by simp [hdb0 z hz, hn]
  have intg : ∀ n : ℕ, n ≠ 0 → Integrable (fun z => ‖g z‖ ^ n) := fun n hn =>
    integrable_of_eq_zero_of_lt_dist _ (hgc.norm.pow n) z₀ χ.rOut fun z hz => by simp [(hout z hz).1, hn]
  have hBd : ∫ z, ‖dbar J g z‖ ^ 2 ≤ (2 + 8 * K ^ 2) * M := by
    calc ∫ z, ‖dbar J g z‖ ^ 2 ≤ ∫ z, (ball z₀ ρ').indicator
          (fun z => 2 * ‖dbar J f z‖ ^ 2 + 8 * K ^ 2 * ‖f z‖ ^ 2) z := by
          refine integral_mono (intdb 2 two_ne_zero)
            (IntegrableOn.integrable_indicator ((h2i.const_mul 2).add (h1i.const_mul (8 * K ^ 2))) measurableSet_ball) fun z => ?_
          have h := hdb z
          by_cases hz : z ∈ ball z₀ ρ'
          · rw [Set.indicator_of_mem hz] at h ⊢
            have := sq_le_two_mul_sq_add_two_mul_sq_of_le_add _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity) h
            simp only at this ⊢
            nlinarith
          · rw [Set.indicator_of_notMem hz] at h ⊢
            have : ‖dbar J g z‖ = 0 := le_antisymm h (norm_nonneg _)
            simp [this]
      _ = 2 * (∫ z in ball z₀ ρ', ‖dbar J f z‖ ^ 2) + 8 * K ^ 2 * ∫ z in ball z₀ ρ', ‖f z‖ ^ 2 := by
          rw [integral_indicator measurableSet_ball, integral_add (h2i.const_mul 2) (h1i.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * M + 8 * K ^ 2 * M := by
          nlinarith [mul_le_mul_of_nonneg_left h1b (by positivity : (0:ℝ) ≤ 8 * K ^ 2)]
      _ = _ := by ring
  have hE : ∫ z, (‖derivAlongReal g z‖ ^ 2 + ‖derivAlongImag g z‖ ^ 2) = ∫ z, ‖dbar J g z‖ ^ 2 :=
    hL2.2.1 E J hJ g (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgcs
  have intTT : Integrable (fun z => ‖derivAlongReal g z‖ ^ 2 + ‖derivAlongImag g z‖ ^ 2) :=
    integrable_of_eq_zero_of_lt_dist _ ((hdtc.norm.pow 2).add (hdhc.norm.pow 2)) z₀ χ.rOut fun z hz => by
      simp [derivAlongReal, derivAlongImag, (hout z hz).2]
  have intDj : Integrable (fun z => iteratedFDerivNorm 1 g z ^ 2) :=
    integrable_of_eq_zero_of_lt_dist _ (by simp only [iteratedFDerivNorm, norm_iteratedFDeriv_one]; exact hfd.norm.pow 2) z₀ χ.rOut
      fun z hz => by simp [iteratedFDerivNorm, norm_iteratedFDeriv_one, (hout z hz).2]
  have hCA : 2 * (2 + 8 * K ^ 2) ≤ 4 * (2 + 8 * K ^ 2) + |Cs| * (8 + 128 * K ^ 4) := by linarith
  have hCA' : 4 * (2 + 8 * K ^ 2) ≤ 4 * (2 + 8 * K ^ 2) + |Cs| * (8 + 128 * K ^ 4) := by linarith
  constructor
  · calc ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 f z ^ 2 = ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 g z ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
          simp only [iteratedFDerivNorm, norm_iteratedFDeriv_one, (hin z hz).2]
      _ ≤ ∫ z, iteratedFDerivNorm 1 g z ^ 2 := setIntegral_le_integral intDj (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ ∫ z, 2 * (‖derivAlongReal g z‖ ^ 2 + ‖derivAlongImag g z‖ ^ 2) :=
          integral_mono intDj (intTT.const_mul 2) fun z => iteratedFDerivNorm_one_sq_le g z
      _ = 2 * ∫ z, ‖dbar J g z‖ ^ 2 := by rw [integral_const_mul, hE]
      _ ≤ 2 * ((2 + 8 * K ^ 2) * M) := by gcongr
      _ = (2 * (2 + 8 * K ^ 2)) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA hM
  · have hG2 : ∫ z, ‖g z‖ ^ 2 ≤ M := by
      calc ∫ z, ‖g z‖ ^ 2 ≤ ∫ z, (ball z₀ ρ').indicator (fun z => ‖f z‖ ^ 2) z := by
            refine integral_mono (intg 2 two_ne_zero) (h1i.integrable_indicator measurableSet_ball) fun z => ?_
            have h := hgn z
            by_cases hz : z ∈ ball z₀ ρ'
            · rw [Set.indicator_of_mem hz] at h ⊢
              exact pow_le_pow_left₀ (norm_nonneg _) h 2
            · rw [Set.indicator_of_notMem hz] at h ⊢
              have : ‖g z‖ = 0 := le_antisymm h (norm_nonneg _)
              simp [this]
        _ = _ := integral_indicator measurableSet_ball
        _ ≤ M := h1b
    have hL := hL2.2.2 E g (hg.of_le (WithTop.coe_le_coe.2 le_top)) hgcs
    have hG20 : 0 ≤ ∫ z, ‖g z‖ ^ 2 := integral_nonneg fun _ => by positivity
    have hT0 : 0 ≤ ∫ z, (‖derivAlongReal g z‖ ^ 2 + ‖derivAlongImag g z‖ ^ 2) := integral_nonneg fun _ => by positivity
    calc ∫ z in ball z₀ ρ, ‖f z‖ ^ 4 = ∫ z in ball z₀ ρ, ‖g z‖ ^ 4 := by
          refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
          simp only [(hin z hz).1]
      _ ≤ ∫ z, ‖g z‖ ^ 4 :=
          setIntegral_le_integral (intg 4 (by norm_num)) (Eventually.of_forall fun _ => by positivity)
      _ ≤ 4 * (∫ z, ‖g z‖ ^ 2) * ∫ z, (‖derivAlongReal g z‖ ^ 2 + ‖derivAlongImag g z‖ ^ 2) := hL
      _ ≤ 4 * M * ((2 + 8 * K ^ 2) * M) := by
          rw [hE] at hT0 ⊢
          exact mul_le_mul (by linarith) hBd hT0 (by positivity)
      _ = (4 * (2 + 8 * K ^ 2)) * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA' (by positivity)

theorem norm_pow_four_le_of_integral_pow_four_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (χ : ContDiffBump (0 : ℂ)) {ρ ρ' K Cs : ℝ} (hr : χ.rOut < ρ')
    (hrin : χ.rIn = ρ) (hK : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) (hK0 : 0 ≤ K) {z₀ : ℂ} {f : ℂ → E}
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) {M : ℝ} (hM : 0 ≤ M)
    (hCs : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] E),
      IsOrthogonalComplexStructure J → ∀ (f : ℂ → E), ContDiff ℝ 1 f → tsupport f ⊆ ball 0 ρ' → ∀ (z : ℂ), ‖f z‖ ^ 4 ≤ Cs * ∫ x, ‖dbar J f x‖ ^ 4)
    (h1i : IntegrableOn (fun z => ‖f z‖ ^ 4) (ball z₀ ρ')) (h1b : ∫ z in ball z₀ ρ', ‖f z‖ ^ 4 ≤ M)
    (h2i : IntegrableOn (fun z => ‖dbar J f z‖ ^ 4) (ball z₀ ρ')) (h2b : ∫ z in ball z₀ ρ', ‖dbar J f z‖ ^ 4 ≤ M)
    (z : ℂ) (hz : z ∈ ball z₀ ρ) : ‖f z‖ ^ 4 ≤ (4 * (2 + 8 * K ^ 2) + |Cs| * (8 + 128 * K ^ 4)) * M := by
  have hA : 0 ≤ 2 + 8 * K ^ 2 := by positivity
  have hB : 0 ≤ |Cs| * (8 + 128 * K ^ 4) := by positivity
  set g := bumpSMul χ z₀ f with hg_def
  have hg : ContDiff ℝ ∞ g := contDiff_bumpSMul χ z₀ f hr hf
  have hout : ∀ z, χ.rOut < dist z z₀ → g z = 0 ∧ fderiv ℝ g z = 0 := fun z hz =>
    ⟨(bumpSMul_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f hz).eq_of_nhds, fderiv_bumpSMul_eq_zero_of_rOut_lt_dist χ z₀ f hz⟩
  have hin : ∀ z ∈ ball z₀ ρ, g z = f z ∧ fderiv ℝ g z = fderiv ℝ f z := fun z hz =>
    ⟨(bumpSMul_eventuallyEq_of_dist_lt_rIn χ z₀ f (by rw [hrin]; exact mem_ball.1 hz)).eq_of_nhds,
      (bumpSMul_eventuallyEq_of_dist_lt_rIn χ z₀ f (by rw [hrin]; exact mem_ball.1 hz)).fderiv_eq⟩
  have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hdtc : Continuous (derivAlongReal g) := hfd.clm_apply continuous_const
  have hdhc : Continuous (derivAlongImag g) := hfd.clm_apply continuous_const
  have hdbc : Continuous (dbar J g) := hdtc.sub (J.continuous.comp hdhc)
  have hdb0 : ∀ z, χ.rOut < dist z z₀ → dbar J g z = 0 := fun z hz => by
    simp [dbar, derivAlongReal, derivAlongImag, (hout z hz).2]
  have hdb := fun z => norm_dbar_bumpSMul_le_indicator hJ χ z₀ f hr hf hK z
  have intdb : ∀ n : ℕ, n ≠ 0 → Integrable (fun z => ‖dbar J g z‖ ^ n) := fun n hn =>
    integrable_of_eq_zero_of_lt_dist _ (hdbc.norm.pow n) z₀ χ.rOut fun z hz => by simp [hdb0 z hz, hn]
  have hB4 : ∫ x, ‖dbar J g x‖ ^ 4 ≤ (8 + 128 * K ^ 4) * M := by
    calc ∫ x, ‖dbar J g x‖ ^ 4 ≤ ∫ x, (ball z₀ ρ').indicator
          (fun z => 8 * ‖dbar J f z‖ ^ 4 + 128 * K ^ 4 * ‖f z‖ ^ 4) x := by
          refine integral_mono (intdb 4 (by norm_num))
            (IntegrableOn.integrable_indicator ((h2i.const_mul 8).add (h1i.const_mul (128 * K ^ 4))) measurableSet_ball) fun x => ?_
          have h := hdb x
          by_cases hx : x ∈ ball z₀ ρ'
          · rw [Set.indicator_of_mem hx] at h ⊢
            have := pow_four_le_eight_mul_pow_four_add_of_le_add _ _ _ (norm_nonneg _) (norm_nonneg _) (by positivity) h
            simp only at this ⊢
            nlinarith
          · rw [Set.indicator_of_notMem hx] at h ⊢
            have : ‖dbar J g x‖ = 0 := le_antisymm h (norm_nonneg _)
            simp [this]
      _ = 8 * (∫ z in ball z₀ ρ', ‖dbar J f z‖ ^ 4) + 128 * K ^ 4 * ∫ z in ball z₀ ρ', ‖f z‖ ^ 4 := by
          rw [integral_indicator measurableSet_ball, integral_add (h2i.const_mul 8) (h1i.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 8 * M + 128 * K ^ 4 * M := by
          nlinarith [mul_le_mul_of_nonneg_left h1b (by positivity : (0:ℝ) ≤ 128 * K ^ 4)]
      _ = _ := by ring
  let h : ℂ → E := fun x => g (x + z₀)
  have hh : ContDiff ℝ 1 h := (hg.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_id.add contDiff_const)
  have hts : tsupport h ⊆ ball 0 ρ' := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball hr)
    by_contra hc
    apply hx
    rw [mem_closedBall, dist_zero_right, not_le] at hc
    exact (hout (x + z₀) (by rw [dist_eq_norm, add_sub_cancel_right]; exact hc)).1
  have hdbh : ∀ x, dbar J h x = dbar J g (x + z₀) := fun x => by
    simp only [dbar, derivAlongReal, derivAlongImag, h, fderiv_comp_add_right]
  have hI : ∫ x, ‖dbar J h x‖ ^ 4 = ∫ x, ‖dbar J g x‖ ^ 4 := by
    simp only [hdbh]
    exact integral_add_right_eq_self (fun x => ‖dbar J g x‖ ^ 4) z₀
  have key := hCs E J hJ h hh hts (z - z₀)
  have hfz : h (z - z₀) = f z := by
    simp only [h, sub_add_cancel]
    exact (hin z hz).1
  rw [hfz, hI] at key
  have hI0 : 0 ≤ ∫ x, ‖dbar J g x‖ ^ 4 := integral_nonneg fun _ => by positivity
  calc ‖f z‖ ^ 4 ≤ Cs * ∫ x, ‖dbar J g x‖ ^ 4 := key
    _ ≤ |Cs| * ∫ x, ‖dbar J g x‖ ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self _) hI0
    _ ≤ |Cs| * ((8 + 128 * K ^ 4) * M) := mul_le_mul_of_nonneg_left hB4 (abs_nonneg _)
    _ = (|Cs| * (8 + 128 * K ^ 4)) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hM

end DbarLocalEstimates
open PlanarFieldEquations DbarLocalEstimates

theorem dbarInteriorEstimates [Fact DbarIntegralIdentities] [Fact DbarSupBound] : DbarInteriorEstimates := by
  intro ρ ρ' hρ hρρ'
  have hL2 : DbarIntegralIdentities := Fact.out
  have hSup : DbarSupBound := Fact.out
  let χ : ContDiffBump (0 : ℂ) := ⟨ρ, (ρ + ρ') / 2, hρ, by linarith⟩
  have hr : χ.rOut < ρ' := by show (ρ + ρ') / 2 < ρ'; linarith
  have hrin : χ.rIn = ρ := rfl
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖fderiv ℝ χ x‖ ≤ K :=
    ((χ.contDiff (n := 1)).continuous_fderiv (by simp)).bounded_above_of_compact_support
      (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨Cs, hCs⟩ := hSup ρ' (by linarith)
  refine ⟨(4 * (2 + 8 * K ^ 2) + |Cs| * (8 + 128 * K ^ 4)), ?_⟩
  intro E _ _ _ J hJ z₀ f hf M hM
  constructor
  · intro hp
    have h1 := hp _ (Or.inl rfl)
    have h2 := hp _ (Or.inr rfl)
    exact integral_deriv_sq_and_norm_pow_four_le hJ χ (Cs := Cs) hr hrin hK hK0 hf hM hL2 h1.1 h1.2 h2.1 h2.2
  · intro hp z hz
    have h1 := hp _ (Or.inl rfl)
    have h2 := hp _ (Or.inr rfl)
    exact norm_pow_four_le_of_integral_pow_four_le hJ χ hr hrin hK hK0 hf hM hCs h1.1 h1.2 h2.1 h2.2 z hz

instance instFactDbarInteriorEstimates [Fact DbarIntegralIdentities] [Fact DbarSupBound] : Fact DbarInteriorEstimates :=
  ⟨dbarInteriorEstimates⟩

end MonopoleEquations
