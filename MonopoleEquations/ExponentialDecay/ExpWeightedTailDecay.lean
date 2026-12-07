import MonopoleEquations.ExponentialDecay.CoshWeightEstimates
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExpWeightedTailDecay
open PlanarFieldEquations

lemma isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm

lemma continuousOn_iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → A}
    (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) : ContinuousOn (iteratedFDerivNorm j f) U := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn
  exact (h.congr (fun z hz => (iteratedFDerivWithin_of_isOpen j hU hz).symm)).norm

lemma interpolated_exponent_le {c₁ θ L g t r : ℝ} (hc : 0 < c₁) (hθ : 1 / 2 ≤ θ) (hθ1 : θ ≤ 1) (hθc : 1 - θ ≤ c₁ / 8)
    (hL0 : 0 ≤ L) (hL : L ≤ 2 * t) (hg : 0 ≤ g) (ht : 0 ≤ t) (hr : r = t - 1) :
    L + c₁ / 8 * t + (2 + g - c₁ * r - L) * θ ≤ 2 + g + c₁ - c₁ / 8 * t := by
  subst hr
  have a : (1 - θ) * L ≤ (1 - θ) * (2 * t) := mul_le_mul_of_nonneg_left hL (by linarith)
  have b : (1 - θ) * (2 * t) ≤ c₁ / 8 * (2 * t) := mul_le_mul_of_nonneg_right hθc (by linarith)
  have c : θ * (2 + g) ≤ 2 + g := by nlinarith
  have d : θ * c₁ ≤ c₁ := by nlinarith
  have e : c₁ * t / 2 ≤ θ * (c₁ * t) := by nlinarith [mul_nonneg hc.le ht]
  nlinarith

theorem expWeightedBoundOfTailDecay_of_discBounds [Fact DiscSupInterpolationBounds] : ExpWeightedBoundOfTailDecay := by
  intro c₁ hc₁
  refine ⟨c₁ / 8, by positivity, fun j K G R hR => ?_⟩
  set θ : ℝ := 1 - min (1 / 2) (c₁ / 8) with hθ
  have hmin0 : 0 < min (1 / 2 : ℝ) (c₁ / 8) := lt_min (by norm_num) (by positivity)
  have hmin1 : min (1 / 2 : ℝ) (c₁ / 8) ≤ 1 / 2 := min_le_left _ _
  have hmin2 : min (1 / 2 : ℝ) (c₁ / 8) ≤ c₁ / 8 := min_le_right _ _
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  obtain ⟨m, C0, hC0⟩ := (Fact.out : DiscSupInterpolationBounds).2 j θ hθ0 hθ1
  set K' : ℝ := 1 + ∑ k ∈ Finset.range (m + 1), |K k| with hK'
  have hK'1 : 1 ≤ K' := by
    have : 0 ≤ ∑ k ∈ Finset.range (m + 1), |K k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hKk : ∀ i ≤ m, K i ≤ K' := fun i hi => by
    have : |K i| ≤ ∑ k ∈ Finset.range (m + 1), |K k| :=
      Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    linarith [le_abs_self (K i)]
  set G' : ℝ := max G 1 with hG'
  have hG'1 : 1 ≤ G' := le_max_right _ _
  set B0 : ℝ := |C0| * K' ^ 2 + K j ^ 2 with hB0
  have hB0n : 0 ≤ B0 := by positivity
  set B : ℝ := B0 * Real.exp (2 + Real.log G' + c₁) with hB
  refine ⟨B * ∫ z : ℂ, Real.exp (-(c₁ / 8 * ‖z‖)), fun A _ _ _ u hu hK hint htail => ?_⟩
  have pt : ∀ z₀ : ℂ, R + 2 ≤ ‖z₀‖ →
      coshWeight z₀ * Real.exp (c₁ / 8 * ‖z₀‖) * iteratedFDerivNorm j u z₀ ^ 2 ≤ B * Real.exp (-(c₁ / 8 * ‖z₀‖)) := by
    intro z₀ hz₀
    set ρ : ℝ := ‖z₀‖ - 1 with hρ
    have hRρ : R < ρ := by linarith
    have hz₀E : z₀ ∈ openExterior R := show R < ‖z₀‖ by linarith
    have hball : ∀ x ∈ ball z₀ 1, ρ < ‖x‖ := fun x hx => by
      rw [mem_ball, dist_eq_norm] at hx
      have := norm_sub_norm_le z₀ x
      rw [norm_sub_rev] at this; linarith
    have hsubE : ball z₀ 1 ⊆ openExterior R := fun x hx => show R < ‖x‖ by linarith [hball x hx]
    have hsubC : ball z₀ 1 ⊆ closedExterior ρ := fun x hx => show ρ ≤ ‖x‖ from (hball x hx).le
    have hCE : closedExterior ρ ⊆ openExterior R := fun x hx => show R < ‖x‖ by have : ρ ≤ ‖x‖ := hx; linarith
    have hcd : ContDiffOn ℝ ∞ u (ball z₀ 1) := hu.mono hsubE
    have hCk : IteratedFDerivBoundedOn m K' u (ball z₀ 1) := fun i hi x hx => (hK i i le_rfl x (hsubE hx)).trans (hKk i hi)
    have hW0 := coshWeight_pos z₀
    have hG'0 : 0 < G' := by linarith
    set M : ℝ := Real.exp 2 * G' * Real.exp (-(c₁ * ρ)) / coshWeight z₀ with hM
    have hM0 : 0 < M := div_pos (mul_pos (mul_pos (Real.exp_pos _) hG'0) (Real.exp_pos _)) hW0
    have hnn : ∀ x, 0 ≤ ‖u x‖ ^ 2 * coshWeight x := fun x => by have := coshWeight_pos x; positivity
    have hball_int : ∫ z in ball z₀ 1, ‖u z‖ ^ 2 ≤ M := by
      have hgi : IntegrableOn (fun z => Real.exp 2 / coshWeight z₀ * (‖u z‖ ^ 2 * coshWeight z)) (ball z₀ 1) :=
        (hint.mono_set hsubE).const_mul _
      have hGG : G ≤ G' := le_max_left _ _
      calc ∫ z in ball z₀ 1, ‖u z‖ ^ 2 ≤ ∫ z in ball z₀ 1, Real.exp 2 / coshWeight z₀ * (‖u z‖ ^ 2 * coshWeight z) :=
            integral_mono_of_nonneg (Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity) hgi
              ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => by
                have hc := coshWeight_le_exp_two_mul_of_mem_ball hx
                show ‖u x‖ ^ 2 ≤ Real.exp 2 / coshWeight z₀ * (‖u x‖ ^ 2 * coshWeight x)
                rw [div_mul_eq_mul_div, le_div_iff₀ hW0]
                nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg ‖u x‖)]))
        _ = Real.exp 2 / coshWeight z₀ * ∫ z in ball z₀ 1, ‖u z‖ ^ 2 * coshWeight z := integral_const_mul _ _
        _ ≤ Real.exp 2 / coshWeight z₀ * ∫ z in closedExterior ρ, ‖u z‖ ^ 2 * coshWeight z := by
            exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hint.mono_set hCE)
              (Eventually.of_forall fun x => hnn x) hsubC.eventuallyLE) (div_nonneg (Real.exp_pos _).le hW0.le)
        _ ≤ Real.exp 2 / coshWeight z₀ * (G * Real.exp (-(c₁ * ρ))) := by gcongr; exact htail ρ hRρ
        _ ≤ Real.exp 2 / coshWeight z₀ * (G' * Real.exp (-(c₁ * ρ))) := by gcongr
        _ = M := by rw [hM]; ring
    have h := hC0 A z₀ u K' M hK'1 hM0.le hcd hCk hball_int j le_rfl
    have hDk : iteratedFDerivNorm j u z₀ ≤ K j := hK j j le_rfl z₀ hz₀E
    have hDn : 0 ≤ iteratedFDerivNorm j u z₀ := norm_nonneg _
    have hMθ : 0 ≤ M ^ θ := Real.rpow_nonneg hM0.le _
    have hDj : iteratedFDerivNorm j u z₀ ^ 2 ≤ B0 * M ^ θ := by
      have hKsq : iteratedFDerivNorm j u z₀ ^ 2 ≤ K j ^ 2 := pow_le_pow_left₀ hDn hDk 2
      rcases h with h | h
      · have h1 : C0 * K' ^ 2 * M ^ θ ≤ |C0| * K' ^ 2 * M ^ θ := by gcongr; exact le_abs_self _
        have h2 : 0 ≤ K j ^ 2 * M ^ θ := by positivity
        rw [hB0]; nlinarith
      · have h1 : 1 ≤ M ^ θ := Real.one_le_rpow h hθ0.le
        have h2 : 0 ≤ |C0| * K' ^ 2 * M ^ θ := by positivity
        rw [hB0]; nlinarith
    have hL0 : 0 ≤ Real.log (coshWeight z₀) := Real.log_nonneg (one_le_coshWeight z₀)
    have hL : Real.log (coshWeight z₀) ≤ 2 * ‖z₀‖ := by
      rw [Real.log_le_iff_le_exp hW0]; exact coshWeight_le_exp_two_mul_norm z₀
    have hg : 0 ≤ Real.log G' := Real.log_nonneg hG'1
    have hlogM : Real.log M = 2 + Real.log G' - c₁ * ρ - Real.log (coshWeight z₀) := by
      have e1 : Real.exp 2 * G' * Real.exp (-(c₁ * ρ)) ≠ 0 :=
        (mul_pos (mul_pos (Real.exp_pos _) hG'0) (Real.exp_pos _)).ne'
      have e2 : Real.exp 2 * G' ≠ 0 := (mul_pos (Real.exp_pos _) hG'0).ne'
      rw [hM, Real.log_div e1 hW0.ne', Real.log_mul e2 (Real.exp_pos _).ne',
        Real.log_mul (Real.exp_pos _).ne' hG'0.ne', Real.log_exp, Real.log_exp]; ring
    have hkey : coshWeight z₀ * Real.exp (c₁ / 8 * ‖z₀‖) * M ^ θ ≤
        Real.exp (2 + Real.log G' + c₁) * Real.exp (-(c₁ / 8 * ‖z₀‖)) := by
      calc coshWeight z₀ * Real.exp (c₁ / 8 * ‖z₀‖) * M ^ θ
          = Real.exp (Real.log (coshWeight z₀) + c₁ / 8 * ‖z₀‖ + Real.log M * θ) := by
            rw [Real.rpow_def_of_pos hM0, Real.exp_add, Real.exp_add, Real.exp_log hW0]
        _ ≤ Real.exp (2 + Real.log G' + c₁ - c₁ / 8 * ‖z₀‖) := by
            apply Real.exp_le_exp.2
            rw [hlogM]
            exact interpolated_exponent_le hc₁ (by linarith) hθ1.le (by linarith) hL0 hL hg (norm_nonneg z₀) hρ
        _ = _ := by rw [← Real.exp_add]; ring_nf
    calc coshWeight z₀ * Real.exp (c₁ / 8 * ‖z₀‖) * iteratedFDerivNorm j u z₀ ^ 2
        ≤ coshWeight z₀ * Real.exp (c₁ / 8 * ‖z₀‖) * (B0 * M ^ θ) :=
          mul_le_mul_of_nonneg_left hDj (mul_pos hW0 (Real.exp_pos _)).le
      _ = B0 * (coshWeight z₀ * Real.exp (c₁ / 8 * ‖z₀‖) * M ^ θ) := by ring
      _ ≤ B0 * (Real.exp (2 + Real.log G' + c₁) * Real.exp (-(c₁ / 8 * ‖z₀‖))) :=
          mul_le_mul_of_nonneg_left hkey hB0n
      _ = B * Real.exp (-(c₁ / 8 * ‖z₀‖)) := by rw [hB]; ring
  have hS : MeasurableSet {z : ℂ | R + 2 ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm
  have hSE : {z : ℂ | R + 2 ≤ ‖z‖} ⊆ openExterior R := fun z hz => by
    show R < ‖z‖; have : R + 2 ≤ ‖z‖ := hz; linarith
  have hcont : ContinuousOn (fun z => coshWeight z * Real.exp (c₁ / 8 * ‖z‖) * iteratedFDerivNorm j u z ^ 2) {z : ℂ | R + 2 ≤ ‖z‖} := by
    have h1 : Continuous coshWeight := by unfold coshWeight; fun_prop
    exact ((h1.continuousOn.mul (by fun_prop)).mul (((continuousOn_iteratedFDerivNorm (isOpen_openExterior R) hu j).mono hSE).pow 2))
  have hI := integrable_exp_neg_mul_norm (a := c₁ / 8) (by positivity)
  have hi : IntegrableOn (fun z => coshWeight z * Real.exp (c₁ / 8 * ‖z‖) * iteratedFDerivNorm j u z ^ 2) {z : ℂ | R + 2 ≤ ‖z‖} :=
    (hI.const_mul B).integrableOn.mono' (hcont.aestronglyMeasurable hS)
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun z hz => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by have := coshWeight_pos z; positivity)]; exact pt z hz))
  refine ⟨hi, ?_⟩
  calc ∫ z in {z : ℂ | R + 2 ≤ ‖z‖}, coshWeight z * Real.exp (c₁ / 8 * ‖z‖) * iteratedFDerivNorm j u z ^ 2
      ≤ ∫ z in {z : ℂ | R + 2 ≤ ‖z‖}, B * Real.exp (-(c₁ / 8 * ‖z‖)) :=
        setIntegral_mono_on hi (hI.const_mul B).integrableOn hS pt
    _ ≤ ∫ z, B * Real.exp (-(c₁ / 8 * ‖z‖)) :=
        setIntegral_le_integral (hI.const_mul B) (Eventually.of_forall fun z => by positivity)
    _ = B * ∫ z : ℂ, Real.exp (-(c₁ / 8 * ‖z‖)) := integral_const_mul _ _

end ExpWeightedTailDecay

theorem expWeightedBoundOfTailDecay_of_discBounds [Fact DiscSupInterpolationBounds] : ExpWeightedBoundOfTailDecay := ExpWeightedTailDecay.expWeightedBoundOfTailDecay_of_discBounds

instance instFactExpWeightedBoundOfTailDecay [Fact DiscSupInterpolationBounds] : Fact ExpWeightedBoundOfTailDecay := ⟨expWeightedBoundOfTailDecay_of_discBounds⟩

end MonopoleEquations
