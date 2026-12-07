import MonopoleEquations.RadialAndCylinderGauges.LinearDbarEqOnBall
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LocalDbarEstimates
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma setIntegral_sq_norm_dbar_iteratedDirectionalDeriv_le {j : ℕ} {K R M : ℝ} {J : E →L[ℝ] E} {z₀ : ℂ} {f s : ℂ → E} {Z : ℂ → E →L[ℝ] E}
    (H : LinearDbarEqOnBall j K R J z₀ f s Z M) (n : ℕ) (hn : n ≤ j + 1) (r : ℝ) (hr : r < R) (C1 : ℝ)
    (hC1 : ∀ k ≤ n, ∫ z in ball z₀ r, iteratedFDerivNorm k f z ^ 2 ≤ C1 * M ^ 2) (w : Fin n → Bool) :
    ∫ z in ball z₀ r, ‖dbar J (iteratedDirectionalDeriv n w f) z‖ ^ 2 ≤ (2 * (n + 1) * (2 ^ n * |K|) ^ 2 * ((n + 1) * C1) + 2) * M ^ 2 := by
  have hU : IsOpen (ball z₀ R) := isOpen_ball
  have hi1 : IntegrableOn (fun z => ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm (n - i) f z ^ 2) (ball z₀ r) :=
    integrableOn_ball_of_continuousOn_ball (continuousOn_finsetSum _ (fun i _ => continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU (n - i))) hr
  have hi2 : IntegrableOn (fun z => iteratedFDerivNorm n s z ^ 2) (ball z₀ r) := (H.integral_sq_iteratedFDerivNorm_source_le n hn).1.mono_set (ball_subset_ball hr.le)
  have hsum : ∫ z in ball z₀ r, ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm (n - i) f z ^ 2 ≤ (n + 1) * (C1 * M ^ 2) := by
    refine (setIntegral_sum_le_card_mul _ _ (fun i _ => integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU (n - i)) hr) (C1 * M ^ 2)
      (fun i hi => hC1 (n - i) (by omega))).trans (le_of_eq ?_)
    simp
  have hs2 : ∫ z in ball z₀ r, iteratedFDerivNorm n s z ^ 2 ≤ M ^ 2 :=
    (setIntegral_ball_mono_radius (H.integral_sq_iteratedFDerivNorm_source_le n hn).1 (fun _ _ => sq_nonneg _) hr.le).trans (H.integral_sq_iteratedFDerivNorm_source_le n hn).2
  have hc : 0 ≤ 2 * ((n : ℝ) + 1) * (2 ^ n * |K|) ^ 2 := by positivity
  calc ∫ z in ball z₀ r, ‖dbar J (iteratedDirectionalDeriv n w f) z‖ ^ 2
      ≤ ∫ z in ball z₀ r, (2 * (n + 1) * (2 ^ n * |K|) ^ 2 * ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm (n - i) f z ^ 2 +
          2 * iteratedFDerivNorm n s z ^ 2) :=
        setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball (continuousOn_sq_norm_dbar_iteratedDirectionalDeriv J H.contDiffOn_sol hU n w) hr) (by exact (hi1.const_mul (2 * ((n : ℝ) + 1) * (2 ^ n * |K|) ^ 2)).add (hi2.const_mul 2))
          measurableSet_ball (fun z hz => sq_norm_dbar_iteratedDirectionalDeriv_le H n hn w (ball_subset_ball hr.le hz))
    _ = 2 * (n + 1) * (2 ^ n * |K|) ^ 2 * (∫ z in ball z₀ r, ∑ i ∈ Finset.range (n + 1), iteratedFDerivNorm (n - i) f z ^ 2) +
          2 * ∫ z in ball z₀ r, iteratedFDerivNorm n s z ^ 2 := by
        rw [integral_add (hi1.const_mul _) (hi2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (n + 1) * (2 ^ n * |K|) ^ 2 * ((n + 1) * (C1 * M ^ 2)) + 2 * M ^ 2 := by gcongr
    _ = _ := by ring

lemma sq_iteratedFDerivNorm_succ_le_sum {f : ℂ → E} {U : Set ℂ} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedFDerivNorm (n + 1) f z ^ 2 ≤ 2 ^ (n + 1) * ∑ w : Fin (n + 1) → Bool, iteratedFDerivNorm 1 (iteratedDirectionalDeriv n (Fin.tail w) f) z ^ 2 := by
  have h1 : iteratedFDerivNorm (n + 1) f z ≤ ∑ w : Fin (n + 1) → Bool, iteratedFDerivNorm 1 (iteratedDirectionalDeriv n (Fin.tail w) f) z :=
    (iteratedFDerivNorm_le_sum_norm_iteratedDirectionalDeriv hf hU (n + 1) hz).trans (Finset.sum_le_sum (fun w _ => norm_iteratedDirectionalDeriv_succ_le f n w z))
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n + 1) → Bool)))
    (f := fun w => iteratedFDerivNorm 1 (iteratedDirectionalDeriv n (Fin.tail w) f) z)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end

theorem exists_setIntegral_sq_iteratedFDerivNorm_le [Fact DbarInteriorEstimates] (j : ℕ) (K R : ℝ) (n : ℕ) (hn : n ≤ j + 2) : ∀ ρ, 0 < ρ → ρ < R → ∃ C, 0 ≤ C ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] E)
    (z₀ : ℂ) (f s : ℂ → E) (Z : ℂ → E →L[ℝ] E) (M : ℝ), LinearDbarEqOnBall j K R J z₀ f s Z M →
    ∀ k ≤ n, ∫ z in ball z₀ ρ, iteratedFDerivNorm k f z ^ 2 ≤ C * M ^ 2 := by
  induction n with
  | zero =>
    intro ρ _ hR
    refine ⟨1, zero_le_one, ?_⟩
    intro E _ _ _ J z₀ f s Z M H k hk
    obtain rfl : k = 0 := by omega
    simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, one_mul]
    exact (setIntegral_ball_mono_radius H.integrableOn_sq_norm_sol (fun _ _ => sq_nonneg _) hR.le).trans H.integral_sq_norm_sol_le
  | succ n ih =>
    intro ρ h0 hR
    obtain ⟨C1, hC1, h1⟩ := ih (by omega) ((ρ + R) / 2) (by linarith) (by linarith)
    obtain ⟨C2, h2⟩ := (Fact.out : DbarInteriorEstimates) ρ ((ρ + R) / 2) h0 (by linarith)
    set B : ℝ := 2 * (n + 1) * (2 ^ n * |K|) ^ 2 * ((n + 1) * C1) + 2 + C1 with hBdef
    have hB0 : 0 ≤ B := by positivity
    refine ⟨max C1 (2 ^ (n + 1) * (2 ^ (n + 1) * (max C2 0 * B))), by positivity, ?_⟩
    intro E _ _ _ J z₀ f s Z M H k hk
    have hU : IsOpen (ball z₀ R) := isOpen_ball
    have hMsq := sq_nonneg M
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · calc ∫ z in ball z₀ ρ, iteratedFDerivNorm k f z ^ 2 ≤ ∫ z in ball z₀ ((ρ + R) / 2), iteratedFDerivNorm k f z ^ 2 :=
            setIntegral_ball_mono_radius (integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU k) (by linarith)) (fun _ _ => sq_nonneg _) (by linarith)
        _ ≤ C1 * M ^ 2 := h1 E J z₀ f s Z M H k (by omega)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hMsq
    obtain rfl : k = n + 1 := by omega
    have hw : ∀ w : Fin n → Bool, ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 (iteratedDirectionalDeriv n w f) z ^ 2 ≤ max C2 0 * (B * M ^ 2) := by
      intro w
      have hg : ContDiffOn ℝ ∞ (iteratedDirectionalDeriv n w f) (ball z₀ ((ρ + R) / 2)) :=
        (contDiffOn_iteratedDirectionalDeriv H.contDiffOn_sol hU n w).mono (ball_subset_ball (by linarith))
      have hBM : 0 ≤ B * M ^ 2 := by positivity
      have key := (h2 E J H.isOrthogonalComplexStructure z₀ (iteratedDirectionalDeriv n w f) hg (B * M ^ 2) hBM).1 ?_
      · exact key.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBM)
      intro p hp
      rcases hp with rfl | rfl
      · refine ⟨integrableOn_ball_of_continuousOn_ball ((contDiffOn_iteratedDirectionalDeriv H.contDiffOn_sol hU n w).continuousOn.norm.pow 2) (by linarith), ?_⟩
        calc ∫ z in ball z₀ ((ρ + R) / 2), ‖iteratedDirectionalDeriv n w f z‖ ^ 2 ≤ ∫ z in ball z₀ ((ρ + R) / 2), iteratedFDerivNorm n f z ^ 2 :=
              setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball ((contDiffOn_iteratedDirectionalDeriv H.contDiffOn_sol hU n w).continuousOn.norm.pow 2) (by linarith))
                (integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU n) (by linarith)) measurableSet_ball
                (fun z hz => pow_le_pow_left₀ (norm_nonneg _)
                  (norm_iteratedDirectionalDeriv_le H.contDiffOn_sol hU n w (ball_subset_ball (by linarith) hz)) 2)
          _ ≤ C1 * M ^ 2 := h1 E J z₀ f s Z M H n le_rfl
          _ ≤ B * M ^ 2 := mul_le_mul_of_nonneg_right (by
                have : 0 ≤ 2 * ((n : ℝ) + 1) * (2 ^ n * |K|) ^ 2 * ((n + 1) * C1) := by positivity
                linarith) hMsq
      · refine ⟨integrableOn_ball_of_continuousOn_ball (continuousOn_sq_norm_dbar_iteratedDirectionalDeriv J H.contDiffOn_sol hU n w) (by linarith), ?_⟩
        refine (setIntegral_sq_norm_dbar_iteratedDirectionalDeriv_le H n (by omega) ((ρ + R) / 2) (by linarith) C1
          (fun k hk => h1 E J z₀ f s Z M H k (by omega)) w).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hMsq
    have hint : ∀ w : Fin (n + 1) → Bool, IntegrableOn (fun z => iteratedFDerivNorm 1 (iteratedDirectionalDeriv n (Fin.tail w) f) z ^ 2) (ball z₀ ρ) :=
      fun w => integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq (contDiffOn_iteratedDirectionalDeriv H.contDiffOn_sol hU n _) hU 1) hR
    calc ∫ z in ball z₀ ρ, iteratedFDerivNorm (n + 1) f z ^ 2
        ≤ ∫ z in ball z₀ ρ, 2 ^ (n + 1) * ∑ w : Fin (n + 1) → Bool, iteratedFDerivNorm 1 (iteratedDirectionalDeriv n (Fin.tail w) f) z ^ 2 :=
          setIntegral_mono_on (integrableOn_ball_of_continuousOn_ball (continuousOn_iteratedFDerivNorm_sq H.contDiffOn_sol hU (n + 1)) hR)
            ((integrable_finsetSum _ (fun w _ => hint w)).const_mul _) measurableSet_ball
            (fun z hz => sq_iteratedFDerivNorm_succ_le_sum H.contDiffOn_sol hU n (ball_subset_ball hR.le hz))
      _ = 2 ^ (n + 1) * ∫ z in ball z₀ ρ, ∑ w : Fin (n + 1) → Bool, iteratedFDerivNorm 1 (iteratedDirectionalDeriv n (Fin.tail w) f) z ^ 2 :=
          integral_const_mul _ _
      _ ≤ 2 ^ (n + 1) * (2 ^ (n + 1) * (max C2 0 * (B * M ^ 2))) := by
          gcongr
          refine (setIntegral_sum_le_card_mul _ _ (fun w _ => hint w) _ (fun w _ => hw _)).trans (le_of_eq ?_)
          simp
      _ ≤ _ := by
          rw [show (2 : ℝ) ^ (n + 1) * (2 ^ (n + 1) * (max C2 0 * (B * M ^ 2))) =
            2 ^ (n + 1) * (2 ^ (n + 1) * (max C2 0 * B)) * M ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hMsq

end LocalDbarEstimates
end MonopoleEquations
