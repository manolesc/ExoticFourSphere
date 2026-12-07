import MonopoleEquations.RadialAndCylinderGauges.IteratedDerivativeL2Bounds
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum
open MonopoleEquations.PlanarFieldEquations

theorem exists_iteratedFDerivNorm_sq_le_mul_rpow (hD : DbarIntegralIdentities) : ∀ j : ℕ, ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (m : ℕ) (C : ℝ),
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (z₀ : ℂ) (f : ℂ → E) (K M : ℝ), 1 ≤ K → 0 ≤ M →
    ContDiffOn ℝ ∞ f (ball z₀ 1) → IteratedFDerivBoundedOn m K f (ball z₀ 1) → ∫ z in ball z₀ 1, ‖f z‖ ^ 2 ≤ M →
    ∀ i ≤ j, iteratedFDerivNorm i f z₀ ^ 2 ≤ C * K ^ 2 * M ^ θ ∨ 1 ≤ M := by
  intro j θ hθ0 hθ1
  set m : ℕ := ⌈((j : ℝ) + 2) / (1 - θ)⌉₊ + 1 with hmdef
  have hθ' : 0 < 1 - θ := by linarith
  have hm : ((j : ℝ) + 2) ≤ (1 - θ) * m := by
    have h1 := Nat.le_ceil (((j : ℝ) + 2) / (1 - θ))
    have h2 : ((⌈((j : ℝ) + 2) / (1 - θ)⌉₊ : ℕ) : ℝ) ≤ m := by
      rw [hmdef]; push_cast; linarith
    rw [div_le_iff₀ hθ'] at h1
    nlinarith
  have hm0 : m ≠ 0 := by omega
  set φ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_iteratedFDeriv_bump_le φ m
  obtain ⟨C1, hC10, hC1⟩ := sq_iteratedFDerivNorm_le_sum_integral_ball
  set V := volume.real (ball (0 : ℂ) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set Bm : ℝ := 2 ^ m * ((Cφ * 2 ^ m) ^ 2 * V) + 1
  have hBm : 1 ≤ Bm := by
    have : 0 ≤ 2 ^ m * ((Cφ * 2 ^ m) ^ 2 * V) := by positivity
    linarith
  refine ⟨m, C1 * (3 * (2 ^ (j + 2) * ((8 : ℝ) ^ (m ^ 2) * Bm))), ?_⟩
  intro E _ _ _ z₀ f K M hK hM hf hCk hL i hi
  by_cases hM1 : 1 ≤ M
  · exact Or.inr hM1
  left
  replace hM1 : M < 1 := lt_of_not_ge hM1
  set g : ℂ → E := fun y => φ (y - z₀) • f y
  have hg : ContDiff ℝ ∞ g := contDiff_bump_smul φ z₀ 1 (by show (1 / 2 : ℝ) < 1; norm_num) f hf
  have hgs : HasCompactSupport g := hasCompactSupport_bump_smul φ z₀ f
  have hgt : tsupport g ⊆ ball z₀ 1 :=
    (tsupport_bump_smul_subset φ z₀ f).trans (closedBall_subset_ball (by show (1 / 2 : ℝ) < 1; norm_num))
  have hDm : ∀ y ∈ ball z₀ 1, ‖iteratedFDeriv ℝ m g y‖ ≤ Cφ * 2 ^ m * K := by
    intro y hy
    refine (norm_iteratedFDeriv_bump_smul_le φ z₀ 1 f hf m Cφ hCφ y hy).trans ?_
    have : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ (m - i) f y‖ ≤
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * K :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hCk (m - i) (by omega) y hy)
        (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at this
    have e : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [e] at this
    calc Cφ * _ ≤ Cφ * (2 ^ m * K) := mul_le_mul_of_nonneg_left this hCφ0
      _ = _ := by ring
  have ham : sqNormIteratedDerivSum g m ≤ Bm * K ^ 2 := by
    refine (sqNormIteratedDerivSum_le_of_norm_iteratedFDeriv_le g hg hgs z₀ hgt m _ hDm).trans ?_
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    calc 2 ^ m * ((Cφ * 2 ^ m * K) ^ 2 * V) = (2 ^ m * ((Cφ * 2 ^ m) ^ 2 * V)) * K ^ 2 := by ring
      _ ≤ Bm * K ^ 2 := by gcongr; linarith
  have hfK : ∀ y ∈ ball z₀ 1, ‖f y‖ ≤ K := fun y hy => by
    have := hCk 0 (Nat.zero_le _) y hy; rwa [norm_iteratedFDeriv_zero] at this
  have hfi : IntegrableOn (fun z => ‖f z‖ ^ 2) (ball z₀ 1) := by
    refine Integrable.mono' (integrableOn_const (C := K ^ 2) measure_ball_lt_top.ne) ?_ ?_
    · exact (hf.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfK y hy) 2
  have ha0 : sqNormIteratedDerivSum g 0 ≤ M := by
    have e : sqNormIteratedDerivSum g 0 = ∫ z, ‖g z‖ ^ 2 := rfl
    have hz : ∀ z, z ∉ ball z₀ 1 → ‖g z‖ ^ 2 = 0 := fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hgt h))]; simp
    rw [e, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine le_trans (setIntegral_mono_on (integrable_norm_sq_of_hasCompactSupport hg.continuous hgs).integrableOn hfi
      measurableSet_ball fun y _ => ?_) hL
    show ‖φ (y - z₀) • f y‖ ^ 2 ≤ ‖f y‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
    have h1 : φ (y - z₀) ≤ 1 := φ.le_one
    have h0 : 0 ≤ φ (y - z₀) := φ.nonneg
    have := norm_nonneg (f y)
    exact pow_le_pow_left₀ (mul_nonneg h0 this) (mul_le_of_le_one_left this h1) 2
  have hlog := pow_le_of_sq_succ_le_eight_mul (sqNormIteratedDerivSum g) (sqNormIteratedDerivSum_nonneg g) (sqNormIteratedDerivSum_succ_sq_le hD g hg hgs)
  set Z : ℝ := (8 : ℝ) ^ (m ^ 2) * Bm * K ^ 2 with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hBm) (one_le_pow₀ hK)
  have hMθ : 0 ≤ M ^ θ := Real.rpow_nonneg hM θ
  have han : ∀ n ≤ j + 2, sqNormIteratedDerivSum g n ≤ Z * M ^ θ := by
    intro n hn
    have hn' : (n : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast hn
    have hnm' : (n : ℝ) ≤ (1 - θ) * m := le_trans hn' hm
    have hnm : n ≤ m := by
      have : (n : ℝ) ≤ m := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact_mod_cast this
    have h1 := hlog n m hnm
    have h8 : (8 : ℝ) ^ (m ^ 2) * sqNormIteratedDerivSum g m ≤ Z := by
      rw [hZ, mul_assoc]; exact mul_le_mul_of_nonneg_left ham (by positivity)
    have h2 : sqNormIteratedDerivSum g 0 ^ (m - n) * ((8 : ℝ) ^ (m ^ 2) * sqNormIteratedDerivSum g m) ^ n ≤ M ^ (m - n) * Z ^ m := by
      have hp : 0 ≤ (8 : ℝ) ^ (m ^ 2) * sqNormIteratedDerivSum g m := mul_nonneg (by positivity) (sqNormIteratedDerivSum_nonneg g m)
      calc sqNormIteratedDerivSum g 0 ^ (m - n) * ((8 : ℝ) ^ (m ^ 2) * sqNormIteratedDerivSum g m) ^ n ≤ M ^ (m - n) * Z ^ n :=
            mul_le_mul (pow_le_pow_left₀ (sqNormIteratedDerivSum_nonneg g 0) ha0 _) (pow_le_pow_left₀ hp h8 _)
              (pow_nonneg hp _) (pow_nonneg hM _)
        _ ≤ M ^ (m - n) * Z ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 hnm) (pow_nonneg hM _)
    have h3 : M ^ (m - n) ≤ (M ^ θ) ^ m := by
      rw [← Real.rpow_mul_natCast hM, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge' hM hM1.le (by positivity)
      rw [Nat.cast_sub hnm]; linarith
    have h4 : sqNormIteratedDerivSum g n ^ m ≤ (Z * M ^ θ) ^ m := by
      calc sqNormIteratedDerivSum g n ^ m ≤ M ^ (m - n) * Z ^ m := h1.trans h2
        _ ≤ (M ^ θ) ^ m * Z ^ m := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (sqNormIteratedDerivSum_nonneg g n) (by positivity) hm0).1 h4
  have hev : g =ᶠ[𝓝 z₀] f := by
    filter_upwards [ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    show φ (y - z₀) • f y = f y
    rw [φ.one_of_mem_closedBall, one_smul]
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact (mem_ball.1 hy).le
  have hgf : iteratedFDeriv ℝ i g z₀ = iteratedFDeriv ℝ i f z₀ := (hev.iteratedFDeriv ℝ i).eq_of_nhds
  have hInt : ∀ n, Integrable (fun z => ‖iteratedFDeriv ℝ n g z‖ ^ 2) := fun n =>
    integrable_norm_sq_of_hasCompactSupport (hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)) (hgs.iteratedFDeriv n)
  have hp1 := hC1 E z₀ g i hg.contDiffOn (fun n _ => (hInt n).integrableOn)
  have hk : ∀ k ∈ Finset.range 3,
      ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (i + k) g z ^ 2 ≤ 2 ^ (j + 2) * (Z * M ^ θ) := by
    intro k hk
    have hk3 := Finset.mem_range.1 hk
    calc ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (i + k) g z ^ 2 ≤ ∫ z, iteratedFDerivNorm (i + k) g z ^ 2 :=
          setIntegral_le_integral (hInt _) (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ 2 ^ (i + k) * sqNormIteratedDerivSum g (i + k) := integral_norm_sq_iteratedFDeriv_le g hg hgs _
      _ ≤ 2 ^ (j + 2) * (Z * M ^ θ) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (han _ (by omega))
            (sqNormIteratedDerivSum_nonneg g _) (by positivity)
  calc iteratedFDerivNorm i f z₀ ^ 2 = iteratedFDerivNorm i g z₀ ^ 2 := by
        show ‖iteratedFDeriv ℝ i f z₀‖ ^ 2 = ‖iteratedFDeriv ℝ i g z₀‖ ^ 2; rw [hgf]
    _ ≤ C1 * ∑ k ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (i + k) g z ^ 2 := hp1
    _ ≤ C1 * ∑ k ∈ Finset.range 3, 2 ^ (j + 2) * (Z * M ^ θ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk) hC10
    _ = C1 * (3 * (2 ^ (j + 2) * ((8 : ℝ) ^ (m ^ 2) * Bm))) * K ^ 2 * M ^ θ := by
        rw [Finset.sum_const, Finset.card_range, hZ]; simp only [nsmul_eq_mul]; push_cast; ring

end MonopoleEquations.PlanarIteratedPartialDerivSum
