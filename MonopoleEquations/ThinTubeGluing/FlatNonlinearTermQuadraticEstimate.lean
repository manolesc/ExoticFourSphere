import MonopoleEquations.ThinTubeGluing.JetNormSqEstimates
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations

open JetNormSqEstimates DeckPeriodicTubeSolutions in
theorem nonlinearTermQuadraticBound_of_remainder_of_flat [Fact LinearizationErrorBilinearFactorization] [Fact FlatPointwiseJetBound] : LinearizationErrorQuadraticBound := by
  intro W _ _ _ W' _ _ _ K K' U₀ M hN
  obtain ⟨K1, hK1c, hKK1, hK1K'⟩ := exists_compact_between hN.isCompact_inner isOpen_interior hN.subset_interior
  have hN1 : CompactNesting K K1 (interior K') := ⟨hN.isCompact_inner, hK1c, isOpen_interior, hKK1, hK1K'⟩
  obtain ⟨C0, hC0⟩ := (Fact.out : FlatPointwiseJetBound) W K K1 (interior K') 5 hN1
  obtain ⟨Ct, hCt0, hT⟩ := (Fact.out : LinearizationErrorBilinearFactorization) W W' M
  set A := max C0 0 with hAdef
  have hA0 : 0 ≤ A := le_max_right _ _
  set vol := (volume : Measure RealFourSpace).real K with hvoldef
  have hvol : 0 ≤ vol := measureReal_nonneg
  refine ⟨1 / (A + 1), by positivity, 9 * (2 ^ 16) ^ 2 * Ct * (3 * A + A ^ 2 * vol), by positivity, ?_⟩
  intro U N Φ φ hU hKU hNs hΦ hφ hNb hΦb hF
  have hKK' : K ⊆ K' := hN.subset_interior.trans interior_subset
  have hKsU : K ⊆ U := hKK'.trans hKU
  set F := integralJetNormSq K' 9 φ with hFdef
  have hF0 : 0 ≤ F := integralJetNormSq_nonneg _ _ _
  have c9 := continuousOn_jetNormSq hU hφ 9
  have c8 := continuousOn_jetNormSq hU hφ 8
  have hK1F : integralJetNormSq K1 9 φ ≤ F := integralJetNormSq_mono_set 9 φ hN.isCompact_outer (hK1K'.trans interior_subset) (c9.mono hKU)
  set a := A * F with hadef
  have ha0 : 0 ≤ a := mul_nonneg hA0 hF0
  have ha1 : a ≤ 1 := calc A * F ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left hF hA0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hp5 : ∀ x ∈ K, jetNormSq 5 φ x ≤ a := fun x hx => by
    have h := hC0 φ (hφ.mono (interior_subset.trans hKU)) x hx
    calc jetNormSq 5 φ x ≤ C0 * integralJetNormSq K1 (5 + 4) φ := h
      _ ≤ A * integralJetNormSq K1 9 φ := mul_le_mul_of_nonneg_right (le_max_left _ _) (integralJetNormSq_nonneg _ _ _)
      _ ≤ a := mul_le_mul_of_nonneg_left hK1F hA0
  obtain ⟨m, hm, hrem, hbd⟩ := hT U N Φ φ hU hNs hΦ hφ
  set T : RealFourSpace → ℝ := fun x => Ct * ((2 * a + a ^ 2) * jetNormSq 8 φ x + a ^ 2) with hTdef
  have hpt : ∀ x ∈ K, jetNormSq 8 (linearizationError N Φ φ) x ≤ (9 * (2 ^ 16) ^ 2) * T x := by
    intro x hx
    have hxU := hKsU hx
    have hev : linearizationError N Φ φ =ᶠ[𝓝 x] fun y => m y (φ y) (φ y) :=
      Filter.eventually_of_mem (hU.mem_nhds hxU) hrem
    have hj : jetNormSq 8 (linearizationError N Φ φ) x = jetNormSq 8 (fun y => m y (φ y) (φ y)) x := by
      unfold jetNormSq
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    rw [hj]
    have hμ : ∀ i ≤ 8, ‖iteratedFDeriv ℝ i m x‖ ^ 2 ≤ Ct * (1 + jetNormSq i φ x) :=
      hbd x hxU (fun v j hj => hNb x (hKK' hx) v j hj) (fun j hj => hΦb x (hKK' hx) j hj)
        ((jetNormSq_mono (by norm_num) φ x).trans ((hp5 x hx).trans ha1))
    have hT0 : 0 ≤ T x := by
      have := jetNormSq_nonneg 8 φ x
      simp only [hTdef]; positivity
    have hG : ∀ i j l, i + j + l ≤ 8 → ‖iteratedFDeriv ℝ i m x‖ * ‖iteratedFDeriv ℝ j φ x‖ *
        ‖iteratedFDeriv ℝ l φ x‖ ≤ √(T x) := fun i j l h =>
      le_sqrt_of_sq_le (sq_mul_mul_le_of_sq_le (p := fun j => jetNormSq j φ x) ha0 ha1 hCt0
        (fun j => sq_norm_iteratedFDeriv_le_jetNormSq le_rfl φ x) (fun j hj => (jetNormSq_mono hj φ x).trans (hp5 x hx))
        (fun j hj => jetNormSq_mono hj φ x) hμ h)
    have hh : ContDiffOn ℝ ∞ (fun y => m y (φ y)) U := hm.clm_apply hφ
    refine (jetNormSq_le_of_norm_iteratedFDeriv_le (c := 2 ^ 16) hT0 fun n hn => ?_).trans_eq (by norm_num)
    calc ‖iteratedFDeriv ℝ n (fun y => m y (φ y) (φ y)) x‖
        ≤ ∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ) *
            ‖iteratedFDeriv ℝ b (fun y => m y (φ y)) x‖ * ‖iteratedFDeriv ℝ (n - b) φ x‖ :=
          norm_iteratedFDeriv_clm_apply_le hU hxU (f := fun y => m y (φ y)) hh hφ n
      _ ≤ ∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ) *
            (∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * ‖iteratedFDeriv ℝ i m x‖ *
              ‖iteratedFDeriv ℝ (b - i) φ x‖) * ‖iteratedFDeriv ℝ (n - b) φ x‖ :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_clm_apply_le hU hxU hm hφ b) (Nat.cast_nonneg _))
            (norm_nonneg _)
      _ ≤ 2 ^ 16 * √(T x) := sum_choose_mul_le_pow_mul (Real.sqrt_nonneg _) hG hn
  have hc8K : ContinuousOn (jetNormSq 8 φ) K := c8.mono hKsU
  have hI8 : IntegrableOn (jetNormSq 8 φ) K := hc8K.integrableOn_compact hN.isCompact_inner
  have hIc : IntegrableOn (fun _ : RealFourSpace => a ^ 2) K := continuousOn_const.integrableOn_compact hN.isCompact_inner
  have hTc : ContinuousOn T K := by
    simp only [hTdef]
    exact continuousOn_const.mul ((continuousOn_const.mul hc8K).add continuousOn_const)
  have hf8 : integralJetNormSq K 8 φ ≤ F :=
    (integralJetNormSq_mono_set 8 φ hN.isCompact_outer hKK' (c8.mono hKU)).trans
      (integralJetNormSq_mono_order (by norm_num) φ hN.isCompact_outer (c9.mono hKU))
  have hint : ∫ x in K, T x = Ct * ((2 * a + a ^ 2) * integralJetNormSq K 8 φ + vol * a ^ 2) := by
    simp only [hTdef]
    rw [integral_const_mul, integral_add (hI8.const_mul _) hIc, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    rfl
  have hf8' : 0 ≤ integralJetNormSq K 8 φ := integralJetNormSq_nonneg _ _ _
  have i1 : (2 * a + a ^ 2) * integralJetNormSq K 8 φ ≤ 3 * A * F ^ 2 := by
    calc (2 * a + a ^ 2) * integralJetNormSq K 8 φ ≤ (3 * a) * F :=
          mul_le_mul (by nlinarith) hf8 hf8' (by positivity)
      _ = 3 * A * F ^ 2 := by simp only [hadef]; ring
  have i2 : vol * a ^ 2 = A ^ 2 * vol * F ^ 2 := by simp only [hadef]; ring
  calc integralJetNormSq K 8 (linearizationError N Φ φ) ≤ ∫ x in K, (9 * (2 ^ 16) ^ 2) * T x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg _ _ _)
          ((hTc.integrableOn_compact hN.isCompact_inner).const_mul _)
          (ae_restrict_of_forall_mem hN.isCompact_inner.measurableSet hpt)
    _ = (9 * (2 ^ 16) ^ 2) * (Ct * ((2 * a + a ^ 2) * integralJetNormSq K 8 φ + vol * a ^ 2)) := by
        rw [integral_const_mul, hint]
    _ ≤ (9 * (2 ^ 16) ^ 2) * (Ct * ((3 * A + A ^ 2 * vol) * F ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCt0) (by positivity)
        linarith
    _ = _ := by ring

instance instFactNonlinearTermQuadraticBoundOfFlat [Fact LinearizationErrorBilinearFactorization] [Fact FlatPointwiseJetBound] : Fact LinearizationErrorQuadraticBound := ⟨nonlinearTermQuadraticBound_of_remainder_of_flat⟩

end MonopoleEquations
