import MonopoleEquations.RadialAndCylinderGauges.HalfCylinderConvergenceToConstant
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations HalfCylinderDbarDecay

theorem expBoundSubConstOfDbarBound_of_circleMeanDeviationL2Decay [Fact CircleMeanDeviationL2Decay] [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact LeftHalfPlaneExpBoundCalculus] : ExpBoundSubConstOfDbarBound := by
  intro E _ _ _ J hJ f a β s₀ s₁ C C' ha hβ hβ1 hs hsm hper hC hC'
  have hf : HalfCylinderDbarHypotheses J a β s₀ s₁ f := ⟨hsm, hper, ⟨C, hC⟩, ⟨C', hC'⟩⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_derivAlongReal_derivAlongImag_le_exp J hJ ha hβ hβ1 hs hf
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinc : ∀ x y : ℝ, x ≤ y → y ≤ s₀ → ‖f y - f x‖ ≤ K / β * Real.exp (β * y) :=
    fun x y hxy hy => norm_sub_ofReal_le_div_mul_exp hsm hs hβ hK0 (fun w hw => (hK w hw).1) hxy hy
  set u : ℕ → E := fun n => f ((s₀ - n : ℝ) : ℂ) with hu_def
  have hb : Tendsto (fun N : ℕ => 2 * (K / β * Real.exp (β * (s₀ - N)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => s₀ - (N : ℝ)) atTop atBot :=
      tendsto_atBot_add_const_left _ s₀ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h2 := Real.tendsto_exp_atBot.comp (h1.const_mul_atBot hβ)
    have h3 := (h2.const_mul (K / β)).const_mul 2
    simpa using h3
  have hcs : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) hb
    have hn' : (s₀ - n : ℝ) ≤ s₀ - N := by linarith [(by exact_mod_cast hn : (N : ℝ) ≤ n)]
    have hm' : (s₀ - m : ℝ) ≤ s₀ - N := by linarith [(by exact_mod_cast hm : (N : ℝ) ≤ m)]
    have hN : (s₀ - N : ℝ) ≤ s₀ := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [dist_eq_norm]
    have e : u n - u m = (f ((s₀ - N : ℝ) : ℂ) - u m) - (f ((s₀ - N : ℝ) : ℂ) - u n) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := add_le_add (hinc _ _ hm' hN) (hinc _ _ hn' hN)
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcs
  have hlim : ∀ y : ℝ, y ≤ s₀ → ‖f y - c‖ ≤ K / β * Real.exp (β * y) := by
    intro y hy
    have ht : Tendsto (fun n => ‖f y - u n‖) atTop (𝓝 ‖f y - c‖) := (tendsto_const_nhds.sub hc).norm
    obtain ⟨N, hN⟩ := exists_nat_ge (s₀ - y)
    refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun n hn => hinc _ _ ?_ hy⟩)
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  choose Kj hKj using fun j => exists_iteratedFDerivNorm_derivAlong_le_exp J hJ ha hβ hβ1 hs j f hf
  refine ⟨c, fun j => if j = 0 then 2 * Real.pi * K + K / β else Kj (j - 1) + Kj (j - 1), ?_⟩
  intro j w hw
  cases j with
  | zero =>
    simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
    have h1 := norm_sub_re_le_of_derivAlongImag_bound hsm hper hs (fun w hw => (hK w hw).2) hw
    have h2 := hlim w.re hw
    calc ‖f w - c‖ ≤ ‖f w - f w.re‖ + ‖f w.re - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * Real.pi * (K * Real.exp (β * w.re)) + K / β * Real.exp (β * w.re) := add_le_add h1 h2
      _ = (2 * Real.pi * K + K / β) * Real.exp (β * w.re) := by ring
  | succ j =>
    have e : iteratedFDerivNorm (j + 1) (fun w => f w - c) w = iteratedFDerivNorm (j + 1) f w := by
      simp only [iteratedFDerivNorm]
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ (fun w => f w - c) = fderiv ℝ f from funext fun y => fderiv_sub_const c]
    rw [e]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    have hw' : w ∈ {w : ℂ | w.re < s₁} := lt_of_le_of_lt hw hs
    calc iteratedFDerivNorm (j + 1) f w ≤ iteratedFDerivNorm j (derivAlongReal f) w + iteratedFDerivNorm j (derivAlongImag f) w := iteratedFDerivNorm_succ_le hsm (isOpen_setOf_re_lt s₁) j hw'
      _ ≤ Kj j * Real.exp (β * w.re) + Kj j * Real.exp (β * w.re) := add_le_add (hKj j w hw).1 (hKj j w hw).2
      _ = (Kj j + Kj j) * Real.exp (β * w.re) := by ring

instance instFactExpBoundSubConstOfDbarBound [Fact CircleMeanDeviationL2Decay] [Fact PeriodicMeanZeroL2DerivBoundAndSupBound] [Fact LeftHalfPlaneExpBoundCalculus] :
    Fact ExpBoundSubConstOfDbarBound := ⟨expBoundSubConstOfDbarBound_of_circleMeanDeviationL2Decay⟩

end MonopoleEquations
