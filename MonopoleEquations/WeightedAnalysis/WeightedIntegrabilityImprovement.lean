import MonopoleEquations.WeightedAnalysis.DecayIndexImprovement
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane WeightedIntegrabilityImprovement

theorem decayImprovement_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact ScaledJetPointwiseBound]
    [Fact WeightedEllipticEstimate] : DecayImprovement := by
  intro W _ _ _ W' _ _ _ σ γ B hC hB hCo f p₀ hf heq hi hg
  have part1 : ∀ k : ℕ, Integrable (weightedNormIntegrand p₀ k f) := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih => exact integrable_weightedNormIntegrand_succ_of_sub_one hC hB hCo hf heq hg p₀ k (integrable_weightedNormIntegrand_of_le (by linarith) le_rfl hf ih)
  have hgood : ∀ m k : ℕ, Integrable (weightedNormIntegrand (p₀ + m) k f) := by
    intro m
    induction m with
    | zero => simpa using part1
    | succ m ih =>
      have hs : ∀ k : ℕ, Integrable (weightedNormIntegrand (p₀ + ((m + 1 : ℕ) : ℝ)) (k + 1) f) := fun k =>
        integrable_weightedNormIntegrand_succ_of_sub_one hC hB hCo hf heq hg _ k (by
          rw [show p₀ + ((m + 1 : ℕ) : ℝ) - 1 = p₀ + m by push_cast; ring]; exact ih k)
      intro k
      cases k with
      | zero => exact integrable_weightedNormIntegrand_of_le le_rfl (Nat.zero_le 1) hf (hs 0)
      | succ k => exact hs k
  intro p
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C, hCL⟩ := ((Fact.out : ScaledJetPointwiseBound) W k).2 (-p)
  obtain ⟨m, hm⟩ := exists_nat_ge (-p - p₀)
  have hI : Integrable (weightedNormIntegrand (-p) (k + 4) f) := integrable_weightedNormIntegrand_of_le (by linarith) le_rfl hf (hgood m (k + 4))
  refine ⟨C * weightedNormSq (-p) (k + 4) f, fun z hz => ?_⟩
  have h1 := hCL f hf hI z hz
  have hh : slowWeight z ^ (2 * -p) * slowWeight z ^ (2 * p) = 1 := by
    rw [← Real.rpow_add (slowWeight_pos z)]; simp
  calc scaledJetNormSq k f z = slowWeight z ^ (2 * -p) * scaledJetNormSq k f z * slowWeight z ^ (2 * p) := by
        rw [mul_right_comm, hh, one_mul]
    _ ≤ C * weightedNormSq (-p) (k + 4) f * slowWeight z ^ (2 * p) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (slowWeight_pos z).le _)

instance instFactWeightImprovement
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact ScaledJetPointwiseBound]
    [Fact WeightedEllipticEstimate] : Fact DecayImprovement := ⟨decayImprovement_holds⟩

end MonopoleEquations
