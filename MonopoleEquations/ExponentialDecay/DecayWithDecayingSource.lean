import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ExpGrowthGapInequality

lemma sliceSqNormIntegral_nonneg {E : Type} [NormedAddCommGroup E] (a : ℂ → E) (s : ℝ) : 0 ≤ sliceSqNormIntegral a s :=
  intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => by positivity)

lemma three_quarters_mul_sub_le_of_gap {N A R D L B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (1 / 2) ^ 2 * N ≤ A) (hR : R ≤ B) (hD : D ≤ B)
    (hL : 4 * A - 6 * √A * √R - 2 * √N * √D ≤ L) : 3 / 4 * N - 25 * B ≤ L := by
  set a := √A with ha
  set e := √B with he
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have haa : a ^ 2 = A := Real.sq_sqrt hA
  have hee : e ^ 2 = B := Real.sq_sqrt hB
  have s1 : √N ≤ 2 * a := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have s2 : √R ≤ e := Real.sqrt_le_sqrt hR
  have s3 : √D ≤ e := Real.sqrt_le_sqrt hD
  have t1 : a * √R ≤ a * e := mul_le_mul_of_nonneg_left s2 ha0
  have t2 : √N * √D ≤ (2 * a) * e :=
    mul_le_mul s1 s3 (Real.sqrt_nonneg _) (by positivity)
  nlinarith [sq_nonneg (a - 5 * e)]

lemma deriv_deriv_const_mul_exp_two_thirds (K : ℝ) : deriv (deriv fun s : ℝ => K * Real.exp (2 * s / 3)) =
    fun s => 4 / 9 * (K * Real.exp (2 * s / 3)) := by
  have h1 : ∀ c : ℝ, ∀ s : ℝ, HasDerivAt (fun s : ℝ => c * Real.exp (2 * s / 3))
      (2 / 3 * (c * Real.exp (2 * s / 3))) s := by
    intro c s
    have h : HasDerivAt (fun s : ℝ => 2 * s / 3) (2 / 3) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).div_const 3
    exact (h.exp.const_mul c).congr_deriv (by ring)
  have d1 : (deriv fun s : ℝ => K * Real.exp (2 * s / 3)) =
      fun s => 2 / 3 * K * Real.exp (2 * s / 3) := by
    funext s
    rw [(h1 K s).deriv]
    ring
  rw [d1]
  funext s
  rw [(h1 (2 / 3 * K) s).deriv]
  ring

end ExpGrowthGapInequality
open ExpGrowthGapInequality

theorem decayWithDecayingSource_holds [Fact CircleNormSqSecondDerivBound] [Fact SecondOrderComparison] : DecayWithDecayingSource := by
  intro E _ _ _ J Y n C₁ f ρ hT hnJ hf hρ hP heq hB hgap
  obtain ⟨hc2, hN2⟩ := (Fact.out : CircleNormSqSecondDerivBound) E J Y n 0 f ρ hT hnJ hf hρ hP heq
  have hC₁ : 0 ≤ C₁ := by
    have h1 := (hB (-2) (by norm_num)).1
    have h0 := sliceSqNormIntegral_nonneg ρ (-2)
    have he := Real.exp_pos (2 * (-2) / 3)
    by_contra h
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 h) he]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 100 * C₁ + sliceSqNormIntegral f (-2) * Real.exp (4 / 3) := ⟨_, rfl⟩
  have hN0 : 0 ≤ sliceSqNormIntegral f (-2) := sliceSqNormIntegral_nonneg f _
  have hK0 : 100 * C₁ ≤ K := by
    have : 0 ≤ sliceSqNormIntegral f (-2) * Real.exp (4 / 3) := mul_nonneg hN0 (Real.exp_pos _).le
    linarith
  have hv : ContDiff ℝ 2 fun s : ℝ => K * Real.exp (2 * s / 3) := by fun_prop
  have key := (Fact.out : SecondOrderComparison) (sliceSqNormIntegral f) (fun s => K * Real.exp (2 * s / 3)) (fun _ => 3 / 4)
    (fun s => 25 * (C₁ * Real.exp (2 * s / 3))) (-2) (1 / 2) (1 / 5) C₁
    (hc2.mono fun s (hs : s ≤ -2) => show s < 0 by linarith) hv.contDiffOn
    (by norm_num) (by norm_num) ?_ ?_
  · exact ⟨K, key⟩
  · intro s hs
    have hs1 : s < -1 := by linarith
    have hs0 : s < 0 := by linarith
    obtain ⟨b1, b2, b3⟩ := hB s hs1
    have he := Real.exp_pos (2 * s / 3)
    refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
    · exact three_quarters_mul_sub_le_of_gap (sliceSqNormIntegral_nonneg _ _) (by positivity) (hgap s hs0) b1 b2 (hN2 s hs0).2
    · rw [deriv_deriv_const_mul_exp_two_thirds]
      have : 100 * C₁ * Real.exp (2 * s / 3) ≤ K * Real.exp (2 * s / 3) :=
        mul_le_mul_of_nonneg_right hK0 he.le
      nlinarith
    · have : 0 ≤ K := by linarith
      positivity
    · have e : -(1 / 5 : ℝ) * s = -(s / 5) := by ring
      rw [e]
      exact b3
  · have e1 : Real.exp (4 / 3) * Real.exp (2 * (-2) / 3) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have he := Real.exp_pos (2 * (-2) / 3 : ℝ)
    show sliceSqNormIntegral f (-2) ≤ K * Real.exp (2 * (-2) / 3)
    have e2 : sliceSqNormIntegral f (-2) * Real.exp (4 / 3) * Real.exp (2 * (-2) / 3) = sliceSqNormIntegral f (-2) := by
      rw [mul_assoc, e1, mul_one]
    rw [hK, add_mul, e2]
    have : 0 ≤ 100 * C₁ * Real.exp (2 * (-2) / 3) := by positivity
    linarith

instance instFactDecayWithDecayingSource [Fact CircleNormSqSecondDerivBound] [Fact SecondOrderComparison] : Fact DecayWithDecayingSource :=
  ⟨decayWithDecayingSource_holds⟩

end MonopoleEquations
