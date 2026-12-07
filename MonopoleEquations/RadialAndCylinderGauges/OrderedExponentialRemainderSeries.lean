import MonopoleEquations.RadialAndCylinderGauges.OrderedExponentialIteratedDerivBounds
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LeftRayOrderedExponential

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormOneClass R]

def orderedExponentialTail (A : ℂ → R) (w : ℂ) : R := ∑' n, orderedExponentialTerm A (n + 1) w

lemma exp_nat_mul_le_exp_pow {ε S y : ℝ} (hε : 0 < ε) (hy : y ≤ S) (n : ℕ) :
    Real.exp ((n : ℝ) * ε * y) ≤ Real.exp (ε * S) ^ n := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  calc (n : ℝ) * ε * y ≤ n * ε * S := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = n * (ε * S) := by ring

lemma exp_succ_mul_le_mul_exp_pow {ε S y : ℝ} (hε : 0 < ε) (hy : y ≤ S) (n : ℕ) :
    Real.exp (((n + 1 : ℕ) : ℝ) * ε * y) ≤
      Real.exp (ε * y) * Real.exp (-(ε * S)) * Real.exp (ε * S) ^ (n + 1) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : (n : ℝ) * ε * y ≤ n * ε * S := mul_le_mul_of_nonneg_left hy (by positivity)
  push_cast; nlinarith

lemma summable_pow_succ_div_factorial (x : ℝ) : Summable fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ) :=
  (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial x)

variable {U : Set ℂ} {ε S : ℝ} {A : ℂ → R} {K : ℕ → ℝ}

theorem contDiffOn_orderedExponentialTail_and_bounds (hU : IsOpen U) (hc : Convex ℝ U) (hL : IsClosedUnderLeftTranslation U) (hS : ∀ x ∈ U, x.re ≤ S)
    (hε : 0 < ε) (hA : ContDiffOn ℝ ∞ A U)
    (hK : ∀ j, ∀ x ∈ U, ‖iteratedFDeriv ℝ j A x‖ ≤ K j * Real.exp (ε * x.re)) :
    ContDiffOn ℝ ∞ (orderedExponentialTail A) U ∧ (∀ x ∈ U, fderiv ℝ (orderedExponentialTail A) x 1 = (1 + orderedExponentialTail A x) * A x) ∧
      ∀ j, ∃ C, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (orderedExponentialTail A) x‖ ≤ C * Real.exp (ε * x.re) := by
  have hp : IsPreconnected U := hc.isPreconnected
  have hP := contDiffOn_orderedExponentialTerm_and_norm_le hU hL hε hA hK
  set v : ℕ → ℕ → ℝ := fun k n => (scaledBound ε K k * Real.exp (ε * S)) ^ (n + 1) / ((n + 1).factorial : ℝ)
    with hv_def
  have hv : ∀ k, Summable (v k) := fun k => summable_pow_succ_div_factorial _
  have hf : ∀ n, ContDiffOn ℝ ∞ (orderedExponentialTerm A (n + 1)) U := fun n => (hP (n + 1)).1
  have hpb : ∀ k n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (orderedExponentialTerm A (n + 1)) x‖ ≤
      scaledBound ε K k ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * ε * x.re) :=
    fun k n x hx => (hP (n + 1)).2 k x hx
  have hb : ∀ k n, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (orderedExponentialTerm A (n + 1)) x‖ ≤ v k n := by
    intro k n x hx
    refine (hpb k n x hx).trans ?_
    show _ ≤ (scaledBound ε K k * Real.exp (ε * S)) ^ (n + 1) / ((n + 1).factorial : ℝ)
    rw [mul_pow, mul_div_right_comm]
    have := scaledBound_nonneg hε K k
    gcongr
    exact exp_nat_mul_le_exp_pow hε (hS x hx) (n + 1)
  have hT := fun k => contDiffOn_tsum_and_iteratedFDeriv_tsum k (fun n => orderedExponentialTerm A (n + 1)) v hU hp hf hv hb
  refine ⟨contDiffOn_infty.2 fun k => (hT k).1, fun x hx => ?_, fun j => ?_⟩
  · have hd := hasFDerivAt_tsum_of_summable_iteratedFDeriv_bound hU hp hf hv hb hx
    have hsum : Summable fun n => fderiv ℝ (orderedExponentialTerm A (n + 1)) x :=
      .of_norm_bounded (hv 1) fun n => by rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact hb 1 n x hx
    have hpic : Summable fun n => orderedExponentialTerm A n x := by
      refine .of_norm_bounded (Real.summable_pow_div_factorial (scaledBound ε K 0 * Real.exp (ε * S)))
        fun n => ?_
      have := (hP n).2 0 x hx
      rw [norm_iteratedFDeriv_zero] at this
      refine this.trans ?_
      rw [mul_pow, mul_div_right_comm]
      have := scaledBound_nonneg hε K 0
      gcongr
      exact exp_nat_mul_le_exp_pow hε (hS x hx) n
    have hterm : ∀ n, fderiv ℝ (orderedExponentialTerm A (n + 1)) x 1 = orderedExponentialTerm A n x * A x := by
      intro n
      have hm := norm_iteratedFDeriv_orderedExponentialTerm_mul_le hU hε hA hK (hP n).1 (hP n).2
      have hκ : (0:ℝ) < ((n + 1 : ℕ) : ℝ) * ε := by positivity
      exact fderiv_leftRayIntegral_apply_one hU hL hκ ((hP n).1.mul hA)
        (fun y hy => by simpa [norm_iteratedFDeriv_zero] using hm 0 y hy)
        (fun y hy => by rw [norm_fderiv_eq_norm_iteratedFDeriv_one]; exact hm 1 y hy) hx
    show fderiv ℝ (fun w => ∑' n, orderedExponentialTerm A (n + 1) w) x 1 = (1 + ∑' n, orderedExponentialTerm A (n + 1) x) * A x
    have happ := (ContinuousLinearMap.apply ℝ R (1:ℂ)).map_tsum hsum
    simp only [ContinuousLinearMap.apply_apply] at happ
    rw [hd.fderiv, happ, tsum_congr hterm, hpic.tsum_mul_right, hpic.tsum_eq_zero_add]
    rfl
  · refine ⟨Real.exp (-(ε * S)) * ∑' n, v j n, fun x hx => ?_⟩
    show ‖iteratedFDeriv ℝ j (fun x => ∑' (i : ℕ), orderedExponentialTerm A (i + 1) x) x‖ ≤ _
    rw [(hT j).2 x hx]
    have hhs := ((hv j).hasSum).mul_left (Real.exp (ε * x.re) * Real.exp (-(ε * S)))
    refine (tsum_of_norm_bounded hhs fun n => ?_).trans (le_of_eq (by ring))
    refine (hpb j n x hx).trans ?_
    show _ ≤ Real.exp (ε * x.re) * Real.exp (-(ε * S)) *
      ((scaledBound ε K j * Real.exp (ε * S)) ^ (n + 1) / ((n + 1).factorial : ℝ))
    rw [mul_pow, mul_div_right_comm]
    have := scaledBound_nonneg hε K j
    have h2 := exp_succ_mul_le_mul_exp_pow hε (hS x hx) n
    calc scaledBound ε K j ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * ε * x.re)
        ≤ scaledBound ε K j ^ (n + 1) / ((n + 1).factorial : ℝ) *
          (Real.exp (ε * x.re) * Real.exp (-(ε * S)) * Real.exp (ε * S) ^ (n + 1)) := by gcongr
      _ = _ := by ring

end LeftRayOrderedExponential
end MonopoleEquations
