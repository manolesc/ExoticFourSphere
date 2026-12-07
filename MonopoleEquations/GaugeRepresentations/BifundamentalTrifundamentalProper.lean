import MonopoleEquations.GaugeRepresentations.TrifundamentalRankOne
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalRankOneReduction

theorem doubletMomentSp_pair_zero (φ : ℍ) : doubletMomentSp ![φ, 0] = quaternionMomentMatrix φ := by
  funext k j; simp [doubletMomentSp, quaternionMomentMatrix_zero]

theorem doubletMomentCircle_pair_zero (φ : ℍ) : doubletMomentCircle ![φ, 0] = 0 := by
  funext k; simp [doubletMomentCircle]

theorem normSqSum_pair_zero (φ : ℍ) : normSqSum ![φ, 0] = ‖φ‖ ^ 2 := by
  simp [normSqSum, Fin.sum_univ_two]

theorem doubletFirstSumOfSquares_nonneg (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) : 0 ≤ doubletFirstSumOfSquares R x := by
  unfold doubletFirstSumOfSquares vectorEntriesSqSum; positivity

theorem doubletSecondSumOfSquares_nonneg (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) :
    0 ≤ 5 / 9 * (normSqSum R - 5 / 4 * normSqSum x) ^ 2 + (bifundamentalRowNormSq R 0 - bifundamentalRowNormSq R 1) ^ 2 + 4 * bifundamentalRowInner R ^ 2
      + 2 * matrixEntriesSqSum (fun k l => bifundamentalColumnInnerSum R k l - if k = l then normSqSum R / 3 else 0) + 2 * vectorEntriesSqSum (bifundamentalCrossInner R)
      + matrixEntriesSqSum (bifundamentalMomentSecond R + (5 / 6 : ℝ) • doubletMomentSp x) / 4 + 7 / 6 * ∑ a, ∑ b, ‖bifundamentalDoubletProduct R x a b‖ ^ 2 := by
  unfold matrixEntriesSqSum vectorEntriesSqSum; positivity

theorem matrixEntriesSqSum_zero : matrixEntriesSqSum (0 : Fin 3 → Fin 3 → ℝ) = 0 := by simp [matrixEntriesSqSum]
theorem vectorEntriesSqSum_zero : vectorEntriesSqSum (0 : Fin 3 → ℝ) = 0 := by simp [vectorEntriesSqSum]

theorem normSqSum_eq_zero_of_sq_add_nonpos {R : BifundamentalIndex → ℍ} {x : Fin 2 → ℍ} (h : (normSqSum R + normSqSum x) ^ 2 ≤ 0) :
    normSqSum R = 0 ∧ normSqSum x = 0 := by
  have h1 := normSqSum_nonneg R; have h2 := normSqSum_nonneg x
  have : normSqSum R + normSqSum x = 0 := by nlinarith
  constructor <;> linarith

end TrifundamentalRankOneReduction
open TrifundamentalRankOneReduction

theorem bifundamentalTrifundamental_isProperCoords [Fact TrifundamentalMomentThirdZeroDichotomy] [Fact TrifundamentalSwapMomentMaps] [Fact BifundamentalDoubletFirstSumOfSquares] [Fact BifundamentalDoubletSecondSumOfSquares] : BifundamentalTrifundamentalIsProperCoords := by
  intro R A h1 h2 h3 h0
  rcases (Fact.out : TrifundamentalMomentThirdZeroDichotomy) A h3 with ha | hb
  · obtain ⟨t1, t2, t3, hnormSq⟩ := (Fact.out : TrifundamentalSwapMomentMaps) (WithLp.toLp 2 A)
    obtain ⟨χ, e, -, -, hm1, hn⟩ := trifundamentalRankOneOfMomentZero_holds _ (t2.trans ha) (t3.trans h3)
    have hR1 : bifundamentalMomentFirst R = 0 := by simpa [ha] using h1
    have hR2 : bifundamentalMomentSecond R + doubletMomentSp ![χ, 0] = 0 := by rw [doubletMomentSp_pair_zero, ← hm1, t1]; exact h2
    have key := (Fact.out : BifundamentalDoubletSecondSumOfSquares) R ![χ, 0]
    rw [hR1, hR2, h0, doubletMomentCircle_pair_zero] at key
    have hp := doubletSecondSumOfSquares_nonneg R ![χ, 0]
    simp only [matrixEntriesSqSum_zero, vectorEntriesSqSum_zero] at key
    obtain ⟨hR, hx⟩ := normSqSum_eq_zero_of_sq_add_nonpos (R := R) (x := ![χ, 0]) (by nlinarith)
    rw [normSqSum_pair_zero, ← hn, hnormSq] at hx
    exact ⟨eq_zero_of_normSqSum_eq_zero R hR, eq_zero_of_normSqSum_eq_zero A hx⟩
  · obtain ⟨φ, e, -, -, hm1, hn⟩ := trifundamentalRankOneOfMomentZero_holds A hb h3
    have hR1 : bifundamentalMomentFirst R + doubletMomentSp ![φ, 0] = 0 := by rw [doubletMomentSp_pair_zero, ← hm1]; exact h1
    have hR2 : bifundamentalMomentSecond R = 0 := by simpa [hb] using h2
    have key := (Fact.out : BifundamentalDoubletFirstSumOfSquares) R ![φ, 0]
    rw [hR1, hR2, h0, doubletMomentCircle_pair_zero] at key
    have hp := doubletFirstSumOfSquares_nonneg R ![φ, 0]
    simp only [matrixEntriesSqSum_zero, vectorEntriesSqSum_zero] at key
    obtain ⟨hR, hx⟩ := normSqSum_eq_zero_of_sq_add_nonpos (R := R) (x := ![φ, 0]) (by nlinarith)
    rw [normSqSum_pair_zero, ← hn] at hx
    exact ⟨eq_zero_of_normSqSum_eq_zero R hR, eq_zero_of_normSqSum_eq_zero A hx⟩

theorem bifundamentalTrifundamental_isProper [Fact TrifundamentalMomentThirdZeroDichotomy] [Fact TrifundamentalSwapMomentMaps] [Fact BifundamentalDoubletFirstSumOfSquares] [Fact BifundamentalDoubletSecondSumOfSquares] [Fact BifundamentalTrifundamentalRepMomentMapEq] :
    BifundamentalTrifundamentalIsProper := by
  intro v hv
  have H := (Fact.out : BifundamentalTrifundamentalRepMomentMapEq)
  have e1 : bifundamentalMomentFirst (fun i => v (.inl i)) + trifundamentalMomentFirst (fun m => v (.inr m)) = 0 := by
    funext k j; have := (H v k).1 j; rw [hv k] at this; simpa using this.symm
  have e2 : bifundamentalMomentSecond (fun i => v (.inl i)) + trifundamentalMomentSecond (fun m => v (.inr m)) = 0 := by
    funext k j; have := (H v k).2.1 j; rw [hv k] at this; simpa using this.symm
  have e3 : trifundamentalMomentThird (fun m => v (.inr m)) = 0 := by
    funext k j; have := (H v k).2.2.1 j; rw [hv k] at this; simpa using this.symm
  have e0 : bifundamentalMomentCircle (fun i => v (.inl i)) = 0 := by
    funext k; have := (H v k).2.2.2; rw [hv k] at this; simpa using this.symm
  obtain ⟨hR, hA⟩ := bifundamentalTrifundamental_isProperCoords _ _ e1 e2 e3 e0
  refine PiLp.ext fun i => ?_
  rcases i with i | m
  · simpa using congrFun hR i
  · simpa using congrFun hA m

instance instFactBifundamentalTrifundamentalIsProper
    [Fact TrifundamentalMomentThirdZeroDichotomy] [Fact TrifundamentalSwapMomentMaps] [Fact BifundamentalDoubletFirstSumOfSquares] [Fact BifundamentalDoubletSecondSumOfSquares] [Fact BifundamentalTrifundamentalRepMomentMapEq] : Fact BifundamentalTrifundamentalIsProper :=
  ⟨bifundamentalTrifundamental_isProper⟩

end MonopoleEquations
