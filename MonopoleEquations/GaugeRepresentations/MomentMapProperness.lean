import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace DoubletMomentMapLowerBound

theorem norm_sq_eq_sum_norm_sq {ι : Type} [Fintype ι] (v : QuaternionInnerProductSpace ι) : ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℍ) v

theorem norm_sq_eq_normSqSum_inl_add_inr (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    ‖v‖ ^ 2 = normSqSum (fun i => v (.inl i)) + normSqSum (fun b => v (.inr b)) := by
  rw [norm_sq_eq_sum_norm_sq, Fintype.sum_sum_type]; rfl

theorem norm_sq_eq_normSqSum (v : QuaternionInnerProductSpace BifundamentalIndex) : ‖v‖ ^ 2 = normSqSum (fun i => v i) := by
  rw [norm_sq_eq_sum_norm_sq]; rfl

theorem norm_pow_four_eq (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    ‖v‖ ^ 4 = (normSqSum (fun i => v (.inl i)) + normSqSum (fun b => v (.inr b))) ^ 2 := by
  rw [← norm_sq_eq_normSqSum_inl_add_inr]; ring

theorem vectorEntriesSqSum_nonneg (w : Fin 3 → ℝ) : 0 ≤ vectorEntriesSqSum w := by unfold vectorEntriesSqSum; positivity

theorem doubletFirstSumOfSquares_nonneg (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) : 0 ≤ doubletFirstSumOfSquares R x := by
  unfold doubletFirstSumOfSquares
  have := vectorEntriesSqSum_nonneg (bifundamentalCrossInner R); have := vectorEntriesSqSum_nonneg (bifundamentalRightMomentCircle R)
  have : 0 ≤ ∑ i, ∑ b, ⟪R i, x b⟫ ^ 2 := by positivity
  positivity

theorem sq_normSqSum_sub_le_doubletFirstSumOfSquares (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) :
    2 / 3 * (normSqSum R - 2 * normSqSum x) ^ 2 ≤ doubletFirstSumOfSquares R x := by
  unfold doubletFirstSumOfSquares
  have := vectorEntriesSqSum_nonneg (bifundamentalCrossInner R); have := vectorEntriesSqSum_nonneg (bifundamentalRightMomentCircle R)
  have : 0 ≤ ∑ i, ∑ b, ⟪R i, x b⟫ ^ 2 := by positivity
  nlinarith [sq_nonneg (bifundamentalRowNormSq R 0 - bifundamentalRowNormSq R 1), sq_nonneg (bifundamentalRowInner R)]

theorem sq_normSqSum_add_div_nine_le_momentSum [Fact BifundamentalDoubletSecondSumOfSquares] (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) :
    (normSqSum R + normSqSum x) ^ 2 / 9 ≤ matrixEntriesSqSum (bifundamentalMomentFirst R) + matrixEntriesSqSum (bifundamentalMomentSecond R + doubletMomentSp x) / 2 + vectorEntriesSqSum (bifundamentalMomentCircle R)
      + 47 / 72 * vectorEntriesSqSum (doubletMomentCircle x) := by
  have hs := (Fact.out : BifundamentalDoubletSecondSumOfSquares) R x
  rw [← sub_nonneg, hs]
  simp only [matrixEntriesSqSum, vectorEntriesSqSum]
  positivity

theorem isProper_of_norm_pow_four_le {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 4 ≤ P.weightedMomentMapNormSq t v) : P.IsProper := by
  intro v hv
  have h0 : P.weightedMomentMapNormSq t v = 0 := by simp [QuaternionicRepresentation.weightedMomentMapNormSq, hv]
  have := h v
  rw [h0] at this
  have h4 : ‖v‖ ^ 4 ≤ 0 := by nlinarith [pow_nonneg (norm_nonneg v) 4]
  have : ‖v‖ = 0 := by
    by_contra hne
    have := pow_pos (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)) 4
    linarith
  exact norm_eq_zero.mp this

theorem normSqSum_zero {ι : Type} [Fintype ι] : normSqSum (0 : ι → ℍ) = 0 := by simp [normSqSum]
theorem doubletMomentSp_zero : doubletMomentSp 0 = 0 := by ext k j; simp [doubletMomentSp, quaternionMomentMatrix]
theorem doubletMomentCircle_zero : doubletMomentCircle 0 = 0 := by ext k; simp [doubletMomentCircle]

theorem firstRep_weightedMomentMapNormSq_eq [Fact BifundamentalDoubletFirstRepMomentMapEq] (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    bifundamentalDoubletFirstRep.weightedMomentMapNormSq doubletCouplingsTwoThree v = matrixEntriesSqSum (bifundamentalMomentFirst (fun i => v (.inl i)) + doubletMomentSp (fun b => v (.inr b)))
      + matrixEntriesSqSum (bifundamentalMomentSecond (fun i => v (.inl i))) / 2 + 2 * vectorEntriesSqSum (bifundamentalMomentCircle (fun i => v (.inl i)))
      + 3 * vectorEntriesSqSum (doubletMomentCircle (fun b => v (.inr b))) := by
  have h := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) v
  have h1 := fun k => (h k).1
  have h2 := fun k => (h k).2.1
  have h3 := fun k => (h k).2.2.1
  have h4 := fun k => (h k).2.2.2
  simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, matrixEntriesSqSum, vectorEntriesSqSum, h1, h2, h3, h4, Pi.add_apply, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
    id, doubletCouplingsTwoThree, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem secondRep_weightedMomentMapNormSq_eq [Fact BifundamentalDoubletSecondRepMomentMapEq] (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    bifundamentalDoubletSecondRep.weightedMomentMapNormSq doubletCouplingsTwoThree v = matrixEntriesSqSum (bifundamentalMomentFirst (fun i => v (.inl i)))
      + matrixEntriesSqSum (bifundamentalMomentSecond (fun i => v (.inl i)) + doubletMomentSp (fun b => v (.inr b))) / 2
      + 2 * vectorEntriesSqSum (bifundamentalMomentCircle (fun i => v (.inl i))) + 3 * vectorEntriesSqSum (doubletMomentCircle (fun b => v (.inr b))) := by
  have h := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) v
  have h1 := fun k => (h k).1
  have h2 := fun k => (h k).2.1
  have h3 := fun k => (h k).2.2.1
  have h4 := fun k => (h k).2.2.2
  simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, matrixEntriesSqSum, vectorEntriesSqSum, h1, h2, h3, h4, Pi.add_apply, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
    id, doubletCouplingsTwoThree, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end DoubletMomentMapLowerBound
open DoubletMomentMapLowerBound

theorem bifundamentalDoubletFirstMomentMapDefect [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] : BifundamentalDoubletFirstMomentMapDefect := by
  intro v
  have hs := (Fact.out : BifundamentalDoubletFirstSumOfSquares) (fun i => v (.inl i)) (fun b => v (.inr b))
  rw [firstRep_weightedMomentMapNormSq_eq, norm_pow_four_eq]
  unfold doubletFirstDefectDensity
  linarith

theorem bifundamentalDoubletFirstMomentMapLowerBound [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] : BifundamentalDoubletFirstMomentMapLowerBound := by
  intro v
  rw [bifundamentalDoubletFirstMomentMapDefect v]
  have := doubletFirstSumOfSquares_nonneg (fun i => v (.inl i)) (fun b => v (.inr b))
  have := vectorEntriesSqSum_nonneg (bifundamentalMomentCircle (fun i => v (.inl i)))
  have := vectorEntriesSqSum_nonneg (doubletMomentCircle (fun b => v (.inr b)))
  unfold doubletFirstDefectDensity; linarith

theorem bifundamentalDoubletSecondMomentMapLowerBound [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalDoubletSecondSumOfSquares] : BifundamentalDoubletSecondMomentMapLowerBound := by
  intro v
  rw [secondRep_weightedMomentMapNormSq_eq, norm_pow_four_eq]
  have := sq_normSqSum_add_div_nine_le_momentSum (fun i => v (.inl i)) (fun b => v (.inr b))
  have := vectorEntriesSqSum_nonneg (bifundamentalMomentCircle (fun i => v (.inl i)))
  have := vectorEntriesSqSum_nonneg (doubletMomentCircle (fun b => v (.inr b)))
  linarith

theorem bifundamentalDoubletFirstIsProper [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] : BifundamentalDoubletFirstIsProper :=
  isProper_of_norm_pow_four_le bifundamentalDoubletFirstRep (t := doubletCouplingsTwoThree) (by norm_num : (0 : ℝ) < 1 / 3) bifundamentalDoubletFirstMomentMapLowerBound

instance instFactBifundamentalDoubletFirstIsProper [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] : Fact BifundamentalDoubletFirstIsProper :=
  ⟨bifundamentalDoubletFirstIsProper⟩

theorem bifundamentalDoubletSecondIsProper [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalDoubletSecondSumOfSquares] : BifundamentalDoubletSecondIsProper :=
  isProper_of_norm_pow_four_le bifundamentalDoubletSecondRep (t := doubletCouplingsTwoThree) (by norm_num : (0 : ℝ) < 1 / 9) bifundamentalDoubletSecondMomentMapLowerBound

instance instFactBifundamentalDoubletSecondIsProper [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalDoubletSecondSumOfSquares] : Fact BifundamentalDoubletSecondIsProper :=
  ⟨bifundamentalDoubletSecondIsProper⟩

end MonopoleEquations
