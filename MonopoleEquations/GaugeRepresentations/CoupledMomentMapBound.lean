import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.MomentMapProperness
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace DoubletCouplingMomentMapNorm
open DoubletMomentMapLowerBound

theorem firstRep_weightedMomentMapNormSq_doubletCouplings [Fact BifundamentalDoubletFirstRepMomentMapEq] (t₀ t' : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v = matrixEntriesSqSum (bifundamentalMomentFirst (fun i => v (.inl i)) + doubletMomentSp (fun b => v (.inr b)))
      + matrixEntriesSqSum (bifundamentalMomentSecond (fun i => v (.inl i))) / 2 + t₀ * vectorEntriesSqSum (bifundamentalMomentCircle (fun i => v (.inl i)))
      + t' * vectorEntriesSqSum (doubletMomentCircle (fun b => v (.inr b))) := by
  have h := (Fact.out : BifundamentalDoubletFirstRepMomentMapEq) v
  have h1 := fun k => (h k).1
  have h2 := fun k => (h k).2.1
  have h3 := fun k => (h k).2.2.1
  have h4 := fun k => (h k).2.2.2
  simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, matrixEntriesSqSum, vectorEntriesSqSum, h1, h2, h3, h4, Pi.add_apply, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
    id, doubletCouplings, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem secondRep_weightedMomentMapNormSq_doubletCouplings [Fact BifundamentalDoubletSecondRepMomentMapEq] (t₀ t' : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    bifundamentalDoubletSecondRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v = matrixEntriesSqSum (bifundamentalMomentFirst (fun i => v (.inl i)))
      + matrixEntriesSqSum (bifundamentalMomentSecond (fun i => v (.inl i)) + doubletMomentSp (fun b => v (.inr b))) / 2
      + t₀ * vectorEntriesSqSum (bifundamentalMomentCircle (fun i => v (.inl i))) + t' * vectorEntriesSqSum (doubletMomentCircle (fun b => v (.inr b))) := by
  have h := (Fact.out : BifundamentalDoubletSecondRepMomentMapEq) v
  have h1 := fun k => (h k).1
  have h2 := fun k => (h k).2.1
  have h3 := fun k => (h k).2.2.1
  have h4 := fun k => (h k).2.2.2
  simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, matrixEntriesSqSum, vectorEntriesSqSum, h1, h2, h3, h4, Pi.add_apply, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
    id, doubletCouplings, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem bifundamentalRep_weightedMomentMapNormSq_eq [Fact BifundamentalRepMomentMapEq] (t₀ : ℝ) (v : QuaternionInnerProductSpace BifundamentalIndex) :
    bifundamentalRep.weightedMomentMapNormSq (bifundamentalCouplings t₀) v = matrixEntriesSqSum (bifundamentalMomentFirst (fun i => v i)) + matrixEntriesSqSum (bifundamentalMomentSecond (fun i => v i)) / 2
      + t₀ * vectorEntriesSqSum (bifundamentalMomentCircle (fun i => v i)) := by
  have h := (Fact.out : BifundamentalRepMomentMapEq) v
  have h1 := fun k => (h k).1
  have h2 := fun k => (h k).2.1
  have h3 := fun k => (h k).2.2
  simp only [QuaternionicRepresentation.weightedMomentMapNormSq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.sum_univ_one, matrixEntriesSqSum, vectorEntriesSqSum, h1, h2, h3, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
    id, bifundamentalCouplings, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem doubletFirstDefect_nonneg {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 ≤ t') (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    0 ≤ doubletFirstDefect t₀ t' v := by
  unfold doubletFirstDefect
  have := doubletFirstSumOfSquares_nonneg (fun i => v (.inl i)) (fun b => v (.inr b))
  have := mul_nonneg (sub_nonneg.mpr h0) (vectorEntriesSqSum_nonneg (bifundamentalMomentCircle fun i => v (.inl i)))
  have := mul_nonneg (sub_nonneg.mpr h1) (vectorEntriesSqSum_nonneg (doubletMomentCircle fun b => v (.inr b)))
  linarith

end DoubletCouplingMomentMapNorm
open DoubletMomentMapLowerBound DoubletCouplingMomentMapNorm

theorem doubletFirstMomentNormSqDecomp [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] : DoubletFirstMomentNormSqDecomp := by
  intro t₀ t' v
  refine ⟨?_, fun h0 h1 => doubletFirstDefect_nonneg h0 h1 v⟩
  have hs := (Fact.out : BifundamentalDoubletFirstSumOfSquares) (fun i => v (.inl i)) (fun b => v (.inr b))
  rw [firstRep_weightedMomentMapNormSq_doubletCouplings, norm_pow_four_eq]
  unfold doubletFirstDefect
  linarith

instance instFactDoubletFirstMomentNormSqDecomp [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] : Fact DoubletFirstMomentNormSqDecomp := ⟨doubletFirstMomentNormSqDecomp⟩

theorem weightedMomentMapNormSqLowerBounds [Fact BifundamentalRepMomentMapEq] [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] [Fact BifundamentalDoubletSecondSumOfSquares] : WeightedMomentMapNormSqLowerBounds := by
  intro t₀ t' h0
  refine ⟨fun h1 v => ?_, fun v => ?_, fun h1 v => ?_⟩
  · have h := (doubletFirstMomentNormSqDecomp t₀ t' v).1
    have := doubletFirstDefect_nonneg h0 h1 v
    rw [h]; linarith
  · have hs := (Fact.out : BifundamentalDoubletFirstSumOfSquares) (fun i => v i) 0
    rw [doubletMomentSp_zero, doubletMomentCircle_zero, normSqSum_zero, add_zero, add_zero] at hs
    have hn : ‖v‖ ^ 4 = normSqSum (fun i => v i) ^ 2 := by rw [← norm_sq_eq_normSqSum]; ring
    rw [bifundamentalRep_weightedMomentMapNormSq_eq, hn]
    have h2 := mul_nonneg (sub_nonneg.mpr h0) (vectorEntriesSqSum_nonneg (bifundamentalMomentCircle (fun i => v i)))
    have hz : vectorEntriesSqSum (0 : Fin 3 → ℝ) = 0 := by simp [vectorEntriesSqSum]
    have hl := sq_normSqSum_sub_le_doubletFirstSumOfSquares (fun i => v i) 0
    rw [hz] at hs
    rw [normSqSum_zero] at hl
    nlinarith
  · rw [secondRep_weightedMomentMapNormSq_doubletCouplings, norm_pow_four_eq]
    have := sq_normSqSum_add_div_nine_le_momentSum (fun i => v (.inl i)) (fun b => v (.inr b))
    have := mul_nonneg (sub_nonneg.mpr h0) (vectorEntriesSqSum_nonneg (bifundamentalMomentCircle (fun i => v (.inl i))))
    have := vectorEntriesSqSum_nonneg (doubletMomentCircle (fun b => v (.inr b)))
    linarith

instance instFactWeightedMomentMapNormSqLowerBounds
    [Fact BifundamentalRepMomentMapEq] [Fact BifundamentalDoubletFirstRepMomentMapEq] [Fact BifundamentalDoubletSecondRepMomentMapEq] [Fact BifundamentalDoubletFirstSumOfSquares] [Fact BifundamentalDoubletSecondSumOfSquares] : Fact WeightedMomentMapNormSqLowerBounds := ⟨weightedMomentMapNormSqLowerBounds⟩

theorem doubletMomentCircleSqSumFormula : DoubletMomentCircleSqSumFormula := by
  intro x
  simp only [vectorEntriesSqSum, doubletMomentCircle, Fin.sum_univ_three, quaternion_inner_eq_coords, quaternion_norm_sq_eq_coords]
  simp [imaginaryUnits]
  ring

instance instFactDoubletMomentCircleSqSumFormula : Fact DoubletMomentCircleSqSumFormula := ⟨doubletMomentCircleSqSumFormula⟩

end MonopoleEquations
