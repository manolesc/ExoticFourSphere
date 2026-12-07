import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
import MonopoleEquations.GaugeRepresentations.MomentMapFormula
import MonopoleEquations.GaugeRepresentations.FirstRepSumOfSquares
import MonopoleEquations.GaugeRepresentations.CoupledMomentMapBound
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepDefectZeroSet

structure VanishingConditions (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) : Prop where
  doubletMomentCircle_eq_zero : doubletMomentCircle x = 0
  normSqSum_eq_two_mul : normSqSum R = 2 * normSqSum x
  bifundamentalRowNormSq_eq : bifundamentalRowNormSq R 0 = bifundamentalRowNormSq R 1
  bifundamentalRowInner_eq_zero : bifundamentalRowInner R = 0
  bifundamentalCrossInner_eq_zero : bifundamentalCrossInner R = 0
  inner_eq_zero : ∀ i b, ⟪R i, x b⟫ = 0
  bifundamentalRightMomentCircle_eq_zero : bifundamentalRightMomentCircle R = 0

theorem vectorEntriesSqSum_nonneg (w : Fin 3 → ℝ) : 0 ≤ vectorEntriesSqSum w := by unfold vectorEntriesSqSum; positivity

theorem eq_zero_of_vectorEntriesSqSum_eq_zero {w : Fin 3 → ℝ} (h : vectorEntriesSqSum w = 0) : w = 0 := by
  simp only [vectorEntriesSqSum, Fin.sum_univ_three] at h
  have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  funext k; fin_cases k <;> simp [h0, h1, h2]

theorem vanishingConditions_of_doubletFirstDefect_eq_zero {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (h : doubletFirstDefect t₀ t' v = 0) :
    VanishingConditions (fun i => v (.inl i)) (fun b => v (.inr b)) := by
  set R : BifundamentalIndex → ℍ := fun i => v (.inl i)
  set x : Fin 2 → ℍ := fun b => v (.inr b)
  unfold doubletFirstDefect doubletFirstSumOfSquares at h
  have a1 := vectorEntriesSqSum_nonneg (bifundamentalCrossInner R)
  have a2 := vectorEntriesSqSum_nonneg (bifundamentalRightMomentCircle R)
  have a3 := vectorEntriesSqSum_nonneg (bifundamentalMomentCircle R)
  have a4 := vectorEntriesSqSum_nonneg (doubletMomentCircle x)
  have a5 : 0 ≤ ∑ i, ∑ b, ⟪R i, x b⟫ ^ 2 := by positivity
  have a6 := mul_nonneg (sub_nonneg.mpr h0) a3
  have b1 := sq_nonneg (normSqSum R - 2 * normSqSum x)
  have b2 := sq_nonneg (bifundamentalRowNormSq R 0 - bifundamentalRowNormSq R 1)
  have b3 := sq_nonneg (bifundamentalRowInner R)
  have hX : vectorEntriesSqSum (doubletMomentCircle x) = 0 := by nlinarith
  have hg : vectorEntriesSqSum (bifundamentalCrossInner R) = 0 := by nlinarith
  have hn : vectorEntriesSqSum (bifundamentalRightMomentCircle R) = 0 := by nlinarith
  have hs : ∑ i, ∑ b, ⟪R i, x b⟫ ^ 2 = 0 := by nlinarith
  have e1 : (normSqSum R - 2 * normSqSum x) ^ 2 = 0 := by nlinarith
  have e2 : (bifundamentalRowNormSq R 0 - bifundamentalRowNormSq R 1) ^ 2 = 0 := by nlinarith
  have e3 : bifundamentalRowInner R ^ 2 = 0 := by nlinarith
  refine ⟨eq_zero_of_vectorEntriesSqSum_eq_zero hX, ?_, ?_, pow_eq_zero_iff (two_ne_zero) |>.mp e3, eq_zero_of_vectorEntriesSqSum_eq_zero hg, ?_, eq_zero_of_vectorEntriesSqSum_eq_zero hn⟩
  · have := pow_eq_zero_iff (two_ne_zero) |>.mp e1; linarith
  · have := pow_eq_zero_iff (two_ne_zero) |>.mp e2; linarith
  · intro i b
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hs i (Finset.mem_univ _)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by positivity)).mp hi b (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hb

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem doubletFirstDefect_eq (t₀ t' : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : doubletFirstDefect t₀ t' v = bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3 := by
  have := ((Fact.out : DoubletFirstMomentNormSqDecomp) t₀ t' v).1
  linarith

theorem doubletFirstDefect_groupAction (t₀ t' : ℝ) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.groupAction g v) = doubletFirstDefect t₀ t' v := by
  rw [doubletFirstDefect_eq, doubletFirstDefect_eq, bifundamentalDoubletFirstRep_valid.weightedMomentMapNormSq_groupAction hg, bifundamentalDoubletFirstRep_valid.norm_groupAction hg]

theorem doubletFirstDefect_quaternionMul (t₀ t' : ℝ) {p : ℍ} (hp : ‖p‖ = 1) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.quaternionMul p v) = doubletFirstDefect t₀ t' v := by
  rw [doubletFirstDefect_eq, doubletFirstDefect_eq, bifundamentalDoubletFirstRep_valid.weightedMomentMapNormSq_quaternionMul hp, bifundamentalDoubletFirstRep_valid.norm_quaternionMul, hp, one_mul]

theorem firstRep_quaternionMul_apply (p : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul p v i = p * v i := rfl

theorem firstRep_groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) (k : Fin 3) :
    bifundamentalDoubletFirstRep.groupAction g v (.inl (a, k)) =
      ∑ b, ∑ l, (complexMulMatrix (g.2 0) a b * conjImMatrix (g.1 1) k l) • (v (.inl (b, l)) * star (g.1 0)) := by
  show ∑ j, v j * blockDiagonal _ _ (.inl (a, k)) j = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [blockDiagonal, bifundamentalMatrix]

theorem firstRep_groupAction_inr (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) :
    bifundamentalDoubletFirstRep.groupAction g v (.inr b) = ∑ c, complexMulMatrix (g.2 1) b c • (v (.inr c) * star (g.1 0)) := by
  show ∑ j, v j * blockDiagonal _ _ (.inr b) j = _
  rw [Fintype.sum_sum_type]
  simp [blockDiagonal, doubletMatrix]

theorem exists_real_multiple_of_doubletMomentCircle_eq_zero (x : Fin 2 → ℍ) (h : doubletMomentCircle x = 0) :
    ∃ (s : Fin 2 → ℝ) (φ : ℍ), s 0 ^ 2 + s 1 ^ 2 = 1 ∧ ∀ b, x b = s b • φ := by
  have hn := (Fact.out : DoubletMomentCircleSqSumFormula) x
  rw [h] at hn
  have hz : vectorEntriesSqSum (0 : Fin 3 → ℝ) = 0 := by simp [vectorEntriesSqSum]
  rw [hz] at hn
  by_cases h0 : x 0 = 0
  · refine ⟨![0, 1], x 1, by simp, fun b => ?_⟩
    fin_cases b <;> simp [h0]
  · have hp : 0 < ‖x 0‖ ^ 2 := by positivity
    set l := ⟪x 0, x 1⟫ / ‖x 0‖ ^ 2
    have hx1 : x 1 = l • x 0 := by
      have : ‖x 1 - l • x 0‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          real_inner_comm]
        have key : l * ‖x 0‖ ^ 2 = ⟪x 0, x 1⟫ := div_mul_cancel₀ _ hp.ne'
        have hE : (‖x 1‖ ^ 2 - 2 * l * ⟪x 0, x 1⟫ + l ^ 2 * ‖x 0‖ ^ 2) * ‖x 0‖ ^ 2 = 0 := by
          have : (‖x 1‖ ^ 2 - 2 * l * ⟪x 0, x 1⟫ + l ^ 2 * ‖x 0‖ ^ 2) * ‖x 0‖ ^ 2 =
            ‖x 1‖ ^ 2 * ‖x 0‖ ^ 2 - 2 * (l * ‖x 0‖ ^ 2) * ⟪x 0, x 1⟫ + (l * ‖x 0‖ ^ 2) ^ 2 := by ring
          rw [this, key]; nlinarith
        rcases mul_eq_zero.mp hE with h' | h'
        · linarith
        · exact absurd h' hp.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
    set N := Real.sqrt (1 + l ^ 2)
    have hN : 0 < N := Real.sqrt_pos.mpr (by positivity)
    have hN2 : N ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨![1 / N, l / N], N • x 0, ?_, fun b => ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, hN2]
      field_simp
    · fin_cases b
      · simp [smul_smul, hN.ne']
      · simp [smul_smul, hN.ne', hx1]

end FirstRepDefectZeroSet
end MonopoleEquations
