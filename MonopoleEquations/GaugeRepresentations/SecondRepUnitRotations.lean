import MonopoleEquations.GaugeRepresentations.MomentMapPenaltyStatements
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SecondRepComplexCoordinates

def quaternionOfComplexPair (e : Fin 2 → ℂ) : ℍ := quaternionMk (e 0).re (e 0).im (e 1).re (e 1).im

theorem complexCoords_quaternionOfComplexPair (e : Fin 2 → ℂ) : quaternionComplexCoords (quaternionOfComplexPair e) = e := by
  funext a; fin_cases a <;> apply Complex.ext <;> simp [quaternionComplexCoords, quaternionOfComplexPair]

theorem norm_quaternionOfComplexPair {e : Fin 2 → ℂ} (h : ‖e 0‖ ^ 2 + ‖e 1‖ ^ 2 = 1) : ‖quaternionOfComplexPair e‖ = 1 := by
  apply QuaternionStarNorm.norm_eq_one_of_sum_sq_eq_one
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
  simp only [quaternionOfComplexPair, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK]
  linear_combination h

theorem rightMulStarMatrix_quaternionOfComplexPair_mulVec (e z : Fin 2 → ℂ) :
    (rightMulStarMatrix (quaternionOfComplexPair e)).mulVec z = ![star (e 0) * z 0 + star (e 1) * z 1, -e 1 * z 0 + e 0 * z 1] := by
  funext a; fin_cases a <;> simp [rightMulStarMatrix, complexCoords_quaternionOfComplexPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem exists_real_smul_norm_sq_add_eq_one {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ∃ c : ℝ, ‖(c : ℂ) * w 0‖ ^ 2 + ‖(c : ℂ) * w 1‖ ^ 2 = 1 := by
  have hs : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    by_contra hc
    apply hw; funext a
    have h0 : ‖w 0‖ = 0 := by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖, norm_nonneg (w 0)]
    have h1 : ‖w 1‖ = 0 := by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖, norm_nonneg (w 1)]
    fin_cases a
    · simpa using h0
    · simpa using h1
  refine ⟨(√(‖w 0‖ ^ 2 + ‖w 1‖ ^ 2))⁻¹, ?_⟩
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

theorem exists_unit_rotation_snd_eq_zero_of_complexSymplecticForm_eq_zero (y y' : Fin 2 → ℂ) (h : complexSymplecticForm y y' = 0) :
    ∃ g : ℍ, ‖g‖ = 1 ∧ ((rightMulStarMatrix g).mulVec y) 1 = 0 ∧ ((rightMulStarMatrix g).mulVec y') 1 = 0 := by
  unfold complexSymplecticForm at h
  by_cases hy : y = 0
  · by_cases hy' : y' = 0
    · exact ⟨1, norm_one, by simp [hy], by simp [hy']⟩
    · obtain ⟨c, hc⟩ := exists_real_smul_norm_sq_add_eq_one hy'
      refine ⟨quaternionOfComplexPair fun a => (c : ℂ) * y' a, norm_quaternionOfComplexPair hc, ?_, ?_⟩
      · rw [rightMulStarMatrix_quaternionOfComplexPair_mulVec]; simp [hy]
      · rw [rightMulStarMatrix_quaternionOfComplexPair_mulVec]; simp; ring
  · obtain ⟨c, hc⟩ := exists_real_smul_norm_sq_add_eq_one hy
    refine ⟨quaternionOfComplexPair fun a => (c : ℂ) * y a, norm_quaternionOfComplexPair hc, ?_, ?_⟩
    · rw [rightMulStarMatrix_quaternionOfComplexPair_mulVec]; simp; ring
    · rw [rightMulStarMatrix_quaternionOfComplexPair_mulVec]; simp; linear_combination (c : ℂ) * h

theorem exists_norm_one_sum_mul_star_eq_zero (u : Fin 2 → Fin 3 → ℂ) : ∃ g : ℍ, ‖g‖ = 1 ∧
    ∑ k, ((rightMulStarMatrix g).mulVec (fun a => u a k)) 0 * star (((rightMulStarMatrix g).mulVec (fun a => u a k)) 1) = 0 := by
  set G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun x y => ∑ k, u x k * star (u y k)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' G)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hGw : G.mulVec w = μ • w := by rw [← Matrix.toLin'_apply]; exact hw.apply_eq_smul
  obtain ⟨c, hc⟩ := exists_real_smul_norm_sq_add_eq_one hw.2
  refine ⟨quaternionOfComplexPair fun a => (c : ℂ) * w a, norm_quaternionOfComplexPair hc, ?_⟩
  have h0 := congrFun hGw 0
  have h1 := congrFun hGw 1
  simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have s0 := congrArg star h0
  have s1 := congrArg star h1
  simp only [star_add, star_mul', star_star] at s0 s1
  simp only [rightMulStarMatrix_quaternionOfComplexPair_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_three, star_add, star_mul',
    star_neg, Complex.star_def, Complex.conj_ofReal]
  simp only [← Complex.star_def] at s0 s1 ⊢
  linear_combination ((c : ℂ) * c) * ((-star (w 1)) * s0 + star (w 0) * s1)

theorem false_of_four_pairwise_orthogonal_ne_zero (p : Fin 4 → Fin 3 → ℂ) (hz : ∀ i, p i ≠ 0)
    (ho : ∀ i j, i ≠ j → ∑ k, p j k * star (p i k) = 0) : False := by
  let v : Fin 4 → EuclideanSpace ℂ (Fin 3) := fun i => WithLp.toLp 2 (p i)
  have hli : LinearIndependent ℂ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
    · intro h; apply hz i
      have := congrArg (WithLp.ofLp) h
      simpa [v] using this
    · simp only [v]
      rw [EuclideanSpace.inner_toLp_toLp]
      simpa [dotProduct] using ho i j hij
  have := hli.fintype_card_le_finrank
  simp at this

theorem vectorEntriesSqSum_conjImMatrix_mulVec {p : ℍ} (hp : ‖p‖ = 1) (w : Fin 3 → ℝ) : vectorEntriesSqSum (fun j => ∑ l, conjImMatrix p j l * w l) = vectorEntriesSqSum w := by
  have o := fun b c => QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp b c
  have o00 := o 0 0; have o01 := o 0 1; have o02 := o 0 2
  have o10 := o 1 0; have o11 := o 1 1; have o12 := o 1 2
  have o20 := o 2 0; have o21 := o 2 1; have o22 := o 2 2
  rw [Fin.sum_univ_three, if_pos rfl] at o00 o11 o22
  rw [Fin.sum_univ_three, if_neg (by decide)] at o01 o02 o10 o12 o20 o21
  simp only [vectorEntriesSqSum, Fin.sum_univ_three]
  linear_combination (w 0 * w 0) * o00 + (w 0 * w 1) * o01 + (w 0 * w 2) * o02 + (w 1 * w 0) * o10 +
    (w 1 * w 1) * o11 + (w 1 * w 2) * o12 + (w 2 * w 0) * o20 + (w 2 * w 1) * o21 + (w 2 * w 2) * o22

end SecondRepComplexCoordinates
end MonopoleEquations
