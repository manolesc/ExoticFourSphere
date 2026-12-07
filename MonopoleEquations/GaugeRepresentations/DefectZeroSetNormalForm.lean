import MonopoleEquations.GaugeRepresentations.DefectZeroSetDiagonalization
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepDefectZeroSet

theorem exists_unitary_groupAction_doublet_eq_nonneg_zero {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (hq : doubletFirstDefect t₀ t' v = 0) :
    ∃ (g1 : GaugeAmbientAlgebra 2 2) (c : ℝ), g1 ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ 0 ≤ c ∧
      ∀ b, bifundamentalDoubletFirstRep.groupAction g1 v (.inr b) = ![(c : ℍ), 0] b := by
  have V := vanishingConditions_of_doubletFirstDefect_eq_zero h0 h1 v hq
  obtain ⟨s, φ, hs, hx⟩ := exists_real_multiple_of_doubletMomentCircle_eq_zero _ V.doubletMomentCircle_eq_zero
  obtain ⟨f, cc, hcc, hf, hφ⟩ : ∃ (f : ℍ) (cc : ℝ), 0 ≤ cc ∧ ‖f‖ = 1 ∧ φ = cc • f := by
    by_cases h : φ = 0
    · exact ⟨1, 0, le_rfl, by simp, by simp [h]⟩
    · refine ⟨‖φ‖⁻¹ • φ, ‖φ‖, norm_nonneg _, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  have hff : f * star f = 1 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm f).mpr hf
  refine ⟨(![f, 1], ![1, ⟨s 0, -s 1⟩]), cc, ?_, hcc, fun b => ?_⟩
  · rw [mem_unitary_iff]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a <;> simp [hf]
    · fin_cases b
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [Complex.norm_def, Complex.normSq_mk]
        rw [show s 0 * s 0 + -s 1 * -s 1 = 1 by nlinarith, Real.sqrt_one]
  · rw [firstRep_groupAction_inr]
    show ∑ c, complexMulMatrix ⟨s 0, -s 1⟩ b c • (v (.inr c) * star f) = _
    have hxb : ∀ c, v (.inr c) * star f = (s c * cc : ℝ) • (1 : ℍ) := by
      intro c
      rw [show v (.inr c) = s c • φ from hx c, hφ, smul_smul, smul_mul_assoc, hff]
    simp only [hxb, smul_smul, Fin.sum_univ_two]
    fin_cases b
    · ext <;> simp [complexMulMatrix]
      linear_combination cc * hs
    · ext <;> simp [complexMulMatrix] <;> ring

end FirstRepDefectZeroSet
open FirstRepDefectZeroSet

theorem defectZeroSet_normalForm [Fact SimultaneousRotationDiagonalizable] [Fact ConjImMatrixSurjective] : DefectZeroSetNormalForm := by
  intro t₀ t' v h0 h1 hq
  obtain ⟨g1, c, hg1, hc, hx1⟩ := exists_unitary_groupAction_doublet_eq_nonneg_zero h0 h1 v hq
  set w1 := bifundamentalDoubletFirstRep.groupAction g1 v with hw1d
  have hw1 : doubletFirstDefect t₀ t' w1 = 0 := by rw [hw1d, doubletFirstDefect_groupAction _ _ hg1, hq]
  have hvan := vanishingConditions_of_doubletFirstDefect_eq_zero h0 h1 w1 hw1
  set R1 : BifundamentalIndex → ℍ := fun i => w1 (.inl i) with hR1
  have hre : ∀ i, (R1 i).re = 0 := by
    intro i
    by_cases hc0 : c = 0
    · have hn := hvan.normSqSum_eq_two_mul
      have hz : normSqSum (fun b => w1 (.inr b)) = 0 := by
        simp [normSqSum, Fin.sum_univ_two, hx1, hc0]
      rw [hz, mul_zero] at hn
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hn i (Finset.mem_univ _)
      have : R1 i = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
      rw [this]; rfl
    · have ho := hvan.inner_eq_zero i 0
      simp only [hx1, quaternion_inner_eq_coords] at ho
      simp at ho
      rcases ho with h | h
      · exact h
      · exact absurd h hc0
  obtain ⟨O, O', hO, hOd, hO', hO'd, hD0, hD1⟩ :=
    (Fact.out : SimultaneousRotationDiagonalizable) (imCoordsMatrix R1 0) (imCoordsMatrix R1 1) (isSymm_transpose_mul_of_bifundamentalCrossInner_eq_zero R1 hre hvan.bifundamentalCrossInner_eq_zero) (isSymm_mul_transpose_of_bifundamentalRightMomentCircle_eq_zero R1 hre hvan.bifundamentalRightMomentCircle_eq_zero)
  obtain ⟨p, hp, hpO⟩ := (Fact.out : ConjImMatrixSurjective) O hO hOd
  obtain ⟨g2, hg2, hg2O⟩ := (Fact.out : ConjImMatrixSurjective) O' hO' hO'd
  have hpM : Matrix.of (conjImMatrix p) = O := by ext k l; simp [hpO]
  have hg2M : Matrix.of (conjImMatrix g2) = O' := by ext k l; simp [hg2O]
  have hg3 : ((![p, g2], 1) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    rw [mem_unitary_iff]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a <;> simp [hp, hg2]
    · simp
  set d : Fin 2 → Fin 3 → ℝ := fun a k => (O * imCoordsMatrix R1 a * O'.transpose) k k with hd
  have hps : p * star p = 1 := (QuaternionStarNorm.quaternion_mul_star_self_eq_one_iff_norm p).mpr hp
  have hfin : bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction ((![p, g2], 1) : GaugeAmbientAlgebra 2 2) w1) = firstRepNormalForm c d := by
    ext1 i
    rcases i with ⟨a, k⟩ | b
    · rw [firstRep_quaternionMul_apply, firstRep_groupAction_circle_one_inl, firstRepNormalForm_inl]
      rw [mul_sum_conjImMatrix_smul_mul_star p g2 (imCoordsMatrix R1 a) (fun l => w1 (.inl (a, l))) (fun l => eq_sum_imCoords_smul_of_re_eq_zero _ (hre (a, l))) k,
        hpM, hg2M]
      fin_cases a
      · exact sum_smul_imaginaryUnits_of_isDiag _ hD0 k
      · exact sum_smul_imaginaryUnits_of_isDiag _ hD1 k
    · rw [firstRep_quaternionMul_apply, firstRep_groupAction_circle_one_inr, firstRepNormalForm_inr, hx1]
      fin_cases b
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [Quaternion.coe_commutes, ← mul_assoc, hps, one_mul]
      · simp
  have hqf : doubletFirstDefect t₀ t' (firstRepNormalForm c d) = 0 := by rw [← hfin, doubletFirstDefect_quaternionMul _ _ hp, doubletFirstDefect_groupAction _ _ hg3, hw1]
  obtain ⟨e0, e1, e2⟩ := firstRepNormalForm_rows_orthogonal_of_vanishingConditions c d (vanishingConditions_of_doubletFirstDefect_eq_zero h0 h1 _ hqf)
  refine ⟨p, (![p, g2], 1) * g1, c, d, hp, Submonoid.mul_mem _ hg3 hg1, hc, e0, e1, e2, ?_⟩
  rw [bifundamentalDoubletFirstRep_valid.groupAction_mul]
  exact hfin

instance instFactDefectZeroSetNormalForm [Fact SimultaneousRotationDiagonalizable] [Fact ConjImMatrixSurjective] : Fact DefectZeroSetNormalForm :=
  ⟨defectZeroSet_normalForm⟩

end MonopoleEquations
