import MonopoleEquations.NeckSplicingLimits.ChildAtomConcentration
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChildAtomRescaling

theorem integral_pow_four_smul_comp_affine {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : RealFourSpace → W) (c : RealFourSpace) {κ : ℝ}
    (hκ : 0 < κ) : ∫ y, (κ ^ 4) • F (c + κ • y) = ∫ x, F x := by
  have h := Measure.integral_comp_smul (volume : Measure RealFourSpace) (fun x => F (c + x)) κ
  rw [integral_smul, h, integral_add_left_eq_self, finrank_euclideanSpace_fin, smul_smul]
  have : κ ^ 4 * |(κ ^ 4)⁻¹| = 1 := by
    rw [abs_inv, abs_of_pos (by positivity)]; field_simp
  rw [this, one_smul]

theorem exists_center_scale_normalized_moments {f : RealFourSpace → ℝ} (hc : Continuous f) (h0 : ∀ y, 0 ≤ f y) (hi : Integrable f)
    (h1 : Integrable fun y => f y • y) (h2 : Integrable fun y => f y * ‖y‖ ^ 2)
    (hm : 0 < ∫ y, f y) : ∃ (c : RealFourSpace) (κ : ℝ), 0 < κ ∧
      (∫ y, κ ^ 4 * f (c + κ • y)) = ∫ y, f y ∧
      (∫ y, (κ ^ 4 * f (c + κ • y)) • y) = 0 ∧
      (∫ y, κ ^ 4 * f (c + κ • y) * ‖y‖ ^ 2) = ∫ y, f y := by
  set M := ∫ y, f y with hM
  set c : RealFourSpace := M⁻¹ • ∫ y, f y • y with hcdef
  set I := ∫ y, f y * ‖y - c‖ ^ 2 with hIdef
  have hIi : Integrable fun y => f y * ‖y - c‖ ^ 2 := by
    refine Integrable.mono' ((h2.const_mul 2).add (hi.const_mul (2 * ‖c‖ ^ 2)))
      (by fun_prop) (ae_of_all _ fun y => ?_)
    have hy : ‖y - c‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
      have := norm_sub_le y c
      have hn : 0 ≤ ‖y - c‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖y‖ - ‖c‖)]
    rw [Real.norm_of_nonneg (mul_nonneg (h0 y) (by positivity))]
    simp only [Pi.add_apply]
    nlinarith [h0 y]
  have hIpos : 0 < I := by
    by_contra hle
    rw [not_lt] at hle
    have hI0 : I = 0 := le_antisymm hle (integral_nonneg fun y => mul_nonneg (h0 y) (by positivity))
    have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (h0 y) (by positivity)) hIi).1 hI0
    have hF : (fun y => f y * ‖y - c‖ ^ 2) = fun _ => (0 : ℝ) :=
      (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 hae
    have hf0 : f = fun _ => (0 : ℝ) := by
      refine Continuous.ext_on (dense_compl_singleton c) hc continuous_const fun y hy => ?_
      have := congrFun hF y
      have hyc : ‖y - c‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
      simpa [hyc] using this
    have : M = 0 := by rw [hM, hf0]; simp
    linarith
  set κ := √(M⁻¹ * I) with hκdef
  have hκ : 0 < κ := Real.sqrt_pos.2 (mul_pos (inv_pos.2 hm) hIpos)
  have hκ2 : κ ^ 2 = M⁻¹ * I := Real.sq_sqrt (mul_pos (inv_pos.2 hm) hIpos).le
  refine ⟨c, κ, hκ, ?_, ?_, ?_⟩
  · have := integral_pow_four_smul_comp_affine f c hκ
    simpa only [smul_eq_mul] using this
  · let F : RealFourSpace → RealFourSpace := fun x => f x • (κ⁻¹ • (x - c))
    have e1 : (fun y => (κ ^ 4 * f (c + κ • y)) • y) = fun y => (κ ^ 4) • F (c + κ • y) := by
      funext y
      simp only [F, add_sub_cancel_left]
      rw [smul_smul κ⁻¹ κ, inv_mul_cancel₀ hκ.ne', one_smul, smul_smul]
    rw [e1, integral_pow_four_smul_comp_affine F c hκ]
    have e2 : (fun x => F x) = fun x => κ⁻¹ • (f x • x - f x • c) := by
      funext x; simp only [F, smul_sub, smul_comm (f x) κ⁻¹]
    rw [e2, integral_smul, integral_sub h1 (hi.smul_const c), integral_smul_const, ← hM, hcdef,
      smul_smul, mul_inv_cancel₀ hm.ne', one_smul, sub_self, smul_zero]
  · let G : RealFourSpace → ℝ := fun x => f x * ‖x - c‖ ^ 2 / κ ^ 2
    have e1 : (fun y => κ ^ 4 * f (c + κ • y) * ‖y‖ ^ 2) = fun y => (κ ^ 4) • G (c + κ • y) := by
      funext y
      simp only [G, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ.le, smul_eq_mul]
      field_simp
    rw [e1, integral_pow_four_smul_comp_affine G c hκ, integral_div, ← hIdef, hκ2]
    field_simp [hIpos.ne']

theorem exists_norm_eq_one_leftRightMulCLM_single_eq (d : RealFourSpace) (hd : ‖d‖ = 1) :
    ∃ h : ℍ, ‖h‖ = 1 ∧ leftRightMulCLM h 1 (EuclideanSpace.single 0 1) = d := by
  refine ⟨quaternionMk (d 0) (d 1) (d 2) (d 3), ?_, ?_⟩
  · have hs : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
    have hq : ‖quaternionMk (d 0) (d 1) (d 2) (d 3)‖ * ‖quaternionMk (d 0) (d 1) (d 2) (d 3)‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp only [quaternionMk]
      rw [← hs, hd]; norm_num
    have hn := norm_nonneg (quaternionMk (d 0) (d 1) (d 2) (d 3))
    nlinarith
  · have hq1 : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis, quaternionMk]
    ext m
    rw [show leftRightMulCLM (quaternionMk (d 0) (d 1) (d 2) (d 3)) 1 (EuclideanSpace.single 0 1) m =
      leftRightMulMatrix (quaternionMk (d 0) (d 1) (d 2) (d 3)) 1 m 0 by simp [leftRightMulCLM]]
    simp only [leftRightMulMatrix, hq1, mul_one, star_one]
    fin_cases m <;> simp [quaternionCoords, quaternionMk]

end ChildAtomRescaling
end MonopoleEquations
