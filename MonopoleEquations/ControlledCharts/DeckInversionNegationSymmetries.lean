import MonopoleEquations.ControlledCharts.LogVolumeDensity
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NegInversionSymmetryInvariance
open MonopoleEquations.BubbleGluing

lemma forall_fin_five_of {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

lemma deckInvolution_mem_genericLocus {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : deckInvolution u ∈ genericLocus := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hg : (1 + u.1) * u.2 - 1 ≠ 0 := sub_ne_zero.mpr h4
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro h; simp only [deckInvolution] at h; rw [div_eq_one_iff_eq hg] at h
    exact h3 (by linear_combination (-1 : ℂ) * h)
  · intro h; simp only [deckInvolution] at h; rw [mul_div_assoc', div_eq_one_iff_eq hg] at h
    exact h2 (by linear_combination -h)
  · intro h; simp only [deckInvolution] at h; rw [mul_div_assoc', div_eq_one_iff_eq hg] at h
    exact zero_ne_one (by linear_combination -h : (0 : ℂ) = 1)

lemma analyticAt_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : AnalyticAt ℂ deckInvolution u := by
  have hg : (1 + u.1) * u.2 - 1 ≠ 0 := sub_ne_zero.mpr hu.2.2.2
  exact analyticAt_fst.prod (analyticAt_snd.fun_div
    (((analyticAt_const.add analyticAt_fst).mul analyticAt_snd).sub analyticAt_const) hg)

lemma complexDerivDet_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : complexDerivDet deckInvolution u = -(((1 + u.1) * u.2 - 1) ^ 2)⁻¹ := by
  have hg : (1 + u.1) * u.2 - 1 ≠ 0 := sub_ne_zero.mpr hu.2.2.2
  have h2 : HasDerivAt (fun t : ℂ => t / ((1 + u.1) * t - 1)) (-(((1 + u.1) * u.2 - 1) ^ 2)⁻¹) u.2 := by
    have := (hasDerivAt_id' u.2).div (((hasDerivAt_id' u.2).const_mul (1 + u.1)).sub_const 1) hg
    exact this.congr_deriv (by field_simp <;> ring_nf)
  have h4 : HasDerivAt (fun t : ℂ => u.2 / ((1 + t) * u.2 - 1)) (-(u.2 ^ 2) / ((1 + u.1) * u.2 - 1) ^ 2) u.1 := by
    have := (hasDerivAt_const u.1 u.2).div ((((hasDerivAt_id' u.1).const_add 1).mul_const u.2).sub_const 1) hg
    exact this.congr_deriv (by ring)
  rw [complexDerivDet_eq_of_hasDerivAt (analyticAt_deckInvolution hu).differentiableAt (hasDerivAt_id' u.1) h2 (hasDerivAt_const u.2 u.1) h4]
  ring

lemma norm_logTwoFormCoefficients_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) :
    ∀ i, ‖logTwoFormCoefficients (deckInvolution u) i‖ = ‖(((1 + u.1) * u.2 - 1) ^ 2)⁻¹‖ * ‖logTwoFormCoefficients u (Equiv.refl _ i)‖ := by
  obtain ⟨x, s⟩ := u
  have hg : (1 + x) * s - 1 ≠ 0 := sub_ne_zero.mpr hu.2.2.2
  have hg' : s * (1 + x) - 1 ≠ 0 := by rw [mul_comm]; exact hg
  refine forall_fin_five_of ?_ ?_ ?_ ?_ ?_ <;> rw [← norm_mul]
  · congr 1; simp only [logTwoFormCoefficients, deckInvolution, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · congr 1; simp only [logTwoFormCoefficients, deckInvolution, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · rw [← norm_neg]; congr 1; simp only [logTwoFormCoefficients, deckInvolution, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · congr 1; simp only [logTwoFormCoefficients, deckInvolution, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · congr 1; simp only [logTwoFormCoefficients, deckInvolution, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf

lemma potentialDenominator_deckInvolution {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : potentialDenominator (deckInvolution u) = (((1 + u.1) * u.2 - 1) ^ 4)⁻¹ * potentialDenominator u := by
  obtain ⟨x, s⟩ := u
  have hg : (1 + x) * s - 1 ≠ 0 := sub_ne_zero.mpr hu.2.2.2
  have hg' : s * (1 + x) - 1 ≠ 0 := by rw [mul_comm]; exact hg
  simp only [potentialDenominator, deckInvolution]; field_simp <;> ring_nf

lemma inversionSymmetry_mem_genericLocus {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : inversionSymmetry u ∈ genericLocus := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨inv_ne_zero h1, h3, ?_, ?_⟩
  · simp only [inversionSymmetry]; rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]; exact h2
  · simp only [inversionSymmetry]
    have : (1 + u.1⁻¹) * (u.1 * u.2) = (1 + u.1) * u.2 := by field_simp <;> ring_nf
    rw [this]; exact h4

lemma analyticAt_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : AnalyticAt ℂ inversionSymmetry u :=
  (analyticAt_fst.fun_inv hu.1).prod (analyticAt_fst.mul analyticAt_snd)

lemma complexDerivDet_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : complexDerivDet inversionSymmetry u = -u.1⁻¹ := by
  have hx := hu.1
  have h1 : HasDerivAt (fun t => (inversionSymmetry (t, u.2)).1) (-(u.1 ^ 2)⁻¹) u.1 := hasDerivAt_inv hx
  have h2 : HasDerivAt (fun t => (inversionSymmetry (u.1, t)).2) (u.1 * 1) u.2 := (hasDerivAt_id' u.2).const_mul u.1
  have h4 : HasDerivAt (fun t => (inversionSymmetry (t, u.2)).2) (1 * u.2) u.1 := (hasDerivAt_id' u.1).mul_const u.2
  rw [complexDerivDet_eq_of_hasDerivAt (analyticAt_inversionSymmetry hu).differentiableAt h1 h2 (hasDerivAt_const u.2 u.1⁻¹) h4]
  field_simp <;> ring_nf

lemma norm_logTwoFormCoefficients_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : ∀ i, ‖logTwoFormCoefficients (inversionSymmetry u) i‖ = ‖u.1⁻¹‖ * ‖logTwoFormCoefficients u (Fin.revPerm i)‖ := by
  obtain ⟨x, s⟩ := u
  have hx : x ≠ 0 := hu.1
  refine forall_fin_five_of ?_ ?_ ?_ ?_ ?_ <;> rw [← norm_mul]
  · rw [show Fin.revPerm (0 : Fin 5) = 4 from rfl]
    congr 1; simp only [logTwoFormCoefficients, inversionSymmetry, Matrix.cons_val]; field_simp <;> ring_nf
  · rw [show Fin.revPerm (1 : Fin 5) = 3 from rfl]
    congr 1; simp only [logTwoFormCoefficients, inversionSymmetry, Matrix.cons_val]; field_simp <;> ring_nf
  · rw [show Fin.revPerm (2 : Fin 5) = 2 from rfl]
    congr 1; simp only [logTwoFormCoefficients, inversionSymmetry, Matrix.cons_val]; field_simp <;> ring_nf
  · rw [show Fin.revPerm (3 : Fin 5) = 1 from rfl]
    congr 1; simp only [logTwoFormCoefficients, inversionSymmetry, Matrix.cons_val]; field_simp <;> ring_nf
  · rw [show Fin.revPerm (4 : Fin 5) = 0 from rfl]
    congr 1; simp only [logTwoFormCoefficients, inversionSymmetry, Matrix.cons_val]; field_simp <;> ring_nf

lemma potentialDenominator_inversionSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : potentialDenominator (inversionSymmetry u) = (u.1 ^ 2)⁻¹ * potentialDenominator u := by
  obtain ⟨x, s⟩ := u
  have hx : x ≠ 0 := hu.1
  simp only [potentialDenominator, inversionSymmetry]; field_simp <;> ring_nf

lemma negationSymmetry_mem_genericLocus {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negationSymmetry u ∈ genericLocus := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hk : 1 - u.1 * u.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
  refine ⟨neg_ne_zero.mpr h1, ?_, ?_, ?_⟩
  · intro h; simp only [negationSymmetry] at h; rw [div_eq_one_iff_eq hk] at h
    exact h4 (by linear_combination h)
  · intro h; simp only [negationSymmetry] at h; rw [mul_div_assoc', div_eq_one_iff_eq hk] at h
    exact zero_ne_one (by linear_combination h : (0 : ℂ) = 1)
  · intro h; simp only [negationSymmetry] at h; rw [mul_div_assoc', div_eq_one_iff_eq hk] at h
    exact h2 (by linear_combination h)

lemma analyticAt_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : AnalyticAt ℂ negationSymmetry u := by
  have hk : 1 - u.1 * u.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2.2.1)
  exact analyticAt_fst.neg.prod (analyticAt_snd.fun_div
    (analyticAt_const.sub (analyticAt_fst.mul analyticAt_snd)) hk)

lemma complexDerivDet_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : complexDerivDet negationSymmetry u = -((1 - u.1 * u.2) ^ 2)⁻¹ := by
  have hk : 1 - u.1 * u.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2.2.1)
  have h1 : HasDerivAt (fun t => (negationSymmetry (t, u.2)).1) (-1) u.1 := (hasDerivAt_id' u.1).neg
  have h2 : HasDerivAt (fun t : ℂ => t / (1 - u.1 * t)) (((1 - u.1 * u.2) ^ 2)⁻¹) u.2 := by
    have := (hasDerivAt_id' u.2).div (((hasDerivAt_id' u.2).const_mul u.1).const_sub 1) hk
    exact this.congr_deriv (by field_simp <;> ring_nf)
  have h4 : HasDerivAt (fun t : ℂ => u.2 / (1 - t * u.2)) (u.2 ^ 2 / (1 - u.1 * u.2) ^ 2) u.1 := by
    have := (hasDerivAt_const u.1 u.2).div (((hasDerivAt_id' u.1).mul_const u.2).const_sub 1) hk
    exact this.congr_deriv (by ring)
  rw [complexDerivDet_eq_of_hasDerivAt (analyticAt_negationSymmetry hu).differentiableAt h1 h2 (hasDerivAt_const u.2 (-u.1)) h4]
  ring

lemma norm_logTwoFormCoefficients_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) :
    ∀ i, ‖logTwoFormCoefficients (negationSymmetry u) i‖ = ‖((1 - u.1 * u.2) ^ 2)⁻¹‖ * ‖logTwoFormCoefficients u (Equiv.refl _ i)‖ := by
  obtain ⟨x, s⟩ := u
  have hk : 1 - x * s ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2.2.1)
  have hk' : 1 - s * x ≠ 0 := by rw [mul_comm]; exact hk
  have hk2 : x * s - 1 ≠ 0 := fun h => hk (by linear_combination -h)
  have hk3 : s * x - 1 ≠ 0 := fun h => hk (by linear_combination -h)
  refine forall_fin_five_of ?_ ?_ ?_ ?_ ?_ <;> rw [← norm_mul]
  · rw [← norm_neg]; congr 1; simp only [logTwoFormCoefficients, negationSymmetry, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · congr 1; simp only [logTwoFormCoefficients, negationSymmetry, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · rw [← norm_neg]; congr 1; simp only [logTwoFormCoefficients, negationSymmetry, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · rw [← norm_neg]; congr 1; simp only [logTwoFormCoefficients, negationSymmetry, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf
  · congr 1; simp only [logTwoFormCoefficients, negationSymmetry, Matrix.cons_val, Equiv.refl_apply]; field_simp <;> ring_nf

lemma potentialDenominator_negationSymmetry {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : potentialDenominator (negationSymmetry u) = -((1 - u.1 * u.2) ^ 4)⁻¹ * potentialDenominator u := by
  obtain ⟨x, s⟩ := u
  have hk : 1 - x * s ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2.2.1)
  have hk' : 1 - s * x ≠ 0 := by rw [mul_comm]; exact hk
  have hk2 : x * s - 1 ≠ 0 := fun h => hk (by linear_combination -h)
  have hk3 : s * x - 1 ≠ 0 := fun h => hk (by linear_combination -h)
  simp only [potentialDenominator, negationSymmetry]; field_simp <;> ring_nf

end MonopoleEquations.NegInversionSymmetryInvariance
