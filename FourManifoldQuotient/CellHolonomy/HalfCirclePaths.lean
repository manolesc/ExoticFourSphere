import FourManifoldQuotient.CellHolonomy.GenericLocusGauge

open Set unitInterval Metric Real

namespace FourManifoldQuotient
namespace GenericLocusHolonomy

noncomputable def imagUnitPair (a b : ℝ) : ℂ × ℂ := (Complex.I, (a : ℂ) + (b : ℂ) * Complex.I)

theorem imagUnitPair_mem_arrangementComplement {a b : ℝ} (h : a ^ 2 + b ^ 2 = 100) : imagUnitPair a b ∈ arrangementComplement := by
  rw [mem_arrangementComplement_iff]
  refine ⟨Complex.I_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
  · intro e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [imagUnitPair] at e1 e2
    nlinarith

theorem mem_slitPlane_of_im_eq_zero_imp_re_pos {z : ℂ} (h : z.im = 0 → 0 < z.re) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hz : z.im = 0
  · exact Or.inl (h hz)
  · exact Or.inr hz

theorem imagUnitPair_mem_chamberSlitSet_five_of_nonpos {a b : ℝ} (h : a ^ 2 + b ^ 2 = 100) (ha : a ≤ 0) :
    (⟨imagUnitPair a b, imagUnitPair_mem_arrangementComplement h⟩ : ↥arrangementComplement) ∈ chamberSlitSet 5 := by
  intro i
  fin_cases i <;> refine mem_slitPlane_of_im_eq_zero_imp_re_pos fun e => ?_ <;> simp [arrangementForm, chamberSignVector, imagUnitPair] at e ⊢ <;> nlinarith

theorem imagUnitPair_mem_chamberSlitSet_zero_of_nonneg {a b : ℝ} (h : a ^ 2 + b ^ 2 = 100) (ha : 0 ≤ a) :
    (⟨imagUnitPair a b, imagUnitPair_mem_arrangementComplement h⟩ : ↥arrangementComplement) ∈ chamberSlitSet 0 := by
  intro i
  fin_cases i <;> refine mem_slitPlane_of_im_eq_zero_imp_re_pos fun e => ?_ <;> simp [arrangementForm, chamberSignVector, imagUnitPair] at e ⊢ <;> nlinarith

theorem imagUnitPair_ten_mem_imaginaryDirectionTube_one (h : (0 : ℝ) ^ 2 + 10 ^ 2 = 100) : (⟨imagUnitPair 0 10, imagUnitPair_mem_arrangementComplement h⟩ : ↥arrangementComplement) ∈ imaginaryDirectionTube 1 := by
  intro i
  fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, imagUnitPair] <;> norm_num

theorem imagUnitPair_neg_ten_mem_imaginaryDirectionTube_five (h : (0 : ℝ) ^ 2 + (-10) ^ 2 = 100) :
    (⟨imagUnitPair 0 (-10), imagUnitPair_mem_arrangementComplement h⟩ : ↥arrangementComplement) ∈ imaginaryDirectionTube 5 := by
  intro i
  fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, imagUnitPair] <;> norm_num

theorem coordChange_imagUnitPair_mem_verticalDisc_I {a b : ℝ} (h : a ^ 2 + b ^ 2 = 100) : coordChange (imagUnitPair a b) ∈ verticalDisc Complex.I := by
  rw [mem_verticalDisc]
  refine ⟨rfl, ?_⟩
  simp only [coordChange, imagUnitPair]
  have hz : 8 < ‖(a : ℂ) + b * Complex.I - 1 - Complex.I‖ := by
    have e : ‖(a : ℂ) + b * Complex.I - 1 - Complex.I‖ ^ 2 = (a - 1) ^ 2 + (b - 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have : 64 < ‖(a : ℂ) + b * Complex.I - 1 - Complex.I‖ ^ 2 := by
      rw [e]; nlinarith [sq_nonneg (a - b)]
    nlinarith [norm_nonneg ((a : ℂ) + b * Complex.I - 1 - Complex.I)]
  have hR : verticalDiscRadius Complex.I = 1 / 4 := by unfold verticalDiscRadius; rw [Complex.norm_I]; norm_num
  rw [hR, norm_div, norm_neg]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_lt_iff₀ (by linarith)]
  linarith

theorem neg_ten_mul_sin_sq_add_ten_mul_cos_sq (t : ℝ) : (-10 * sin (π * t)) ^ 2 + (10 * cos (π * t)) ^ 2 = 100 := by
  linear_combination 100 * sin_sq_add_cos_sq (π * t)

theorem ten_mul_sin_sq_add_neg_ten_mul_cos_sq (t : ℝ) : (10 * sin (π * t)) ^ 2 + (-10 * cos (π * t)) ^ 2 = 100 := by
  linear_combination 100 * sin_sq_add_cos_sq (π * t)

theorem zero_sq_add_ten_sq : (0 : ℝ) ^ 2 + 10 ^ 2 = 100 := by norm_num
theorem zero_sq_add_neg_ten_sq : (0 : ℝ) ^ 2 + (-10) ^ 2 = 100 := by norm_num

theorem sin_pi_mul_unitInterval_nonneg (t : I) : 0 ≤ sin (π * t) :=
  sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.2.1)
    (by nlinarith [pi_pos, t.2.2])

noncomputable def leftHalfCirclePath : Path (⟨imagUnitPair 0 10, imagUnitPair_mem_arrangementComplement zero_sq_add_ten_sq⟩ : ↥arrangementComplement) ⟨imagUnitPair 0 (-10), imagUnitPair_mem_arrangementComplement zero_sq_add_neg_ten_sq⟩ where
  toFun t := ⟨imagUnitPair (-10 * sin (π * t)) (10 * cos (π * t)), imagUnitPair_mem_arrangementComplement (neg_ten_mul_sin_sq_add_ten_mul_cos_sq t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold imagUnitPair
    exact continuous_const.prodMk (by fun_prop)
  source' := by ext : 1; simp [imagUnitPair]
  target' := by ext : 1; simp [imagUnitPair]

noncomputable def rightHalfCirclePath : Path (⟨imagUnitPair 0 (-10), imagUnitPair_mem_arrangementComplement zero_sq_add_neg_ten_sq⟩ : ↥arrangementComplement) ⟨imagUnitPair 0 10, imagUnitPair_mem_arrangementComplement zero_sq_add_ten_sq⟩ where
  toFun t := ⟨imagUnitPair (10 * sin (π * t)) (-10 * cos (π * t)), imagUnitPair_mem_arrangementComplement (ten_mul_sin_sq_add_neg_ten_mul_cos_sq t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold imagUnitPair
    exact continuous_const.prodMk (by fun_prop)
  source' := by ext : 1; simp [imagUnitPair]
  target' := by ext : 1; simp [imagUnitPair]

variable {G : Type} [Group G] (K : Holonomy ↥genericLocus G) (g0 : ↥arrangementComplement → G)
  (v : FiveTuple G) (hstd : IsStandardGauge ((K.comap coordChangeMap).gaugeTransform g0) v)
include hstd

theorem first_mul_twistThreeFour_eq_one : v.first * FaceGroupPresentation.twistThreeFour v.first v.third v.fourth = 1 := by
  have hS := isStandardGauge_comap_gaugeTransform K g0 v hstd coordChangeMap (fun _ => rfl)
  have h1 := hS.toFun_eq_of_mem_chamberSlitSet 5 1 5 leftHalfCirclePath (imagUnitPair_ten_mem_imaginaryDirectionTube_one zero_sq_add_ten_sq) (imagUnitPair_neg_ten_mem_imaginaryDirectionTube_five zero_sq_add_neg_ten_sq)
    (fun t => imagUnitPair_mem_chamberSlitSet_five_of_nonpos (neg_ten_mul_sin_sq_add_ten_mul_cos_sq t) (by nlinarith [sin_pi_mul_unitInterval_nonneg t]))
  have h2 := hS.toFun_eq_of_mem_chamberSlitSet 0 5 1 rightHalfCirclePath (imagUnitPair_neg_ten_mem_imaginaryDirectionTube_five zero_sq_add_neg_ten_sq) (imagUnitPair_ten_mem_imaginaryDirectionTube_one zero_sq_add_ten_sq)
    (fun t => imagUnitPair_mem_chamberSlitSet_zero_of_nonneg (ten_mul_sin_sq_add_neg_ten_mul_cos_sq t) (by nlinarith [sin_pi_mul_unitInterval_nonneg t]))
  have e1 : ((K.gaugeTransform (holonomyGauge K g0)).comap coordChangeMap).toFun leftHalfCirclePath = v.third⁻¹ * (v.first⁻¹ * (v.fourth⁻¹ * v.first⁻¹)) := by
    rw [h1]; simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue]
  have e2 : ((K.gaugeTransform (holonomyGauge K g0)).comap coordChangeMap).toFun rightHalfCirclePath = 1 := by
    rw [h2]; simp [chamberDirectionWord, FiveTuple.evalWord]
  have e3 : (K.gaugeTransform (holonomyGauge K g0)).toFun (leftHalfCirclePath.map coordChangeMap.continuous) =
      ((K.gaugeTransform (holonomyGauge K g0)).toFun (rightHalfCirclePath.map coordChangeMap.continuous))⁻¹ := by
    rw [← Holonomy.toFun_symm]
    exact holonomy_eq_of_mem_convex _ (convex_verticalDisc Complex.I) (verticalDisc_subset_genericLocus Complex.I_ne_zero) _ _ (fun t => coordChange_imagUnitPair_mem_verticalDisc_I (neg_ten_mul_sin_sq_add_ten_mul_cos_sq t))
      (fun t => coordChange_imagUnitPair_mem_verticalDisc_I (ten_mul_sin_sq_add_neg_ten_mul_cos_sq _))
  have E : v.third⁻¹ * (v.first⁻¹ * (v.fourth⁻¹ * v.first⁻¹)) = 1 := by
    rw [← e1]
    show (K.gaugeTransform (holonomyGauge K g0)).toFun (leftHalfCirclePath.map coordChangeMap.continuous) = 1
    rw [e3]
    show (((K.gaugeTransform (holonomyGauge K g0)).comap coordChangeMap).toFun rightHalfCirclePath)⁻¹ = 1
    rw [e2, inv_one]
  have hx1 : v.third = v.first⁻¹ * (v.fourth⁻¹ * v.first⁻¹) := inv_mul_eq_one.1 E
  have r1 := hS.satisfiesPureMappingClassRelations.conj_a_x1
  rw [hx1] at r1
  simp only [mul_assoc, mul_inv_cancel_left] at r1
  have r2 : v.first⁻¹ = v.fourth⁻¹ * (v.first⁻¹ * v.fourth) := mul_left_cancel (mul_left_cancel r1)
  unfold FaceGroupPresentation.twistThreeFour
  rw [hx1]
  simp only [mul_assoc, mul_inv_cancel_left]
  calc v.fourth⁻¹ * (v.first⁻¹ * (v.fourth * v.first)) = (v.fourth⁻¹ * (v.first⁻¹ * v.fourth)) * v.first := by
        simp only [mul_assoc]
    _ = 1 := by rw [← r2, inv_mul_cancel]

end GenericLocusHolonomy
end FourManifoldQuotient
