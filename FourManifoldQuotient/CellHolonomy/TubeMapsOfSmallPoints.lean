import FourManifoldQuotient.CellHolonomy.SmallPointFamily

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths
namespace SmallPointFamily
variable (Z : SmallPointFamily)

theorem continuous_negInvConj : Continuous fun p : ↥midRegionProdCircle => negInvConj p.1.1 := by
  unfold negInvConj
  exact continuous_const.div (Complex.continuous_conj.comp (continuous_fst.comp continuous_subtype_val))
    (fun p => conj_ne_zero_of_mem_midAnnularRegion p.2)

noncomputable def tubeMapOfPosPoint : C(↥midRegionProdCircle, ↥(pantsTube horizontalTubeRadius)) where
  toFun p := ⟨_, Z.posPoint_mem_pantsTube p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_circleOfNeZero Z.continuous_posPoint _) Z.continuous_posPoint.norm)
    exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).sub continuous_const

noncomputable def tubeMapOfNegPoint : C(↥midRegionProdCircle, ↥(pantsTube horizontalTubeRadius)) where
  toFun p := ⟨_, Z.negPoint_mem_pantsTube p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_circleOfNeZero Z.continuous_negPoint _) Z.continuous_negPoint.norm)
    exact (continuous_const.mul continuous_negInvConj).add continuous_const

theorem tubeMapOfPosPoint_fst_fst (p : ↥midRegionProdCircle) : (Z.tubeMapOfPosPoint p).1.1 = 2 * p.1.1 - 1 := rfl
theorem tubeMapOfNegPoint_fst_fst (p : ↥midRegionProdCircle) : (Z.tubeMapOfNegPoint p).1.1 = 2 * negInvConj p.1.1 + 1 := rfl

theorem tubeMapOfPosPoint_coords_eq (p : ↥midRegionProdCircle) : (((Z.tubeMapOfPosPoint p).1.1 + 1) / 2,
    -1 + ((Z.tubeMapOfPosPoint p).1.1 + 1) / 2 + ((Z.tubeMapOfPosPoint p).1.2.2 : ℂ) * ((Z.tubeMapOfPosPoint p).1.2.1 : ℂ)) =
    (p.1.1, -1 + p.1.1 + Z.posPoint p.1) := by
  show ((2 * p.1.1 - 1 + 1) / 2, -1 + (2 * p.1.1 - 1 + 1) / 2 +
    (‖Z.posPoint p.1‖ : ℂ) * (circleOfNeZero (Z.posPoint p.1) (Z.posPoint_ne_zero p) : ℂ)) = _
  rw [norm_mul_circleOfNeZero]; ext <;> simp

theorem tubeMapOfNegPoint_coords_eq (p : ↥midRegionProdCircle) : (((Z.tubeMapOfNegPoint p).1.1 - 1) / 2,
    1 + ((Z.tubeMapOfNegPoint p).1.1 - 1) / 2 + ((Z.tubeMapOfNegPoint p).1.2.2 : ℂ) * ((Z.tubeMapOfNegPoint p).1.2.1 : ℂ)) =
    (negInvConj p.1.1, 1 + negInvConj p.1.1 + Z.negPoint p.1) := by
  show ((2 * negInvConj p.1.1 + 1 - 1) / 2, 1 + (2 * negInvConj p.1.1 + 1 - 1) / 2 +
    (‖Z.negPoint p.1‖ : ℂ) * (circleOfNeZero (Z.negPoint p.1) (Z.negPoint_ne_zero p) : ℂ)) = _
  rw [norm_mul_circleOfNeZero]; ext <;> simp

theorem posPoint_div_mem_slitPlane (p : ↥midRegionProdCircle) : Z.posPoint p.1 / (p.1.2 : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (Z.posPoint_norm_lt_and_re_pos p.1.1 p.2 p.1.2).2)

theorem neg_negPoint_mul_div_mem_slitPlane (p : ↥midRegionProdCircle) : -Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  have := (Z.negPoint_norm_lt_and_re_neg p.1.1 p.2 p.1.2).2
  rw [neg_mul, neg_div, Complex.neg_re]; linarith

theorem continuous_coe_snd : Continuous fun p : ↥midRegionProdCircle => ((p.1.2 : Circle) : ℂ) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

noncomputable def argPosPointDivCircle : C(↥midRegionProdCircle, ℝ) where
  toFun p := Complex.arg (Z.posPoint p.1 / (p.1.2 : ℂ))
  continuous_toFun := by
    have hc : Continuous fun p : ↥midRegionProdCircle => Z.posPoint p.1 / (p.1.2 : ℂ) :=
      Z.continuous_posPoint.div continuous_coe_snd (fun p => Circle.coe_ne_zero _)
    exact continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := Complex.arg) (f := fun p : ↥midRegionProdCircle => Z.posPoint p.1 / (p.1.2 : ℂ))
        (Complex.continuousAt_arg (Z.posPoint_div_mem_slitPlane p)) hc.continuousAt

noncomputable def negPointArg : C(↥midRegionProdCircle, ℝ) where
  toFun p := Complex.arg (-Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ))
  continuous_toFun := by
    have hc : Continuous fun p : ↥midRegionProdCircle => -Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ) :=
      (Z.continuous_negPoint.neg.mul (continuous_fst.comp continuous_subtype_val)).div continuous_coe_snd
        (fun p => Circle.coe_ne_zero _)
    exact continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := Complex.arg) (f := fun p : ↥midRegionProdCircle => -Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ))
        (Complex.continuousAt_arg (Z.neg_negPoint_mul_div_mem_slitPlane p)) hc.continuousAt

theorem exp_arg_mul_I_eq_div_norm (q : ℂ) (n : ℝ) (hn : ‖q‖ = n) (hn0 : n ≠ 0) :
    Complex.exp (Complex.arg q * Complex.I) = q / n := by
  have h := Complex.norm_mul_exp_arg_mul_I q
  rw [hn] at h
  rw [eq_div_iff (by exact_mod_cast hn0), mul_comm, h]

theorem circleExp_add_argPosPointDivCircle_eq (p : ↥midRegionProdCircle) (ψ : ℝ) (hψ : p.1.2 = Circle.exp ψ) :
    Circle.exp (ψ + Z.argPosPointDivCircle p) = (Z.tubeMapOfPosPoint p).1.2.1 := by
  apply Circle.ext
  show Complex.exp (↑(ψ + Complex.arg (Z.posPoint p.1 / (p.1.2 : ℂ))) * Complex.I) =
    Z.posPoint p.1 / (‖Z.posPoint p.1‖ : ℂ)
  have hz : ‖Z.posPoint p.1‖ ≠ 0 := norm_ne_zero_iff.2 (Z.posPoint_ne_zero p)
  have hϑ : (p.1.2 : ℂ) = Complex.exp (ψ * Complex.I) := by rw [hψ, Circle.coe_exp]
  have hϑ0 : (p.1.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [Complex.ofReal_add, add_mul, Complex.exp_add,
    exp_arg_mul_I_eq_div_norm _ ‖Z.posPoint p.1‖ (by rw [norm_div, Circle.norm_coe, div_one]) hz, ← hϑ]
  have : (‖Z.posPoint p.1‖ : ℂ) ≠ 0 := by exact_mod_cast hz
  field_simp

theorem circleExp_add_negPointArg_eq (p : ↥midRegionProdCircle) (r φ ψ : ℝ) (hr : 0 < r)
    (hx : p.1.1 = (r : ℂ) * Complex.exp (φ * Complex.I)) (hψ : p.1.2 = Circle.exp ψ) :
    Circle.exp (Real.pi + ψ - φ + Z.negPointArg p) = (Z.tubeMapOfNegPoint p).1.2.1 := by
  apply Circle.ext
  show Complex.exp (↑(Real.pi + ψ - φ + Complex.arg (-Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ))) *
    Complex.I) = Z.negPoint p.1 / (‖Z.negPoint p.1‖ : ℂ)
  have hz : ‖Z.negPoint p.1‖ ≠ 0 := norm_ne_zero_iff.2 (Z.negPoint_ne_zero p)
  have hϑ : (p.1.2 : ℂ) = Complex.exp (ψ * Complex.I) := by rw [hψ, Circle.coe_exp]
  have hϑ0 : (p.1.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hnx : ‖p.1.1‖ = r := by
    rw [hx, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]
  have hn : ‖-Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ)‖ = ‖Z.negPoint p.1‖ * r := by
    rw [norm_div, Circle.norm_coe, div_one, norm_mul, norm_neg, hnx]
  have hE : Complex.exp (φ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [show (↑(Real.pi + ψ - φ + Complex.arg (-Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ))) : ℂ) * Complex.I =
      Real.pi * Complex.I + ψ * Complex.I + -(φ * Complex.I) +
        Complex.arg (-Z.negPoint p.1 * p.1.1 / (p.1.2 : ℂ)) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I,
    exp_arg_mul_I_eq_div_norm _ _ hn (mul_ne_zero hz hr.ne'), ← hϑ, hx]
  have : (‖Z.negPoint p.1‖ : ℂ) ≠ 0 := by exact_mod_cast hz
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  field_simp

end SmallPointFamily
end PolarSegmentPaths
end FourManifoldQuotient
