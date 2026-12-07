import FourManifoldQuotient.CellHolonomy.ZeroSectionTubeNeighborhood

open scoped ContinuousMap
open Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace FourManifoldQuotient.LineArrangementComplement

variable {E : Type} [MetricSpace E]

theorem norm_ofReal_mul_lt {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ < 1) : ‖(r : ℂ) * w‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr hw

theorem norm_ofReal_mul_ofReal_mul_circle {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (u : Circle) :
    ‖(ρ : ℂ) * (r : ℂ) * (u : ℂ)‖ = ρ * r := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe,
    Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hr.le, mul_one]

noncomputable def directionCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

theorem coe_directionCircle (z : ℂ) (hz : z ≠ 0) : (directionCircle z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

noncomputable def tubeNbhdHomeomorphProdBall {Y : Set (E × ℂ)} (hY : IsOpen Y) :
    ↥(tubeNbhd Y) ≃ₜ ↥(zeroSection Y) × ↥(Metric.ball (0 : ℂ) 1) where
  toFun q := (⟨q.1.1.1, mem_zero_of_norm_lt_tubeRadius q.2⟩, ⟨q.1.1.2 / (tubeRadius Y q.1.1.1 : ℂ), by
    have hρ := tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2)
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (div_lt_one hρ).2 q.2⟩)
  invFun x := ⟨⟨(x.1.1, (tubeRadius Y x.1.1 : ℂ) * x.2.1),
      mem_of_norm_lt_tubeRadius (norm_ofReal_mul_lt (tubeRadius_pos hY x.1.2) (mem_ball_zero_iff.1 x.2.2))⟩,
    norm_ofReal_mul_lt (tubeRadius_pos hY x.1.2) (mem_ball_zero_iff.1 x.2.2)⟩
  left_inv q := by
    have hρ : (tubeRadius Y q.1.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2)).ne'
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext rfl ?_
    show (tubeRadius Y q.1.1.1 : ℂ) * (q.1.1.2 / (tubeRadius Y q.1.1.1 : ℂ)) = q.1.1.2
    field_simp
  right_inv x := by
    have hρ : (tubeRadius Y x.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (tubeRadius_pos hY x.1.2).ne'
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    show (tubeRadius Y x.1.1 : ℂ) * x.2.1 / (tubeRadius Y x.1.1 : ℂ) = x.2.1
    field_simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (Continuous.subtype_mk ?_ _)
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun q => Complex.ofReal_ne_zero.2 (tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2)).ne')
  continuous_invFun := by fun_prop

noncomputable def nonzeroTubeHomeomorphProdIooCircle {Y : Set (E × ℂ)} (hY : IsOpen Y) :
    ↥(nonzeroLocus Y ∩ tubeNbhd Y) ≃ₜ (↥(zeroSection Y) × ↥(Ioo (0 : ℝ) 1)) × Circle where
  toFun q := ((⟨q.1.1.1, mem_zero_of_norm_lt_tubeRadius q.2.2⟩, ⟨‖q.1.1.2‖ / tubeRadius Y q.1.1.1,
      div_pos (norm_pos_iff.2 q.2.1) (tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2.2)),
      (div_lt_one (tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2.2))).2 q.2.2⟩), directionCircle q.1.1.2 q.2.1)
  invFun x := ⟨⟨(x.1.1.1, (tubeRadius Y x.1.1.1 : ℂ) * (x.1.2.1 : ℂ) * (x.2 : ℂ)), mem_of_norm_lt_tubeRadius (by
      rw [norm_ofReal_mul_ofReal_mul_circle (tubeRadius_pos hY x.1.1.2) x.1.2.2.1]
      exact mul_lt_of_lt_one_right (tubeRadius_pos hY x.1.1.2) x.1.2.2.2)⟩, by
      refine ⟨?_, ?_⟩
      · show (tubeRadius Y x.1.1.1 : ℂ) * (x.1.2.1 : ℂ) * (x.2 : ℂ) ≠ 0
        have h1 := Complex.ofReal_ne_zero.2 (tubeRadius_pos hY x.1.1.2).ne'
        have h2 := Complex.ofReal_ne_zero.2 x.1.2.2.1.ne'
        exact mul_ne_zero (mul_ne_zero h1 h2) (Circle.coe_ne_zero _)
      · show ‖(tubeRadius Y x.1.1.1 : ℂ) * (x.1.2.1 : ℂ) * (x.2 : ℂ)‖ < tubeRadius Y x.1.1.1
        rw [norm_ofReal_mul_ofReal_mul_circle (tubeRadius_pos hY x.1.1.2) x.1.2.2.1]
        exact mul_lt_of_lt_one_right (tubeRadius_pos hY x.1.1.2) x.1.2.2.2⟩
  left_inv q := by
    have hρ : (tubeRadius Y q.1.1.1 : ℝ) ≠ 0 := (tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2.2)).ne'
    have hz : (‖q.1.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2.1)
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext rfl ?_
    show (tubeRadius Y q.1.1.1 : ℂ) * ((‖q.1.1.2‖ / tubeRadius Y q.1.1.1 : ℝ) : ℂ) *
      (q.1.1.2 / (‖q.1.1.2‖ : ℂ)) = q.1.1.2
    have hρc : (tubeRadius Y q.1.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
    push_cast
    field_simp
  right_inv x := by
    have hρ0 := tubeRadius_pos hY x.1.1.2
    have hρ : (tubeRadius Y x.1.1.1 : ℝ) ≠ 0 := hρ0.ne'
    have hn := norm_ofReal_mul_ofReal_mul_circle hρ0 x.1.2.2.1 x.2
    refine Prod.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)) ?_
    · show ‖(tubeRadius Y x.1.1.1 : ℂ) * (x.1.2.1 : ℂ) * (x.2 : ℂ)‖ / tubeRadius Y x.1.1.1 = x.1.2.1
      rw [hn]
      field_simp
    · apply Circle.ext
      show (tubeRadius Y x.1.1.1 : ℂ) * (x.1.2.1 : ℂ) * (x.2 : ℂ) /
        ((‖(tubeRadius Y x.1.1.1 : ℂ) * (x.1.2.1 : ℂ) * (x.2 : ℂ)‖ : ℝ) : ℂ) = x.2
      rw [hn]
      have hr : (x.1.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 x.1.2.2.1.ne'
      have hρ' : (tubeRadius Y x.1.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
      push_cast
      field_simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (Continuous.subtype_mk ?_ _)) (Continuous.subtype_mk ?_ _)
    · exact Continuous.div (by fun_prop) (by fun_prop)
        (fun q => (tubeRadius_pos hY (mem_zero_of_norm_lt_tubeRadius q.2.2)).ne')
    · exact Continuous.div (by fun_prop) (by fun_prop)
        (fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2.1))
  continuous_invFun := by fun_prop

theorem hasAlternatingRankSum_compl_zeroSection [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] [Fact AlternatingRankSumProdCircleZero] {Y : Set (E × ℂ)} (hY : IsOpen Y)
    {a b : ℤ} (ha : HasAlternatingRankSum ↥Y a) (hb : HasAlternatingRankSum ↥(zeroSection Y) b) :
    HasAlternatingRankSum ↥{p | p ∈ Y ∧ p.2 ≠ 0} (a - b) := by
  have mv := (Fact.out : AlternatingRankSumOpenUnionFormula) ↥Y (nonzeroLocus Y) (tubeNbhd Y) (isOpen_nonzeroLocus Y) (isOpen_tubeNbhd Y)
  have hV : HasAlternatingRankSum ↥(tubeNbhd Y) b := hasAlternatingRankSum_map_homeomorph (tubeNbhdHomeomorphProdBall hY).symm (hasAlternatingRankSum_prod_ball hb)
  have hUV : HasAlternatingRankSum ↥(nonzeroLocus Y ∩ tubeNbhd Y) 0 := hasAlternatingRankSum_map_homeomorph (nonzeroTubeHomeomorphProdIooCircle hY).symm (hasAlternatingRankSum_prod_Ioo_prod_circle_zero hb)
  have hUnion : HasAlternatingRankSum ↥(nonzeroLocus Y ∪ tubeNbhd Y) a := hasAlternatingRankSum_map_homeomorph (unionHomeomorph hY).symm ha
  have hfU := (mv.2.1 (hasFiniteHomology_of_hasAlternatingRankSum hUnion) (hasFiniteHomology_of_hasAlternatingRankSum hUV)).1
  obtain ⟨c, hc⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 _ hfU
  have h2 := mv.1 c b 0 hc hV hUV
  have h3 := hasAlternatingRankSum_unique hUnion h2
  have : c = a - b := by omega
  subst this
  exact hasAlternatingRankSum_map_homeomorph (nonzeroLocusHomeomorph Y) hc

end FourManifoldQuotient.LineArrangementComplement
