import FourManifoldQuotient.RankSumHomology.GenericLocusOpenCover

open scoped Manifold ContDiff Topology ContinuousMap
open Set Metric Function

namespace FourManifoldQuotient
namespace RotationInvariantAlternatingRankSum

abbrev puncturedPlane : Set ℂ := ({0} : Set ℂ)ᶜ

theorem norm_ofReal_mul_mul_one_add_norm_lt {x s : ℂ} (h : ‖s‖ * (1 + ‖x‖) < 1 / 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖(t : ℂ) * s‖ * (1 + ‖x‖) < 1 / 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have := mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (norm_nonneg s))
    (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)
  nlinarith

noncomputable def sndZeroNbhdHomotopyEquiv : ↥sndZeroNbhd ≃ₕ ↥puncturedPlane where
  toFun := ⟨fun u => ⟨u.1.1, Set.mem_compl_singleton_iff.2 u.2.1⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  invFun := ⟨fun z => ⟨(z.1, 0), Set.mem_compl_singleton_iff.1 z.2, by simp⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  left_inv := ⟨{
    toFun := fun q => ⟨(q.2.1.1, ((q.1 : ℝ) : ℂ) * q.2.1.2), q.2.2.1,
      norm_ofReal_mul_mul_one_add_norm_lt q.2.2.2 q.1.2.1 q.1.2.2⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun u => Subtype.ext (Prod.ext rfl (by simp))
    map_one_left := fun u => Subtype.ext (Prod.ext rfl (by simp)) }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id ↥puncturedPlane) using 1
    ext; rfl

noncomputable def retractRadius (x : ℂ) : ℝ := 1 / (4 * (1 + ‖x‖))

theorem retractRadius_pos (x : ℂ) : 0 < retractRadius x := by unfold retractRadius; positivity

theorem retractRadius_mul_one_add_norm (x : ℂ) : retractRadius x * (1 + ‖x‖) = 1 / 4 := by
  unfold retractRadius; have : (0 : ℝ) < 1 + ‖x‖ := by positivity
  field_simp

@[fun_prop] theorem continuous_retractRadius : Continuous retractRadius :=
  Continuous.div continuous_const (by fun_prop) fun x => by positivity

theorem mk_interpolatedRadius_mem_puncturedSndZeroNbhd {x s : ℂ} (hx : x ≠ 0) (hs : s ≠ 0) (hU : ‖s‖ * (1 + ‖x‖) < 1 / 2) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (x, ((((1 - t) * retractRadius x + t * ‖s‖ : ℝ)) : ℂ) * (s / ((‖s‖ : ℝ) : ℂ))) ∈ puncturedSndZeroNbhd := by
  have hr := retractRadius_pos x
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hm : 0 < (1 - t) * retractRadius x + t * ‖s‖ := by
    rcases eq_or_lt_of_le h0 with h | h
    · subst h; simpa using hr
    · nlinarith [mul_pos h hsn, mul_nonneg (sub_nonneg.2 h1) hr.le]
  have hn : ‖((((1 - t) * retractRadius x + t * ‖s‖ : ℝ)) : ℂ) * (s / ((‖s‖ : ℝ) : ℂ))‖ =
      (1 - t) * retractRadius x + t * ‖s‖ := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_norm, abs_of_pos hm, div_self hsn.ne', mul_one]
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · rw [hn]
    have := retractRadius_mul_one_add_norm x
    have hx1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hx1.le, mul_nonneg h0 hx1.le]
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne')
      (div_ne_zero hs (Complex.ofReal_ne_zero.2 hsn.ne'))

end RotationInvariantAlternatingRankSum
end FourManifoldQuotient
