import MonopoleEquations.QuotientGluingModel.LogRadialChart

open scoped Topology
open Set Filter

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient

def radialDataSet (s : ℝ) (I : Set ℝ) (Q : Set (ℝ × ℝ)) (pt : ℂ) (er : ℂ → ℝ) : Set ComplexTwoSpace :=
  {p | p.1 ≠ 0 ∧ scaledLogNorm s p.1 ∈ I ∧ (p.2 ≠ 0 ∧ p.2 ≠ pt) ∧ er p.2 < 90 ∧ (scaledLogNorm s p.1, er p.2) ∈ Q}

namespace LinearFractionalCoordChange
variable {m : LinearFractionalCoordChange} {pt : ℂ} {er : ℂ → ℝ}

theorem IsLogRadialChart.exp_mul_ne_zero_and_norm_lt_one (hm : m.IsLogRadialChart pt er) {r : ℝ} (hr : r < 90) (v : Circle) :
    ((Real.exp ((r - m.logShift) / m.logScale) : ℂ) * v) ≠ 0 ∧ ‖(Real.exp ((r - m.logShift) / m.logScale) : ℂ) * v‖ < 1 := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero v), ?_⟩
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    ← Real.exp_zero]
  exact Real.exp_lt_exp.2 <| div_neg_of_neg_of_pos (by linarith [hm.ninety_le_logShift]) hm.logScale_pos

theorem IsLogRadialChart.radial_invMap_exp_mul (hm : m.IsLogRadialChart pt er) {r : ℝ} (hr : r < 90) (v : Circle) :
    er (m.invMap ((Real.exp ((r - m.logShift) / m.logScale) : ℂ) * v)) = r := by
  obtain ⟨h0, h1⟩ := hm.exp_mul_ne_zero_and_norm_lt_one hr v
  rw [hm.radial_eq, map_invMap hm.det_ne_zero (hm.inv_denoms_ne_zero_of_mem_punctured_ball _ h0 h1).1, logNorm_exp_mul_circle]
  field_simp [hm.logScale_pos.ne']
  ring

theorem IsLogRadialChart.exp_radial_eq_exp_logNorm (hm : m.IsLogRadialChart pt er) (w : ℂ) :
    Real.exp ((er w - m.logShift) / m.logScale) = Real.exp (logNorm (m.map w)) := by
  rw [hm.radial_eq]; congr 1; field_simp [hm.logScale_pos.ne']; ring

def polarCoordHomeomorph {s : ℝ} (hs : s ≠ 0) (hm : m.IsLogRadialChart pt er) (I : Set ℝ) (Q : Set (ℝ × ℝ)) :
    ((↥(Q ∩ I ×ˢ Iio 90) × Circle) × Circle) ≃ₜ ↥(radialDataSet s I Q pt er) where
  toFun x := ⟨((Real.exp (s * x.1.1.1.1) : ℂ) * x.1.2,
      m.invMap ((Real.exp ((x.1.1.1.2 - m.logShift) / m.logScale) : ℂ) * x.2)), by
    obtain ⟨⟨⟨⟨ρ, r⟩, hq, hI, hr⟩, u⟩, v⟩ := x
    simp only [mem_Iio] at hr
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero u), ?_,
      hm.invMap_ne_zero_and_ne_puncture (hm.exp_mul_ne_zero_and_norm_lt_one hr v).1 (hm.exp_mul_ne_zero_and_norm_lt_one hr v).2, ?_, ?_⟩
    · show scaledLogNorm s _ ∈ I
      rw [scaledLogNorm_exp_mul_circle hs]; exact hI
    · show er (m.invMap _) < 90
      rw [hm.radial_invMap_exp_mul hr v]; exact hr
    · show (scaledLogNorm s _, er (m.invMap _)) ∈ Q
      rw [hm.radial_invMap_exp_mul hr v, scaledLogNorm_exp_mul_circle hs]; exact hq⟩
  invFun p := ((⟨(scaledLogNorm s p.1.1, er p.1.2), p.2.2.2.2.2, p.2.2.1, p.2.2.2.2.1⟩, circleOfNeZero p.1.1 p.2.1),
      circleOfNeZero (m.map p.1.2) (hm.map_ne_zero_of_radial_lt p.2.2.2.2.1))
  left_inv x := by
    obtain ⟨⟨⟨⟨ρ, r⟩, hq, hI, hr⟩, u⟩, v⟩ := x
    simp only [mem_Iio] at hr
    obtain ⟨h0, h1⟩ := hm.exp_mul_ne_zero_and_norm_lt_one hr v
    refine Prod.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_) ?_
    · exact scaledLogNorm_exp_mul_circle hs ρ u
    · exact hm.radial_invMap_exp_mul hr v
    · exact circleOfNeZero_exp_mul_circle (s * ρ) u (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero u))
    · apply Circle.ext
      simp only [coe_circleOfNeZero]
      rw [map_invMap hm.det_ne_zero (hm.inv_denoms_ne_zero_of_mem_punctured_ball _ h0 h1).1]
      have := congrArg Subtype.val (circleOfNeZero_exp_mul_circle ((r - m.logShift) / m.logScale) v h0)
      simpa using this
  right_inv p := by
    obtain ⟨⟨N, w⟩, hN, hI, hw, hr, hq⟩ := p
    have hf := hm.map_ne_zero_of_radial_lt hr
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact exp_mul_scaledLogNorm_mul_circleOfNeZero hs N hN
    · show m.invMap ((Real.exp ((er w - m.logShift) / m.logScale) : ℂ) * (circleOfNeZero (m.map w) hf : ℂ)) = w
      rw [hm.exp_radial_eq_exp_logNorm, exp_logNorm_mul_circleOfNeZero _ hf, invMap_map hm.det_ne_zero (denominator_ne_zero_of_map_ne_zero hf)]
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ ?_
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul <| continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    · have hz : Continuous fun x : ((↥(Q ∩ I ×ˢ Iio 90) × Circle) × Circle) =>
          (Real.exp ((x.1.1.1.2 - m.logShift) / m.logScale) : ℂ) * x.2 :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (((continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).sub
            continuous_const).div_const _))).mul (continuous_subtype_val.comp continuous_snd)
      rw [continuous_iff_continuousAt]
      intro x
      have hr : x.1.1.1.2 < 90 := x.1.1.2.2.2
      obtain ⟨h0, h1⟩ := hm.exp_mul_ne_zero_and_norm_lt_one hr x.2
      have hg : ContinuousAt m.invMap ((Real.exp ((x.1.1.1.2 - m.logShift) / m.logScale) : ℂ) * x.2) := by
        unfold invMap
        exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.div
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt (hm.inv_denoms_ne_zero_of_mem_punctured_ball _ h0 h1).1
      exact ContinuousAt.comp (f := fun x : ((↥(Q ∩ I ×ˢ Iio 90) × Circle) × Circle) =>
          (Real.exp ((x.1.1.1.2 - m.logShift) / m.logScale) : ℂ) * x.2) hg hz.continuousAt
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) ?_
    · refine Continuous.prodMk ?_ ?_
      · rw [continuous_iff_continuousAt]; intro p
        exact ContinuousAt.comp (f := fun q : ↥(radialDataSet s I Q pt er) => q.1.1) (continuousAt_scaledLogNorm s p.2.1)
          (continuous_fst.comp continuous_subtype_val).continuousAt
      · rw [continuous_iff_continuousAt]; intro p
        exact ContinuousAt.comp (f := fun q : ↥(radialDataSet s I Q pt er) => q.1.2)
          (hm.continuousAt_radial (hm.map_ne_zero_of_radial_lt p.2.2.2.2.1)) (continuous_snd.comp continuous_subtype_val).continuousAt
    · exact continuous_circleOfNeZero (continuous_fst.comp continuous_subtype_val) _
    · have : Continuous fun p : ↥(radialDataSet s I Q pt er) => m.map p.1.2 := by
        rw [continuous_iff_continuousAt]; intro p
        exact ContinuousAt.comp (f := fun q : ↥(radialDataSet s I Q pt er) => q.1.2)
          (continuousAt_map (denominator_ne_zero_of_map_ne_zero (hm.map_ne_zero_of_radial_lt p.2.2.2.2.1))) (continuous_snd.comp continuous_subtype_val).continuousAt
      exact continuous_circleOfNeZero this _

theorem IsLogRadialChart.hasFiniteHomology_radialDataSet [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumProdCircleZero] {s : ℝ} (hs : s ≠ 0) (hm : m.IsLogRadialChart pt er) (I : Set ℝ)
    (Q : Set (ℝ × ℝ)) (hQ : HasFiniteHomology ↥(Q ∩ I ×ˢ Iio 90)) : HasFiniteHomology ↥(radialDataSet s I Q pt er) :=
  hasFiniteHomology_of_homeomorph (polarCoordHomeomorph hs hm I Q) (hasFiniteHomology_prod_circle (hasFiniteHomology_prod_circle hQ))

end LinearFractionalCoordChange
end RadialRegionHomology
end MonopoleEquations
