import MonopoleEquations.QuotientGluingModel.RadialDataSetHomology
import Mathlib.Analysis.Convex.Contractible

open Set

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient MonopoleEquations.BubbleGluing

theorem add_mul_ne_zero_of_norm_lt_one (c0 c1 z : ℂ) (hz : z ≠ 0) (h1 : ‖z‖ < 1)
    (h : (c0 = 0 ∧ c1 ≠ 0) ∨ (c0 ≠ 0 ∧ ‖c1‖ ≤ ‖c0‖)) : c0 + c1 * z ≠ 0 := by
  rcases h with ⟨rfl, h⟩ | ⟨h0, h⟩
  · simpa using And.intro h hz
  · intro he
    have : ‖c0‖ = ‖c1‖ * ‖z‖ := by
      rw [← norm_mul, show c0 = -(c1 * z) by linear_combination he, norm_neg]
    have hc : 0 < ‖c0‖ := norm_pos_iff.2 h0
    nlinarith [norm_nonneg z, norm_nonneg c1]

theorem isLogRadialChart_transitionAtZero (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 90 ≤ b) (er : ℂ → ℝ)
    (her : ∀ w, er w = a * logNorm (transitionAtZero w) + b) : (⟨2, 0, -1, 2, a, b⟩ : LinearFractionalCoordChange).IsLogRadialChart 1 er where
  logScale_pos := ha
  ninety_le_logShift := hb
  radial_eq w := by rw [her]; simp only [LinearFractionalCoordChange.map, transitionAtZero]; ring_nf
  det_ne_zero := by norm_num
  eq_zero_or_eq_of_num_eq_zero w h := Or.inl (by simpa using h)
  inv_denoms_ne_zero_of_mem_punctured_ball z hz h1 := by
    refine ⟨fun h => add_mul_ne_zero_of_norm_lt_one 2 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one 0 2 z hz h1 (Or.inl ⟨rfl, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one (-2) 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h)⟩

theorem isLogRadialChart_transitionAtInfinity (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 90 ≤ b) (er : ℂ → ℝ)
    (her : ∀ w, er w = a * logNorm (transitionAtInfinity w) + b) : (⟨0, 2, 2, -1, a, b⟩ : LinearFractionalCoordChange).IsLogRadialChart 1 er where
  logScale_pos := ha
  ninety_le_logShift := hb
  radial_eq w := by rw [her]; simp only [LinearFractionalCoordChange.map, transitionAtInfinity]; ring_nf
  det_ne_zero := by norm_num
  eq_zero_or_eq_of_num_eq_zero w h := by norm_num at h
  inv_denoms_ne_zero_of_mem_punctured_ball z hz h1 := by
    refine ⟨fun h => add_mul_ne_zero_of_norm_lt_one 0 (-2) z hz h1 (Or.inl ⟨rfl, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one 2 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination -h),
      fun h => add_mul_ne_zero_of_norm_lt_one (-2) 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h)⟩

theorem isLogRadialChart_localCoordAtOne (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 90 ≤ b) (er : ℂ → ℝ)
    (her : ∀ w, er w = a * logNorm (localCoordAtOne w) + b) : (⟨2, -2, 1, 1, a, b⟩ : LinearFractionalCoordChange).IsLogRadialChart 1 er where
  logScale_pos := ha
  ninety_le_logShift := hb
  radial_eq w := by rw [her]; simp only [LinearFractionalCoordChange.map, localCoordAtOne]; ring_nf
  det_ne_zero := by norm_num
  eq_zero_or_eq_of_num_eq_zero w h := Or.inr (by linear_combination h / 2)
  inv_denoms_ne_zero_of_mem_punctured_ball z hz h1 := by
    refine ⟨fun h => add_mul_ne_zero_of_norm_lt_one 2 (-1) z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one 2 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one 0 2 z hz h1 (Or.inl ⟨rfl, by norm_num⟩) (by linear_combination h)⟩

theorem isLogRadialChart_id (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 90 ≤ b) (er : ℂ → ℝ)
    (her : ∀ w, er w = a * logNorm w + b) : (⟨1, 0, 0, 1, a, b⟩ : LinearFractionalCoordChange).IsLogRadialChart 1 er where
  logScale_pos := ha
  ninety_le_logShift := hb
  radial_eq w := by rw [her]; simp only [LinearFractionalCoordChange.map]; ring_nf
  det_ne_zero := by norm_num
  eq_zero_or_eq_of_num_eq_zero w h := Or.inl (by simpa using h)
  inv_denoms_ne_zero_of_mem_punctured_ball z hz h1 := by
    refine ⟨fun h => add_mul_ne_zero_of_norm_lt_one 1 0 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one 0 1 z hz h1 (Or.inl ⟨rfl, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one (-1) 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h)⟩

theorem isLogRadialChart_inv (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 90 ≤ b) (er : ℂ → ℝ)
    (her : ∀ w, er w = -(a * logNorm w) + b) : (⟨0, 1, 1, 0, a, b⟩ : LinearFractionalCoordChange).IsLogRadialChart 1 er where
  logScale_pos := ha
  ninety_le_logShift := hb
  radial_eq w := by
    rw [her]; simp only [LinearFractionalCoordChange.map, logNorm, zero_mul, zero_add, one_mul, add_zero, one_div, norm_inv,
      Real.log_inv]; ring
  det_ne_zero := by norm_num
  eq_zero_or_eq_of_num_eq_zero w h := by norm_num at h
  inv_denoms_ne_zero_of_mem_punctured_ball z hz h1 := by
    refine ⟨fun h => add_mul_ne_zero_of_norm_lt_one 0 (-1) z hz h1 (Or.inl ⟨rfl, by norm_num⟩) (by linear_combination h),
      fun h => add_mul_ne_zero_of_norm_lt_one 1 0 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination -h),
      fun h => add_mul_ne_zero_of_norm_lt_one (-1) 1 z hz h1 (Or.inr ⟨by norm_num, by norm_num⟩) (by linear_combination h)⟩

theorem exists_isLogRadialChart_neighborOffset (g : GluingData) (hs : 0 < g.heightUnit) (D : TubeFace) (j : Fin 3) : ∃ m : LinearFractionalCoordChange, m.IsLogRadialChart 1 (g.neighborOffset D j) := by
  have ha : 0 < 1 / g.heightUnit := by positivity
  cases D <;> fin_cases j
  all_goals first
    | (refine ⟨_, isLogRadialChart_transitionAtZero _ ha (2000 / 3) (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_transitionAtZero _ ha 3000 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_transitionAtInfinity _ ha 3000 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_transitionAtInfinity _ ha 1000 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_transitionAtInfinity _ ha (2000 / 3) (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_localCoordAtOne _ ha (2000 / 3) (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_localCoordAtOne _ ha 2000 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_localCoordAtOne _ ha 1000 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_id _ ha 500 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_id _ ha (1000 / 3) (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_inv _ ha (1000 / 3) (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)
    | (refine ⟨_, isLogRadialChart_inv _ ha 500 (by norm_num) _ (fun w => ?_)⟩; simp [GluingData.neighborOffset, GluingData.scaledLogNorm]; ring1)

def logNormBandSet (s : ℝ) (I : Set ℝ) (pt : ℂ) : Set ComplexTwoSpace := {p | p.1 ≠ 0 ∧ scaledLogNorm s p.1 ∈ I ∧ (p.2 ≠ 0 ∧ p.2 ≠ pt)}

def logNormBandHomeomorph {s : ℝ} (hs : s ≠ 0) (I : Set ℝ) (pt : ℂ) :
    ((↥{w : ℂ | w ≠ 0 ∧ w ≠ pt} × ↥I) × Circle) ≃ₜ ↥(logNormBandSet s I pt) where
  toFun x := ⟨((Real.exp (s * x.1.2.1) : ℂ) * x.2, x.1.1.1), by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _), ?_,
      x.1.1.2⟩
    show scaledLogNorm s _ ∈ I
    rw [scaledLogNorm_exp_mul_circle hs]; exact x.1.2.2⟩
  invFun p := ((⟨p.1.2, p.2.2.2⟩, ⟨scaledLogNorm s p.1.1, p.2.2.1⟩), circleOfNeZero p.1.1 p.2.1)
  left_inv x := by
    refine Prod.ext (Prod.ext rfl (Subtype.ext (scaledLogNorm_exp_mul_circle hs _ _))) (circleOfNeZero_exp_mul_circle _ _
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)))
  right_inv p := Subtype.ext (Prod.ext (exp_mul_scaledLogNorm_mul_circleOfNeZero hs _ p.2.1) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))).mul
      (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
    · apply Continuous.subtype_mk
      rw [continuous_iff_continuousAt]; intro p
      exact ContinuousAt.comp (f := fun q : ↥(logNormBandSet s I pt) => q.1.1) (continuousAt_scaledLogNorm s p.2.1)
        (continuous_fst.comp continuous_subtype_val).continuousAt
    · exact continuous_circleOfNeZero (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1)

theorem hasFiniteHomology_logNormBandSet [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumProdCircleZero] [Fact AlternatingRankSumPuncturedPlaneAndArrangement] {s : ℝ} (hs : s ≠ 0) (I : Set ℝ)
    (hc : Convex ℝ I) (hne : I.Nonempty) (pt : ℂ) : HasFiniteHomology ↥(logNormBandSet s I pt) := by
  have : ContractibleSpace ↥I := hc.contractibleSpace hne
  have h1 := (Fact.out : AlternatingRankSumPuncturedPlaneAndArrangement).1 {0, pt}
  have h2 : (((({0, pt} : Finset ℂ)) : Set ℂ)ᶜ) = {w : ℂ | w ≠ 0 ∧ w ≠ pt} := by
    ext w; simp
  obtain ⟨d, hd, -⟩ := h1
  have hB : HasFiniteHomology ↥{w : ℂ | w ≠ 0 ∧ w ≠ pt} := hasFiniteHomology_congr_set h2 ⟨d, hd⟩
  exact hasFiniteHomology_of_homeomorph (logNormBandHomeomorph hs I pt) (hasFiniteHomology_prod_circle (hasFiniteHomology_prod_contractible _ hB))

end RadialRegionHomology
end MonopoleEquations
