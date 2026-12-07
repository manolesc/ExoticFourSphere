import MonopoleEquations.QuotientGluingModel.ExpNegDepthAngle
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData} (C : FixedCurveCollar g)

theorem continuous_collarMap_angle : Continuous fun θ : ℝ => C.collarMap (θ, 0) := by
  rw [continuous_iff_continuousAt]; intro θ
  have h := (C.isLocalDiffeomorphAt θ 0 (by norm_num)).contMDiffAt.continuousAt
  exact h.comp (f := fun θ : ℝ => (θ, (0 : ℝ))) (continuous_id.prodMk continuous_const).continuousAt

def collarMapIm (θ : ℝ) : ℝ := (C.collarMap (θ, 0)).im

theorem continuous_collarMapIm : Continuous (collarMapIm C) := continuous_im.comp (continuous_collarMap_angle C)
theorem strictMono_collarMapIm : StrictMono (collarMapIm C) := C.strictMono_im_map_zero

theorem collarMapIm_add_two_pi (θ : ℝ) : collarMapIm C (θ + 2 * π) = collarMapIm C θ + 4 * π := by
  unfold collarMapIm; rw [C.map_add_two_pi θ 0 (by norm_num)]; unfold GluingData.torusLattice; simp; ring

theorem collarMapIm_add_two_pi_mul_nat (θ : ℝ) (n : ℕ) : collarMapIm C (θ + 2 * π * n) = collarMapIm C θ + 4 * π * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := collarMapIm_add_two_pi C (θ + 2 * π * n)
    push_cast
    rw [show θ + 2 * π * (n + 1) = θ + 2 * π * n + 2 * π by ring, this, ih]; ring

theorem collarMapIm_sub_two_pi_mul_nat (θ : ℝ) (n : ℕ) : collarMapIm C (θ - 2 * π * n) = collarMapIm C θ - 4 * π * n := by
  have := collarMapIm_add_two_pi_mul_nat C (θ - 2 * π * n) n
  rw [sub_add_cancel] at this; linarith

theorem surjective_collarMapIm : Function.Surjective (collarMapIm C) := by
  have hpi := Real.pi_pos
  refine (continuous_collarMapIm C).surjective (tendsto_atTop_atTop_of_monotone (strictMono_collarMapIm C).monotone fun b => ?_)
    (tendsto_atBot_atBot_of_monotone (strictMono_collarMapIm C).monotone fun b => ?_)
  · obtain ⟨n, hn⟩ := exists_nat_ge ((b - collarMapIm C 0) / (4 * π))
    refine ⟨0 + 2 * π * n, ?_⟩
    rw [collarMapIm_add_two_pi_mul_nat]; rw [div_le_iff₀ (by positivity)] at hn; linarith
  · obtain ⟨n, hn⟩ := exists_nat_ge ((collarMapIm C 0 - b) / (4 * π))
    refine ⟨0 - 2 * π * n, ?_⟩
    rw [collarMapIm_sub_two_pi_mul_nat]; rw [div_le_iff₀ (by positivity)] at hn; linarith

def collarMapImOrderIso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (collarMapIm C) (strictMono_collarMapIm C) (surjective_collarMapIm C)

def angleOfCollarMapIm (v : ℝ) : ℝ := (collarMapImOrderIso C).symm v

theorem collarMapIm_angleOfCollarMapIm (v : ℝ) : collarMapIm C (angleOfCollarMapIm C v) = v := (collarMapImOrderIso C).apply_symm_apply v

theorem continuous_angleOfCollarMapIm : Continuous (angleOfCollarMapIm C) := (collarMapImOrderIso C).symm.continuous

theorem angleOfCollarMapIm_add_four_pi (v : ℝ) : angleOfCollarMapIm C (v + 4 * π) = angleOfCollarMapIm C v + 2 * π := by
  apply (strictMono_collarMapIm C).injective
  rw [collarMapIm_angleOfCollarMapIm, collarMapIm_add_two_pi, collarMapIm_angleOfCollarMapIm]

def collarMapReAlongCurve (v : ℝ) : ℝ := (C.collarMap (angleOfCollarMapIm C v, 0)).re

theorem continuous_collarMapReAlongCurve : Continuous (collarMapReAlongCurve C) := continuous_re.comp ((continuous_collarMap_angle C).comp (continuous_angleOfCollarMapIm C))

theorem collarMap_angleOfCollarMapIm (v : ℝ) : C.collarMap (angleOfCollarMapIm C v, 0) = (collarMapReAlongCurve C v : ℂ) + v * I := by
  apply Complex.ext <;> simp [collarMapReAlongCurve]; exact collarMapIm_angleOfCollarMapIm C v

theorem two_mul_areaCoord_collarMapReAlongCurve (v : ℝ) : 2 * g.areaCoord (collarMapReAlongCurve C v) = -g.twists.angularTwist v := by
  have h := (C.reflection_map_neg (angleOfCollarMapIm C v) 0 (by norm_num)).2
  rw [neg_zero] at h
  have hv : (C.collarMap (angleOfCollarMapIm C v, 0)).im = v := collarMapIm_angleOfCollarMapIm C v
  unfold collarMapReAlongCurve; rw [hv] at h; linarith
end

section
variable (g : GluingData)

theorem strictMono_areaCoord : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

theorem areaCoord_zero : g.areaCoord 0 = 0 := by have := g.areaCoord_neg 0; rw [neg_zero] at this; linarith

theorem areaCoord_half_depth : g.areaCoord (g.depth / 2) = 1 / 2 := by
  have h1 := g.areaCoord_add_depth (-(g.depth / 2)); have h2 := g.areaCoord_neg (g.depth / 2)
  rw [show -(g.depth / 2) + g.depth = g.depth / 2 by ring] at h1; linarith

theorem areaCoord_neg_half_depth : g.areaCoord (-(g.depth / 2)) = -(1 / 2) := by rw [g.areaCoord_neg, areaCoord_half_depth]

theorem areaCoord_neg_depth : g.areaCoord (-g.depth) = -1 := by
  have h1 := g.areaCoord_add_depth (-g.depth); rw [neg_add_cancel, areaCoord_zero] at h1; linarith

theorem angularTwist_eq_zero {v : ℝ} (h1 : 14 / 5 - 2 * π ≤ v) (h2 : v ≤ 2) : g.twists.angularTwist v = 0 := g.twists.angularTwist_eq_zero v h1 h2

theorem angularTwist_eq_one {v : ℝ} (h1 : 14 / 5 ≤ v) (h2 : v ≤ 2 * π + 2) : g.twists.angularTwist v = 1 := by
  have := g.twists.angularTwist_add_two_pi (v - 2 * π)
  rw [sub_add_cancel, g.twists.angularTwist_eq_zero (v - 2 * π) (by linarith) (by linarith)] at this; linarith

theorem angularTwist_add_four_pi_eq_two {v : ℝ} (h1 : 14 / 5 - 2 * π ≤ v) (h2 : v ≤ 2) : g.twists.angularTwist (v + 4 * π) = 2 := by
  have e1 := g.twists.angularTwist_add_two_pi (v + 2 * π)
  have e2 := g.twists.angularTwist_add_two_pi v
  rw [show v + 2 * π + 2 * π = v + 4 * π by ring] at e1
  rw [e1, e2, g.twists.angularTwist_eq_zero v h1 h2]; norm_num

theorem heightFunction_half_mem_Ioo (C : FixedCurveCollar g) : 0 < C.heightFunction (1 / 2) ∧ C.heightFunction (1 / 2) < g.heightUnit := by
  have hm : StrictMonoOn C.heightFunction (Ioo (-1) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) C.contDiffOn_height.continuousOn
    intro x hx; rw [interior_Ioo] at hx
    exact C.deriv_height_pos x (abs_lt.2 hx)
  have h0 : C.heightFunction 0 = 0 := by have := C.height_neg 0; rw [neg_zero] at this; linarith
  constructor
  · rw [← h0]; exact hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  · have := C.abs_height_lt_heightUnit (1 / 2) (by norm_num); exact (abs_lt.1 this).2
end

end MonopoleEquations.BubbleCollarCurves
