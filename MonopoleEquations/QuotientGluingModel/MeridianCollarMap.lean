import MonopoleEquations.QuotientGluingModel.MeridianBubbleMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
open scoped ComplexConjugate Real Topology
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MeridianConstruction
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

lemma strictMono_areaCoord (g : GluingData) : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

lemma areaCoord_zero (g : GluingData) : g.areaCoord 0 = 0 := by
  have := g.areaCoord_neg 0; simp at this; linarith

lemma angularTwist_eq_zero_of_abs_le_one (g : GluingData) {y : ℝ} (hy : |y| ≤ 1) : g.twists.angularTwist y = 0 := by
  have h := abs_le.1 hy
  exact g.twists.angularTwist_eq_zero y (by linarith [Real.pi_gt_three]) (by linarith)

lemma heightFunction_zero (C : FixedCurveCollar g) : C.heightFunction 0 = 0 := by
  have := C.height_neg 0; simp at this; linarith

lemma heightFunction_nonneg (C : FixedCurveCollar g) {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : 0 ≤ C.heightFunction h := by
  have hm : StrictMonoOn C.heightFunction (Ioo (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) C.contDiffOn_height.continuousOn
      (fun x hx => C.deriv_height_pos x (by rw [interior_Ioo] at hx; exact abs_lt.2 hx))
  rcases h0.eq_or_lt with e | e
  · rw [← e, heightFunction_zero]
  · rw [← heightFunction_zero C]
    exact (hm ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ e).le

lemma continuousAt_collarMap (C : FixedCurveCollar g) (θ n : ℝ) (hn : |n| < 1) : ContinuousAt C.collarMap (θ, n) :=
  (C.isLocalDiffeomorphAt θ n hn).contMDiffAt.continuousAt

lemma continuousAt_collarMap_normalCoord (C : FixedCurveCollar g) (θ n : ℝ) (hn : |n| < 1) : ContinuousAt (fun n : ℝ => C.collarMap (θ, n)) n :=
  (continuousAt_collarMap C θ n hn).comp (f := fun n : ℝ => (θ, n)) (by fun_prop)

lemma torusLattice_im (g : GluingData) : (g.torusLattice (-1) 2).im = 4 * π := by
  simp [GluingData.torusLattice]; ring

lemma im_collarMap_add_nat_mul_two_pi (C : FixedCurveCollar g) (θ : ℝ) (m : ℕ) :
    (C.collarMap (θ + m * (2 * π), 0)).im = (C.collarMap (θ, 0)).im + m * (4 * π) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : θ + ((m + 1 : ℕ) : ℝ) * (2 * π) = (θ + m * (2 * π)) + 2 * π := by push_cast; ring
    rw [e, C.map_add_two_pi _ _ (by simp), Complex.add_im, ih, torusLattice_im]; push_cast; ring

lemma exists_collarMap_eq_zero (C : FixedCurveCollar g) : ∃ θ₀ : ℝ, C.collarMap (θ₀, 0) = 0 := by
  set f : ℝ → ℝ := fun θ => (C.collarMap (θ, 0)).im with hf
  have fc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    have := (continuousAt_collarMap C θ 0 (by simp)).comp (f := fun θ : ℝ => (θ, (0 : ℝ))) (by fun_prop)
    exact Complex.continuous_im.continuousAt.comp this
  set y0 := f 0
  set m : ℕ := ⌈|y0|⌉₊
  have hm : |y0| ≤ m := Nat.le_ceil _
  have hpi := Real.pi_gt_three
  have fb : f (0 + m * (2 * π)) = y0 + m * (4 * π) := im_collarMap_add_nat_mul_two_pi C 0 m
  have fa : f (-(m * (2 * π))) = y0 - m * (4 * π) := by
    have := im_collarMap_add_nat_mul_two_pi C (-(m * (2 * π))) m
    simp only [neg_add_cancel] at this
    show (C.collarMap (-(m * (2 * π)), 0)).im = _
    have h2 : f 0 = (C.collarMap (0, 0)).im := rfl
    linarith
  have hab : -(m * (2 * π)) ≤ 0 + m * (2 * π) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have h0 : (0 : ℝ) ∈ Icc (f (-(m * (2 * π)))) (f (0 + m * (2 * π))) := by
    rw [fa, fb]
    have h1 := neg_abs_le y0; have h2 := le_abs_self y0
    constructor <;> nlinarith
  obtain ⟨θ₀, -, hθ⟩ := intermediate_value_Icc hab fc.continuousOn h0
  refine ⟨θ₀, ?_⟩
  have hr := C.reflection_map_neg θ₀ 0 (by simp)
  rw [neg_zero] at hr
  have him : (C.collarMap (θ₀, 0)).im = 0 := hθ
  have hS : g.areaCoord (C.collarMap (θ₀, 0)).re = 0 := by
    have := hr.2; rw [him, angularTwist_eq_zero_of_abs_le_one g (by simp)] at this; linarith
  have hre : (C.collarMap (θ₀, 0)).re = 0 := (strictMono_areaCoord g).injective (by rw [hS, areaCoord_zero])
  exact Complex.ext (by simpa using hre) (by simpa using him)

lemma continuousAt_localCoordAtOne_one : ContinuousAt localCoordAtOne 1 := by
  unfold localCoordAtOne
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)

lemma exists_radius_collarMap_small (C : FixedCurveCollar g) {θ₀ : ℝ} (h0 : C.collarMap (θ₀, 0) = 0) {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℝ, |n| ≤ r →
      ‖C.collarMap (θ₀, n)‖ < 1 / 2 ∧ ‖localCoordAtOne (exp (C.collarMap (θ₀, n)))‖ ≤ a := by
  have c1 := continuousAt_collarMap_normalCoord C θ₀ 0 (by simp)
  have c2 : ContinuousAt (fun n : ℝ => localCoordAtOne (exp (C.collarMap (θ₀, n)))) 0 := by
    have e : exp (C.collarMap (θ₀, 0)) = 1 := by rw [h0, Complex.exp_zero]
    have hX : ContinuousAt localCoordAtOne (exp (C.collarMap (θ₀, 0))) := by rw [e]; exact continuousAt_localCoordAtOne_one
    exact hX.comp (f := fun n : ℝ => exp (C.collarMap (θ₀, n))) (Complex.continuous_exp.continuousAt.comp c1)
  obtain ⟨d1, hd1, h1⟩ := Metric.continuousAt_iff.1 c1 (1 / 2) (by norm_num)
  obtain ⟨d2, hd2, h2⟩ := Metric.continuousAt_iff.1 c2 a ha
  refine ⟨min (min d1 d2) 1 / 2, by positivity, ?_, fun n hn => ?_⟩
  · have := min_le_right (min d1 d2) 1; linarith
  have hm1 := min_le_left (min d1 d2) 1
  have hm2 := min_le_left d1 d2; have hm3 := min_le_right d1 d2
  have hpos : 0 < min (min d1 d2) 1 := by positivity
  have hd : dist n 0 < d1 ∧ dist n 0 < d2 := by
    rw [Real.dist_eq, sub_zero]; constructor <;> linarith
  have a1 := h1 hd.1; have a2 := h2 hd.2
  rw [h0, dist_zero_right] at a1
  simp only [h0, Complex.exp_zero, dist_eq_norm] at a2
  have x1 : localCoordAtOne 1 = 0 := by simp [localCoordAtOne]
  rw [x1, sub_zero] at a2
  exact ⟨a1, a2.le⟩

end MonopoleEquations.MeridianConstruction
