import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.ComplexCoordinatesTriangularMaps
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BlendedMetricSmoothness
open BubbleGluing IsSmoothNearCalculus

variable {x : RealFourSpace}

theorem isSmoothNear_comp {f : RealFourSpace → ℝ} {g : ℝ → ℝ} (hf : IsSmoothNear f x) (hg : IsSmoothNear g (f x)) : IsSmoothNear (fun y => g (f y)) x :=
  UniformDerivBoundsComposition.isSmoothNear_comp hg hf

theorem isSmoothNear_mul {f g : RealFourSpace → ℝ} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.mul h2

theorem isSmoothNear_smoothStep {f : RealFourSpace → ℝ} (hf : IsSmoothNear f x) : IsSmoothNear (fun y => smoothStep (f y)) x :=
  isSmoothNear_comp hf (isSmoothNear_of_contDiff Real.smoothTransition.contDiff _)

theorem isSmoothNear_inv {f : RealFourSpace → ℝ} (hf : IsSmoothNear f x) (h : f x ≠ 0) : IsSmoothNear (fun y => (f y)⁻¹) x := by
  refine isSmoothNear_comp hf ?_
  filter_upwards [isOpen_ne.mem_nhds h] with t ht using contDiffAt_inv ℝ ht

theorem isSmoothNear_div {f g : RealFourSpace → ℝ} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) (h : g x ≠ 0) :
    IsSmoothNear (fun y => f y / g y) x := by
  simp_rw [div_eq_mul_inv]; exact isSmoothNear_mul hf (isSmoothNear_inv hg h)

theorem isSmoothNear_log {f : RealFourSpace → ℝ} (hf : IsSmoothNear f x) (h : f x ≠ 0) : IsSmoothNear (fun y => Real.log (f y)) x := by
  refine isSmoothNear_comp hf ?_
  filter_upwards [isOpen_ne.mem_nhds h] with t ht using Real.contDiffAt_log.mpr ht

theorem isSmoothNear_fun_const (c : ℝ) : IsSmoothNear (fun _ : RealFourSpace => c) x := isSmoothNear_const c x

theorem isSmoothNear_fun_add {f g : RealFourSpace → ℝ} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x :=
  isSmoothNear_add hf hg

theorem isSmoothNear_fun_sub {f g : RealFourSpace → ℝ} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y - g y) x :=
  isSmoothNear_sub hf hg

theorem isSmoothNear_height : IsSmoothNear BubblingData.height x := by
  have e : BubblingData.height = fun y : RealFourSpace => -(piLpProj ℝ 0 y) := by funext y; rfl
  rw [e]; exact isSmoothNear_of_contDiff (piLpProj ℝ (0 : Fin 4)).contDiff.neg x

variable (K : BubblingData) {p : ℝ}

theorem depth_pos_and_kappa_pos_of_numericalHypotheses (hN : K.NumericalHypotheses) : 0 < K.gluing.depth ∧ 0 < K.kappa * √K.gluing.depth ∧ 1 ≤ K.constants.lengthOffset ∧ 0 < K.kappa := by
  obtain ⟨hA, hk, -, -, hlarge⟩ := hN
  have h1 : 0 < K.kappa * √K.gluing.depth := by linarith
  have h2 : 0 < √K.gluing.depth := by
    by_contra h; push Not at h
    have : K.kappa * √K.gluing.depth ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le h
    linarith
  exact ⟨Real.sqrt_pos.mp h2, h1, hA, hk⟩

theorem widthOfDepth_pos_of_isAdmissibleHeightDepth {ah b : ℝ} (h : K.IsAdmissibleHeightDepth p ah b) : 0 < K.widthOfDepth p b := by
  obtain ⟨h1, h2, -, h4⟩ := h
  nlinarith

section
variable {K} {σ : ℝ}
variable (hN : K.NumericalHypotheses) (hP : K.IsRegularPoint p σ x)
include hN hP

theorem isSmoothNear_baseDepth : IsSmoothNear K.baseDepth x := isSmoothNear_comp_realFourSpaceToComplexPair_snd hP.2.1

theorem isSmoothNear_widthAt [Fact ProfileJetBounds] : IsSmoothNear (K.widthAt p) x := by
  have h := ((Fact.out : ProfileJetBounds).1 K hN p _ _ hP.2.2.2).2.1
  have hi : IsSmoothNear (fun y : RealFourSpace => ((p, K.baseDepth y) : ℝ × ℝ)) x := by
    filter_upwards [isSmoothNear_baseDepth hN hP] with y hy using contDiffAt_const.prodMk hy
  exact UniformDerivBoundsComposition.isSmoothNear_comp (F := fun z : ℝ × ℝ => K.widthOfDepth z.1 z.2) (h := fun y : RealFourSpace => ((p, K.baseDepth y) : ℝ × ℝ)) h hi

theorem widthAt_pos : 0 < K.widthAt p x := widthOfDepth_pos_of_isAdmissibleHeightDepth K hP.2.2.2

theorem isSmoothNear_shiftedHeight : IsSmoothNear K.shiftedHeight x := by
  have e : K.shiftedHeight = fun y => BubblingData.height y + K.baseDepth y / 2 := rfl
  rw [e]; exact isSmoothNear_fun_add isSmoothNear_height (isSmoothNear_div (isSmoothNear_baseDepth hN hP) (isSmoothNear_fun_const 2) two_ne_zero)

theorem isSmoothNear_widthCutoff [Fact ProfileJetBounds] : IsSmoothNear (K.widthCutoff p) x := by
  have e : K.widthCutoff p = fun y => smoothStep (5 * (K.shiftedHeight y / K.widthAt p y) - 2) := rfl
  rw [e]
  exact isSmoothNear_smoothStep (isSmoothNear_fun_sub (isSmoothNear_mul (isSmoothNear_fun_const 5) (isSmoothNear_div (isSmoothNear_shiftedHeight hN hP) (isSmoothNear_widthAt hN hP) (widthAt_pos hN hP).ne'))
    (isSmoothNear_fun_const 2))

theorem isSmoothNear_interpolationWeight [Fact ProfileJetBounds] : IsSmoothNear (K.interpolationWeight p) x := by
  obtain ⟨hL, hkL, hA, hk⟩ := depth_pos_and_kappa_pos_of_numericalHypotheses K hN
  have hb0 : 0 ≤ K.baseDepth x := hP.2.2.2.2.1
  have hAb : K.constants.lengthOffset + K.baseDepth x ≠ 0 := by linarith
  have hbe := isSmoothNear_baseDepth hN hP
  have hMM := isSmoothNear_widthAt hN hP
  have hMMx := (widthAt_pos hN hP).ne'
  have hchb : IsSmoothNear (fun y => K.depthCutoff (K.baseDepth y)) x := by
    have e : (fun y => K.depthCutoff (K.baseDepth y)) = fun y =>
        smoothStep (Real.log ((K.constants.lengthOffset + K.baseDepth y) / (K.kappa * √K.gluing.depth)) + 1) *
        smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth y)) + 1) := rfl
    rw [e]
    have hs : IsSmoothNear (fun y => K.constants.lengthOffset + K.baseDepth y) x := isSmoothNear_fun_add (isSmoothNear_fun_const _) hbe
    refine isSmoothNear_mul (isSmoothNear_smoothStep (isSmoothNear_fun_add (isSmoothNear_log (isSmoothNear_div hs (isSmoothNear_fun_const _) hkL.ne') ?_) (isSmoothNear_fun_const 1)))
      (isSmoothNear_smoothStep (isSmoothNear_fun_add (isSmoothNear_log (isSmoothNear_div (isSmoothNear_fun_const _) hs hAb) ?_) (isSmoothNear_fun_const 1)))
    · exact div_ne_zero hAb hkL.ne'
    · exact div_ne_zero (mul_ne_zero hk.ne' hL.ne') hAb
  have hq : ∀ g : RealFourSpace → ℝ, IsSmoothNear g x → IsSmoothNear (fun y => smoothStep (g y / K.widthAt p y / K.kappa - 1)) x := fun g hg =>
    isSmoothNear_smoothStep (isSmoothNear_fun_sub (isSmoothNear_div (isSmoothNear_div hg hMM hMMx) (isSmoothNear_fun_const _) hk.ne') (isSmoothNear_fun_const 1))
  have hah' : IsSmoothNear (K.oppositeHeight p) x := by
    have e : K.oppositeHeight p = fun y => K.widthAt p y - K.baseDepth y - BubblingData.height y := rfl
    rw [e]; exact isSmoothNear_fun_sub (isSmoothNear_fun_sub hMM hbe) isSmoothNear_height
  have e : K.interpolationWeight p = fun y => 1 - BubblingData.parameterSwitch p * (K.depthCutoff (K.baseDepth y) * smoothStep (BubblingData.height y / K.widthAt p y / K.kappa - 1) *
      smoothStep (K.oppositeHeight p y / K.widthAt p y / K.kappa - 1)) := rfl
  rw [e]
  exact isSmoothNear_fun_sub (isSmoothNear_fun_const 1) (isSmoothNear_mul (isSmoothNear_fun_const _) (isSmoothNear_mul (isSmoothNear_mul hchb (hq _ isSmoothNear_height)) (hq _ hah')))

theorem isSmoothNear_potential [Fact ProfileJetBounds] : IsSmoothNear (K.potential p σ) x := by
  have h := ((Fact.out : ProfileJetBounds).1 K hN p _ _ hP.2.2.2).1
  have hi : IsSmoothNear (fun y : RealFourSpace => ((p, BubblingData.height y, K.baseDepth y) : ℝ × ℝ × ℝ)) x := by
    filter_upwards [isSmoothNear_baseDepth hN hP, isSmoothNear_height (x := x)] with y hy h2 using
      contDiffAt_const.prodMk (h2.prodMk hy)
  have h2 := UniformDerivBoundsComposition.isSmoothNear_comp (F := fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2)
    (h := fun y : RealFourSpace => ((p, BubblingData.height y, K.baseDepth y) : ℝ × ℝ × ℝ)) h hi
  show IsSmoothNear (fun y => (K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair y).2 + K.potentialPerturbation p (BubblingData.height y, K.baseDepth y)) x
  exact isSmoothNear_fun_add (isSmoothNear_comp_realFourSpaceToComplexPair_snd hP.1.2.1) h2

end
end MonopoleEquations.BlendedMetricSmoothness
