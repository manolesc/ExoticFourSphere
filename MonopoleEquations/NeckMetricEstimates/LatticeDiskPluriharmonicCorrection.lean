import MonopoleEquations.NeckMetricEstimates.LatticeDiskFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.LatticeDiskPotentialFrame
open BubbleGluing

def horizontalNegFibreData (K : BubblingData) (j k : ℤ) (ph : ℂ → ℂ) : HolomorphicFibreData :=
  ⟨fun y => conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k)), fun y => K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k)),
    fderiv ℝ ph⟩

def expFirstCoord (C : ℂ) (q : ℂ × ℂ) : ℂ × ℂ := (exp (C + q.1), q.2)

def pluriharmonicCorrection (C : ℂ) (w : RealFourSpace) : ℝ := (2 * (C + (realFourSpaceToComplexPair w).1)).re

theorem analyticAt_expFirstCoord (C : ℂ) (q : ℂ × ℂ) : AnalyticAt ℂ (expFirstCoord C) q :=
  ((analyticAt_const.add analyticAt_fst).cexp).prod analyticAt_snd

theorem complexDerivDet_expFirstCoord (C : ℂ) (q : ℂ × ℂ) : complexDerivDet (expFirstCoord C) q = exp (C + q.1) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => exp (C + q.1))
      (exp (C + q.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) q :=
    ((hasFDerivAt_fst).const_add C).cexp
  have h2 : HasFDerivAt (expFirstCoord C) ((exp (C + q.1) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ)) q := h1.prodMk hasFDerivAt_snd
  simp [complexDerivDet, h2.fderiv]

theorem pluriharmonicCorrection_smooth_and_complexSecondDeriv_zero (C : ℂ) (x : RealFourSpace) : IsSmoothNear (pluriharmonicCorrection C) x ∧ complexSecondDeriv (pluriharmonicCorrection C) x = 0 := by
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => 2 * (C + q.1)) (realFourSpaceToComplexPair x) :=
    analyticAt_const.mul (analyticAt_const.add analyticAt_fst)
  obtain ⟨h1, h2, -⟩ := holomorphicMapCalculus_holds.complexSecondDeriv_of_analyticAt ha
  refine ⟨?_, h2⟩
  exact isSmoothNear_comp (f := Complex.reCLM) (isSmoothNear_of_contDiff Complex.reCLM.contDiff _) h1

theorem re_eq_of_exp_eq_mul_unitVector {a : ℂ} {r t : ℝ} {w : ℂ}
    (h : exp a = (Real.exp r : ℂ) * conj (unitVector w) * exp ((t : ℂ) * I)) : a.re = r := by
  have hn := congrArg norm h
  rw [Complex.norm_exp] at hn
  have hw : w ≠ 0 := by
    rintro rfl
    simp [unitVector] at hn
  have hu : ‖unitVector w‖ = 1 := by
    simp [unitVector, hw]
  simp only [norm_mul, Complex.norm_conj, hu, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos r), mul_one] at hn
  exact Real.exp_injective hn

theorem one_lt_depth_of_numericalHypotheses {K : BubblingData} (h : K.NumericalHypotheses) : 1 < K.gluing.depth := by
  obtain ⟨-, hk, hk1, -, hlarge⟩ := h
  by_contra hc
  push_neg at hc
  have : √K.gluing.depth ≤ 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hc
  have : K.kappa * √K.gluing.depth ≤ 1 / 10 ^ 6 := by
    calc K.kappa * √K.gluing.depth ≤ K.kappa * 1 := by gcongr
      _ ≤ 1 / 10 ^ 6 := by linarith
  norm_num at this; linarith

theorem smoothStep_of_nonpos {s : ℝ} (h : s ≤ 0) : smoothStep s = 0 := Real.smoothTransition.zero_of_nonpos h

theorem fullWidth_le_widthOfDepth {K : BubblingData} (hL : 1 ≤ K.gluing.depth) (hA : 0 ≤ K.constants.lengthOffset) (p b : ℝ) : K.fullWidth ≤ K.widthOfDepth p b := by
  unfold BubblingData.widthOfDepth
  have hML : 0 ≤ K.fullWidth := by unfold BubblingData.fullWidth; linarith
  have h1 : 0 ≤ K.widthExponent p := by
    unfold BubblingData.widthExponent
    have := Real.log_nonneg hL
    have := Real.smoothTransition.nonneg p
    positivity
  have h2 := Real.smoothTransition.nonneg (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))
  have h3 : 1 ≤ Real.exp (K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))) :=
    Real.one_le_exp (mul_nonneg h1 h2)
  nlinarith

theorem widthOfDepth_eq_fullWidth {K : BubblingData} (hL : 1 ≤ K.gluing.depth) (hk : 0 < K.kappa) (p b : ℝ) (hb : K.kappa * K.gluing.depth < K.constants.lengthOffset + b) :
    K.widthOfDepth p b = K.fullWidth := by
  unfold BubblingData.widthOfDepth
  have hpos : 0 < K.constants.lengthOffset + b := by
    have : 0 < K.kappa * K.gluing.depth := by positivity
    linarith
  have h1 : Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hpos).2 hb.le)
  have h2 : 0 ≤ Real.log K.gluing.depth / 2 := by have := Real.log_nonneg hL; linarith
  rw [smoothStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg h1 h2)]
  simp

theorem potentialPerturbation_eq_of_height_lt_or_lt_depth {K : BubblingData} (hL : 1 < K.gluing.depth) (hk : 0 < K.kappa) (p ah b : ℝ)
    (h : ah < K.kappa * K.gluing.depth ∨ 3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + b) :
    K.potentialPerturbation p (ah, b) = selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (ah - K.constants.lengthOffset) + farInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (ah - K.constants.lengthOffset + b) := by
  unfold BubblingData.potentialPerturbation BubblingData.interpolatedPotential modelPotential
  simp only
  rcases h with h | h
  · have : ah / (K.kappa * K.gluing.depth) - 1 ≤ 0 := by
      have hp : 0 < K.kappa * K.gluing.depth := by positivity
      rw [sub_nonpos, div_le_one hp]; exact h.le
    rw [smoothStep_of_nonpos this]; ring
  · have hp : 0 < K.kappa * K.gluing.depth := by positivity
    rw [widthOfDepth_eq_fullWidth hL.le hk p b (by linarith)]; ring

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem interpolationWeight_eq_one {K : BubblingData} (hL : 1 < K.gluing.depth) (hk : 0 < K.kappa) (hA : 0 ≤ K.constants.lengthOffset) (p : ℝ) (x : RealFourSpace)
    (h : BubblingData.height x < K.kappa * K.gluing.depth ∨ 3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + K.baseDepth x) : K.interpolationWeight p x = 1 := by
  have hkk : K.neckCutoff p x = 0 := by
    unfold BubblingData.neckCutoff
    rcases h with h | h
    · have hM : K.fullWidth ≤ K.widthAt p x := fullWidth_le_widthOfDepth hL.le hA p _
      have hML : K.gluing.depth ≤ K.fullWidth := by unfold BubblingData.fullWidth; linarith
      have hMp : 0 < K.widthAt p x := by linarith
      have : BubblingData.height x / K.widthAt p x / K.kappa - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hk, div_le_iff₀ hMp]
        nlinarith
      rw [smoothStep_of_nonpos this]; ring
    · have hp : 0 < K.kappa * K.gluing.depth := by positivity
      have hb : 0 < K.constants.lengthOffset + K.baseDepth x := by linarith
      have h1 : K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth x) ≤ 1 / 3 := by
        rw [div_le_iff₀ hb]; linarith
      have h2 : Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth x)) + 1 ≤ 0 := by
        have := Real.log_le_log (by positivity) h1
        rw [one_div, Real.log_inv] at this
        linarith [one_lt_log_three]
      unfold BubblingData.depthCutoff
      rw [smoothStep_of_nonpos h2]; ring
  unfold BubblingData.interpolationWeight; rw [hkk]; ring

theorem eventually_mem_latticeDiskRegion {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (hB : BaseGeometry K.constants K.gluing D K.baseData CB) (hL : 0 < K.gluing.depth)
    {j k : ℤ} {z : ℂ} (hz : z ∈ K.gluing.latticeDiskRegion j k) : ∀ᶠ y in 𝓝 z, y ∈ K.gluing.latticeDiskRegion j k :=
  (isOpen_latticeDiskRegion K.gluing hL hB.isOpen_cuspComplement j k).mem_nhds hz

theorem eventually_nhds_of_eventually_nhds_snd {P : ℂ → Prop} {x : RealFourSpace} (h : ∀ᶠ z in 𝓝 (realFourSpaceToComplexPair x).2, P z) : ∀ᶠ y in 𝓝 x, P (realFourSpaceToComplexPair y).2 := by
  have hc : Continuous fun y : RealFourSpace => (realFourSpaceToComplexPair y).2 := continuous_snd.comp contDiff_realFourSpaceToComplexPair.continuous
  exact hc.continuousAt.tendsto.eventually h

end MonopoleEquations.LatticeDiskPotentialFrame
