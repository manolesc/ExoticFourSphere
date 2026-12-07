import MonopoleEquations.ControlledCharts.ScaledChartDepthSecondDeriv
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

def chartTimeDependentPotential (c : ConstantChoice) (t : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (β : ℝ) (x : RealFourSpace) : ℝ :=
  ∑ j, (regularizedLogSincProfile (t * (c.lengthOffset + c.neighbourDepth D j (p.2 + β * (realFourSpaceToComplexPair x).2))) - regularizedLogSincProfile (t * c.lengthOffset) +
    if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset t (c.neighbourDepth D j (p.2 + β * (realFourSpaceToComplexPair x).2)))

theorem pullbackPotential_scaledExpChart_eq [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (t : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (hp : p.1 ≠ 0) (hα : 0 < α)
    (hβ : 0 < β) :
    volumeFormPullback (c.tubeModelPotential t D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair = fun y => (2 * Real.log α + 2 * Real.log β) +
      (((c.basePotential 0 D (p.2 + β * (realFourSpaceToComplexPair y).2) + chartTimeDependentPotential c t D p β y) + selfInteractionTerm c.lengthOffset t (scaledChartDepth c D p α β y)) +
        farInteractionTerm c.lengthOffset t (scaledChartDepth c D p α β y + c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair y).2))) := by
  funext y
  simp only [Function.comp_apply]
  rw [pullbackPotential_scaledExpChart_eq_sum c t D p α β y hp hα hβ, basePotential_eq_basePotential_zero_add_sum c t D]
  simp only [chartTimeDependentPotential]; ring

theorem mul_sq_add_sq_div_four_sub_sq_le (P q1 q2 u0 u1 C : ℝ) (hq1 : |q1| ≤ C) (hq2 : |q2| ≤ C) :
    P ^ 2 * (u0 ^ 2 + u1 ^ 2) / 4 - C ^ 2 ≤ ((-P * u0 + q1) ^ 2 + (-P * u1 + q2) ^ 2) / 2 := by
  have h1 : q1 ^ 2 ≤ C ^ 2 := by rw [← sq_abs q1]; exact pow_le_pow_left₀ (abs_nonneg _) hq1 2
  have h2 : q2 ^ 2 ≤ C ^ 2 := by rw [← sq_abs q2]; exact pow_le_pow_left₀ (abs_nonneg _) hq2 2
  nlinarith [sq_nonneg (-P * u0 + 2 * q1), sq_nonneg (-P * u1 + 2 * q2)]

theorem sq_div_five_mul_sub_le_inv_sq_mul (m r a y n1 n C : ℝ) (hm : 1 ≤ m) (ha : 0 < a) (hy : 19 / 20 ≤ y) (hy' : y ≤ 21 / 20)
    (hn1 : 0 ≤ n1) (hn : 0 ≤ n) (hC : 0 ≤ C) :
    r ^ 2 / 5 * n1 - 5 * C ^ 2 / a ^ 2 * n ≤
      1 / (a * y) ^ 2 * ((m * (r * a)) ^ 2 * n1 / 4 - (2 * C) ^ 2 * n) := by
  have hy0 : 0 < y := by linarith
  have e : 1 / (a * y) ^ 2 * ((m * (r * a)) ^ 2 * n1 / 4 - (2 * C) ^ 2 * n) =
      m ^ 2 * r ^ 2 * n1 / (4 * y ^ 2) - 4 * C ^ 2 * n / (a ^ 2 * y ^ 2) := by
    field_simp; ring
  rw [e]
  have h1 : r ^ 2 / 5 * n1 ≤ m ^ 2 * r ^ 2 * n1 / (4 * y ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : 4 * y ^ 2 ≤ 5 * m ^ 2 := by nlinarith
    have h0 : 0 ≤ r ^ 2 * n1 := by positivity
    nlinarith
  have h2 : 4 * C ^ 2 * n / (a ^ 2 * y ^ 2) ≤ 5 * C ^ 2 / a ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)]
    have : 4 ≤ 5 * y ^ 2 := by nlinarith
    have h0 : 0 ≤ C ^ 2 * n := by positivity
    have : 5 * C ^ 2 / a ^ 2 * n * (a ^ 2 * y ^ 2) = 5 * y ^ 2 * (C ^ 2 * n) := by field_simp
    rw [this]; nlinarith
  linarith

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties]

theorem sub_le_inner_complexSymmProduct_self (m P CG : ℝ) (hm : 1 ≤ m ∧ m ≤ 2) (dG : RealFourSpace →L[ℝ] ℝ) (hdG : ‖dG‖ ≤ CG) (v : RealFourSpace) :
    m ^ 2 * P ^ 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 / 4 - (2 * CG * ‖v‖) ^ 2 ≤
      ⟪complexSymmProduct ((-(m * P)) • firstCoordinateCLM + m • dG) ((-(m * P)) • firstCoordinateCLM + m • dG) v, v⟫ := by
  rw [inner_complexSymmProduct_self]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, firstCoordinateCLM_apply]
  have hq : ∀ w, |m * dG w| ≤ 2 * CG * ‖w‖ := fun w => by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < m)]
    have h1 : |dG w| ≤ CG * ‖w‖ := by
      rw [← Real.norm_eq_abs]; exact (dG.le_opNorm w).trans (mul_le_mul_of_nonneg_right hdG (norm_nonneg w))
    calc m * |dG w| ≤ 2 * (CG * ‖w‖) := mul_le_mul hm.2 h1 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hJ := (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure v
  have := mul_sq_add_sq_div_four_sub_sq_le (m * P) (m * dG v) (m * dG (complexStructure v)) (v 0) ((complexStructure v) 0) (2 * CG * ‖v‖) (hq v)
    (by rw [← hJ]; exact hq (complexStructure v))
  rw [sq_apply_zero_add_sq_complexStructure_apply_zero] at this
  exact le_trans (le_of_eq (by ring)) this

set_option maxHeartbeats 1000000 in
theorem sub_le_inner_complexSecondDeriv_pullbackPotential (c : ConstantChoice) (hA : 1 ≤ c.lengthOffset) (hr : 0 < c.radius) (t : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (β : ℝ) (x : RealFourSpace)
    (hp : p.1 ≠ 0) (hβ : 0 < β) (ht : 0 ≤ t) (ha : 0 < c.lengthOffset + tubeLogWeight c.initialDepth D p)
    (hy : |normalizedScaledDepth c D p β x - 1| ≤ 1 / 20) (hta : t * (c.lengthOffset + tubeLogWeight c.initialDepth D p) < 4 / 5)
    (hlt0 : 0 ≤ c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair x).2)) (hlt1 : t * c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair x).2) ≤ 1 / 100)
    (hsB : IsSmoothNear (fun w => c.basePotential 0 D w) (p.2 + β * (realFourSpaceToComplexPair x).2))
    (hsG : IsSmoothNear (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x)
    (hsL : IsSmoothNear (fun y => c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair y).2)) x)
    (hsE : IsSmoothNear (chartTimeDependentPotential c t D p β) x)
    (Cd CG CL CE c0 : ℝ) (hCd0 : 0 ≤ Cd) (hCG0 : 0 ≤ CG)
    (hCd : ∀ A t l : ℝ, 0 < A → 0 ≤ t → 0 < A + l → t * (A + l) ≤ 9 / 10 →
      |deriv (selfInteractionTerm A t) l| ≤ Cd / (A + l) ∧ |deriv (farInteractionTerm A t) l| ≤ Cd * t)
    (hG1 : ‖fderiv ℝ (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x‖ ≤ CG)
    (hG2 : ‖iteratedFDeriv ℝ 2 (fun y => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2)) x‖ ≤ CG)
    (hL2 : ‖iteratedFDeriv ℝ 2 (fun y => c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair y).2)) x‖ ≤ CL)
    (hE2 : ‖iteratedFDeriv ℝ 2 (chartTimeDependentPotential c t D p β) x‖ ≤ CE)
    (hc0 : 2 * c0 ≤ Laplacian.laplacian (fun w => c.basePotential 0 D w) (p.2 + β * (realFourSpaceToComplexPair x).2)) (v : RealFourSpace) :
    min (c0 * β ^ 2) (c.radius ^ 2 / 5) * ‖v‖ ^ 2 -
      (5 * CG ^ 2 / (c.lengthOffset + tubeLogWeight c.initialDepth D p) ^ 2 + 3 * Cd * CG / (c.lengthOffset + tubeLogWeight c.initialDepth D p) +
        Cd * t * (2 * CG + CL) + CE) * ‖v‖ ^ 2 ≤
    ⟪complexSecondDeriv (volumeFormPullback (c.tubeModelPotential t D) (scaledExpChart p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β) ∘ realFourSpaceToComplexPair) x v, v⟫ := by
  set a := c.lengthOffset + tubeLogWeight c.initialDepth D p with ha_def
  set α := c.radius * a with hα_def
  have hα : 0 < α := mul_pos hr ha
  set G := fun y : RealFourSpace => rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair y).2) with hGdef
  set Lt := fun y : RealFourSpace => c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair y).2) with hLdef
  set U := fun y : RealFourSpace => c.basePotential 0 D (p.2 + β * (realFourSpaceToComplexPair y).2) with hUdef
  set l := scaledChartDepth c D p α β with hldef
  set yy := normalizedScaledDepth c D p β x with hyy
  rw [pullbackPotential_scaledExpChart_eq c t D p α β hp hα hβ]
  have hl : c.lengthOffset + l x = a * yy := lengthOffset_add_scaledChartDepth_eq_mul c D p β x ha
  have hy' := abs_le.1 hy
  have hy1 : 19 / 20 ≤ yy := by linarith
  have hy2 : yy ≤ 21 / 20 := by linarith
  have hAl : 0 < c.lengthOffset + l x := by rw [hl]; exact mul_pos ha (by linarith)
  have hta0 : 0 ≤ t * a := mul_nonneg ht ha.le
  have htl : t * (c.lengthOffset + l x) ≤ 21 / 25 := by
    rw [hl, ← mul_assoc]
    calc t * a * yy ≤ 4 / 5 * (21 / 20) := mul_le_mul hta.le hy2 (by linarith) (by norm_num)
      _ = 21 / 25 := by norm_num
  have hwc : ContDiff ℝ ∞ (fun y : RealFourSpace => p.2 + (β : ℂ) * (realFourSpaceToComplexPair y).2) := by
    have : (fun y : RealFourSpace => p.2 + (β : ℂ) * (realFourSpaceToComplexPair y).2) = fun y => p.2 + (β : ℂ) * secondComplexCoord y := by
      funext y; rw [secondComplexCoord_apply]
    rw [this]; exact contDiff_const.add (contDiff_const.mul secondComplexCoord.contDiff)
  have hsU : IsSmoothNear U x := isSmoothNear_comp (f := fun y : RealFourSpace => p.2 + (β : ℂ) * (realFourSpaceToComplexPair y).2)
    (g := fun w => c.basePotential 0 D w) (isSmoothNear_of_contDiff hwc x) hsB
  have hsl : IsSmoothNear l x := isSmoothNear_scaledChartDepth c D p α β x hsG
  have hGG := (Fact.out : ProfileFunctionProperties).inv_sq_le_deriv_deriv_ownTerm c.lengthOffset t (l x) (by linarith) ht hAl (by linarith)
  have hsGG : IsSmoothNear (selfInteractionTerm c.lengthOffset t ∘ l) x := isSmoothNear_comp hsl hGG.1
  have hAlL : 0 < c.lengthOffset + (l x + Lt x) := by linarith
  have htlL : t * (c.lengthOffset + (l x + Lt x)) ≤ 17 / 20 := by
    have : t * (c.lengthOffset + (l x + Lt x)) = t * (c.lengthOffset + l x) + t * Lt x := by ring
    rw [this]; linarith
  have hsLL : IsSmoothNear (fun y => l y + Lt y) x := isSmoothNear_add hsl hsL
  have hFF := (Fact.out : ProfileFunctionProperties).deriv_deriv_farTerm_nonneg c.lengthOffset t (l x + Lt x) ht hAlL.le (by linarith)
  have hsFF : IsSmoothNear (farInteractionTerm c.lengthOffset t ∘ fun y => l y + Lt y) x := isSmoothNear_comp hsLL hFF.1
  have LA := fun {u u' : RealFourSpace → ℝ} (h1 : IsSmoothNear u x) (h2 : IsSmoothNear u' x) => ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub h1 h2).1
  have hs3 : IsSmoothNear (fun y => U y + chartTimeDependentPotential c t D p β y + (selfInteractionTerm c.lengthOffset t ∘ l) y) x := isSmoothNear_add (isSmoothNear_add hsU hsE) hsGG
  have e0 := complexSecondDeriv_const_add (2 * Real.log α + 2 * Real.log β)
    (fun y => U y + chartTimeDependentPotential c t D p β y + (selfInteractionTerm c.lengthOffset t ∘ l) y + (farInteractionTerm c.lengthOffset t ∘ fun y => l y + Lt y) y) x (isSmoothNear_add hs3 hsFF)
  have e1 := LA hs3 hsFF
  have e2 := LA (isSmoothNear_add hsU hsE) hsGG
  have e3 := LA hsU hsE
  have eG := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_comp hsl hGG.1
  have eF := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_comp hsLL hFF.1
  have eLL := LA hsl hsL
  simp only [Function.comp_apply] at e0 e1 e2
  rw [e0, e1, e2, e3, eG, eF, eLL]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left, real_inner_smul_left]
  have hU : c0 * β ^ 2 * ‖(realFourSpaceToComplexPair v).2‖ ^ 2 ≤ ⟪complexSecondDeriv U x v, v⟫ := by
    have := inner_complexSecondDeriv_comp_secondCoord (fun w => c.basePotential 0 D w) p.2 β x v hsB
    rw [this]
    have : 0 ≤ β ^ 2 * ‖(realFourSpaceToComplexPair v).2‖ ^ 2 := by positivity
    nlinarith
  have hE : -(CE * ‖v‖ ^ 2) ≤ ⟪complexSecondDeriv (chartTimeDependentPotential c t D p β) x v, v⟫ := by
    have := abs_inner_complexSecondDeriv_le hsE CE hE2 v; have := neg_abs_le ⟪complexSecondDeriv (chartTimeDependentPotential c t D p β) x v, v⟫; linarith
  have hm := one_le_faceMultiplicity_and_le_two D
  have hv0 : 0 ≤ ‖v‖ ^ 2 := by positivity
  have hlG : |⟪complexSecondDeriv l x v, v⟫| ≤ 2 * CG * ‖v‖ ^ 2 := by
    rw [hldef, complexSecondDeriv_scaledChartDepth c D p α β x hsG, ContinuousLinearMap.smul_apply, real_inner_smul_left, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < faceMultiplicity D)]
    have := abs_inner_complexSecondDeriv_le hsG CG hG2 v
    calc faceMultiplicity D * |⟪complexSecondDeriv G x v, v⟫| ≤ 2 * (CG * ‖v‖ ^ 2) := mul_le_mul hm.2 this (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hLt : |⟪complexSecondDeriv Lt x v, v⟫| ≤ CL * ‖v‖ ^ 2 := abs_inner_complexSecondDeriv_le hsL CL hL2 v
  have hd1 := (hCd c.lengthOffset t (l x) (by linarith) ht hAl (by linarith)).1
  have hGa : Cd / (c.lengthOffset + l x) ≤ 3 / 2 * (Cd / a) := by
    rw [hl, div_le_iff₀ (mul_pos ha (by linarith))]
    have : 3 / 2 * (Cd / a) * (a * yy) = 3 / 2 * Cd * yy := by field_simp
    rw [this]; nlinarith
  have hT1 : -(3 * Cd * CG / a * ‖v‖ ^ 2) ≤ deriv (selfInteractionTerm c.lengthOffset t) (l x) * ⟪complexSecondDeriv l x v, v⟫ := by
    have h1 := neg_abs_le (deriv (selfInteractionTerm c.lengthOffset t) (l x) * ⟪complexSecondDeriv l x v, v⟫)
    rw [abs_mul] at h1
    have h2 : |deriv (selfInteractionTerm c.lengthOffset t) (l x)| * |⟪complexSecondDeriv l x v, v⟫| ≤ 3 / 2 * (Cd / a) * (2 * CG * ‖v‖ ^ 2) :=
      mul_le_mul (hd1.trans hGa) hlG (abs_nonneg _) (by positivity)
    have : 3 / 2 * (Cd / a) * (2 * CG * ‖v‖ ^ 2) = 3 * Cd * CG / a * ‖v‖ ^ 2 := by field_simp
    linarith
  have hdl : fderiv ℝ l x = (-(faceMultiplicity D * α)) • firstCoordinateCLM + faceMultiplicity D • fderiv ℝ G x :=
    (hasFDerivAt_scaledChartDepth c D p α β x hsG).fderiv
  have hM : faceMultiplicity D ^ 2 * α ^ 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 / 4 - (2 * CG * ‖v‖) ^ 2 ≤
      ⟪complexSymmProduct (fderiv ℝ l x) (fderiv ℝ l x) v, v⟫ := by
    rw [hdl]; exact sub_le_inner_complexSymmProduct_self (faceMultiplicity D) α CG hm (fderiv ℝ G x) hG1 v
  have hM0 : 0 ≤ ⟪complexSymmProduct (fderiv ℝ l x) (fderiv ℝ l x) v, v⟫ := by rw [inner_complexSymmProduct_self]; positivity
  have hT2 : c.radius ^ 2 / 5 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 - 5 * CG ^ 2 / a ^ 2 * ‖v‖ ^ 2 ≤
      deriv (deriv (selfInteractionTerm c.lengthOffset t)) (l x) * ⟪complexSymmProduct (fderiv ℝ l x) (fderiv ℝ l x) v, v⟫ := by
    have h1 := hGG.2
    have hsc := sq_div_five_mul_sub_le_inv_sq_mul (faceMultiplicity D) c.radius a yy (‖(realFourSpaceToComplexPair v).1‖ ^ 2) (‖v‖ ^ 2) CG hm.1 ha hy1 hy2 (by positivity) hv0 hCG0
    rw [hl] at h1
    have h2 : 1 / (a * yy) ^ 2 * ⟪complexSymmProduct (fderiv ℝ l x) (fderiv ℝ l x) v, v⟫ ≤
        deriv (deriv (selfInteractionTerm c.lengthOffset t)) (l x) * ⟪complexSymmProduct (fderiv ℝ l x) (fderiv ℝ l x) v, v⟫ :=
      mul_le_mul_of_nonneg_right (by rw [one_div]; exact h1) hM0
    have h3 : 1 / (a * yy) ^ 2 * (faceMultiplicity D ^ 2 * α ^ 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 / 4 - (2 * CG * ‖v‖) ^ 2) ≤
        1 / (a * yy) ^ 2 * ⟪complexSymmProduct (fderiv ℝ l x) (fderiv ℝ l x) v, v⟫ :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    have e : faceMultiplicity D ^ 2 * α ^ 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 / 4 - (2 * CG * ‖v‖) ^ 2 =
        (faceMultiplicity D * (c.radius * a)) ^ 2 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 / 4 - (2 * CG) ^ 2 * ‖v‖ ^ 2 := by rw [hα_def]; ring
    rw [e] at h3
    linarith
  have hd2 := (hCd c.lengthOffset t (l x + Lt x) (by linarith) ht hAlL (by linarith)).2
  have hT3 : -(Cd * t * (2 * CG + CL) * ‖v‖ ^ 2) ≤
      deriv (farInteractionTerm c.lengthOffset t) (l x + Lt x) * (⟪complexSecondDeriv l x v, v⟫ + ⟪complexSecondDeriv Lt x v, v⟫) := by
    have h1 := neg_abs_le (deriv (farInteractionTerm c.lengthOffset t) (l x + Lt x) * (⟪complexSecondDeriv l x v, v⟫ + ⟪complexSecondDeriv Lt x v, v⟫))
    rw [abs_mul] at h1
    have h2 : |⟪complexSecondDeriv l x v, v⟫ + ⟪complexSecondDeriv Lt x v, v⟫| ≤ (2 * CG + CL) * ‖v‖ ^ 2 :=
      (abs_add_le _ _).trans (by linarith)
    have h3 := mul_le_mul hd2 h2 (abs_nonneg _) (by positivity)
    linarith
  have hfar_nonneg : 0 ≤ deriv (deriv (farInteractionTerm c.lengthOffset t)) (l x + Lt x) *
      ⟪complexSymmProduct (fderiv ℝ (fun y => l y + Lt y) x) (fderiv ℝ (fun y => l y + Lt y) x) v, v⟫ :=
    mul_nonneg hFF.2 (by rw [inner_complexSymmProduct_self]; positivity)
  have hn := sq_norm_eq_sq_norm_fst_add_sq_norm_snd v
  have hmin1 := min_le_left (c0 * β ^ 2) (c.radius ^ 2 / 5)
  have hmin2 := min_le_right (c0 * β ^ 2) (c.radius ^ 2 / 5)
  have hp1 : min (c0 * β ^ 2) (c.radius ^ 2 / 5) * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 ≤ c.radius ^ 2 / 5 * ‖(realFourSpaceToComplexPair v).1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmin2 (by positivity)
  have hp2 : min (c0 * β ^ 2) (c.radius ^ 2 / 5) * ‖(realFourSpaceToComplexPair v).2‖ ^ 2 ≤ c0 * β ^ 2 * ‖(realFourSpaceToComplexPair v).2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmin1 (by positivity)
  set n1 := ‖(realFourSpaceToComplexPair v).1‖ ^ 2
  set n2 := ‖(realFourSpaceToComplexPair v).2‖ ^ 2
  set mn := min (c0 * β ^ 2) (c.radius ^ 2 / 5)
  rw [hn] at hE hT1 hT2 hT3 ⊢
  have hfin : mn * (n1 + n2) - (5 * CG ^ 2 / a ^ 2 + 3 * Cd * CG / a + Cd * t * (2 * CG + CL) + CE) * (n1 + n2) ≤
      c0 * β ^ 2 * n2 + -(CE * (n1 + n2)) + (-(3 * Cd * CG / a * (n1 + n2)) +
        (c.radius ^ 2 / 5 * n1 - 5 * CG ^ 2 / a ^ 2 * (n1 + n2))) + (-(Cd * t * (2 * CG + CL) * (n1 + n2)) + 0) := by
    have e : mn * (n1 + n2) - (5 * CG ^ 2 / a ^ 2 + 3 * Cd * CG / a + Cd * t * (2 * CG + CL) + CE) * (n1 + n2) -
      (c0 * β ^ 2 * n2 + -(CE * (n1 + n2)) + (-(3 * Cd * CG / a * (n1 + n2)) +
        (c.radius ^ 2 / 5 * n1 - 5 * CG ^ 2 / a ^ 2 * (n1 + n2))) + (-(Cd * t * (2 * CG + CL) * (n1 + n2)) + 0)) =
        (mn * n1 - c.radius ^ 2 / 5 * n1) + (mn * n2 - c0 * β ^ 2 * n2) := by ring
    linarith
  linarith

end
end MonopoleEquations.ScaledChartPotentialBounds
