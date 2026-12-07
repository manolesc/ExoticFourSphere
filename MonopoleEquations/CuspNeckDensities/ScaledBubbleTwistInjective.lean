import MonopoleEquations.CuspNeckDensities.CollarStretchSymmetry
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DeformedCoordinateInjectivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma le_exp_two_mul {l : ℝ} (hl : 10 < l) : 121 ≤ Real.exp (2 * l) := by
  have h := Real.add_one_le_exp l
  rw [show 2 * l = l + l by ring, Real.exp_add]
  nlinarith

lemma exp_neg_two_mul_le {l : ℝ} (hl : 10 < l) : Real.exp (-(2 * l)) ≤ 1 / 121 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  simpa using le_exp_two_mul hl

lemma latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma exp_two_mul_mul_exp_neg_half (l : ℝ) : (Real.exp (2 * l) : ℂ) * ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) = 1 / 2 := by
  have : Real.exp (2 * l) * (Real.exp (-(2 * l)) / 2) = 1 / 2 := by
    rw [Real.exp_neg]; field_simp
  calc (Real.exp (2 * l) : ℂ) * ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)
      = ((Real.exp (2 * l) * (Real.exp (-(2 * l)) / 2) : ℝ) : ℂ) := by push_cast; ring
    _ = 1 / 2 := by rw [this]; push_cast; ring

lemma exp_neg_two_mul_mul_exp_two_mul (l : ℝ) (z : ℂ) : (Real.exp (-(2 * l)) : ℂ) * ((Real.exp (2 * l) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

lemma exp_two_mul_mul_exp_neg_two_mul (l : ℝ) (z : ℂ) : (Real.exp (2 * l) : ℂ) * ((Real.exp (-(2 * l)) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

section
variable [Fact TwoArtanhHalfProperties]

lemma latticeIndex_latticeReduce_latticePoint_add {l : ℝ} (hl : 4 ≤ l) (j k : ℤ) (r : ℂ) (hr : ‖r‖ < 2) :
    realLatticeIndex l (rectangularLatticePoint l j k + r) = j ∧ imagLatticeIndex (rectangularLatticePoint l j k + r) = k ∧ latticeReduce l (rectangularLatticePoint l j k + r) = r := by
  have A : TwoArtanhHalfProperties := Fact.out
  have h := ((A.abs_re_le_abs_im_le_reduce l hl (rectangularLatticePoint l j k + r)).2.2 j k).2.2.2 (by simpa using hr)
  refine ⟨h.1, h.2, ?_⟩
  simp [latticeReduce, h.1, h.2]

lemma latticeTransplant_latticePoint_add {l : ℝ} (hl : 4 ≤ l) (f : ℂ → ℂ) (j k : ℤ) (r : ℂ) (hr : ‖r‖ < 1 / 2) :
    latticeTransplant l f (rectangularLatticePoint l j k + r) = rectangularLatticePoint l j k + twoArtanhHalf (f (localCoordAtOne (exp r))) := by
  obtain ⟨h1, h2, h3⟩ := latticeIndex_latticeReduce_latticePoint_add hl j k r (by linarith)
  rw [latticeTransplant, h3, if_pos hr, h1, h2]

lemma latticeTransplant_of_norm_lt {l : ℝ} (hl : 4 ≤ l) (f : ℂ → ℂ) (r : ℂ) (hr : ‖r‖ < 1 / 2) :
    latticeTransplant l f r = twoArtanhHalf (f (localCoordAtOne (exp r))) := by
  have := latticeTransplant_latticePoint_add hl f 0 0 r hr
  simpa [latticePoint_zero_zero] using this

lemma re_pos_iff_norm_twistCoordOfLog_lt_one (l : ℝ) (W : ℂ) (hW : ‖W‖ < 1) (hv : twistCoordOfLog l W ≠ 0) : (0 < W.re ↔ ‖twistCoordOfLog l W‖ < 1) := by
  have A : TwoArtanhHalfProperties := Fact.out
  set ζ := localCoordAtOne (exp W) with hζ
  have hz : ‖ζ‖ < 2 := by
    have := (A.norm_localCoord_exp_bounds W hW.le).2; linarith
  have hath : twoArtanhHalf ζ = W := (A.twoArtanhHalf_localCoord_exp W (by linarith)).1
  have h1 : (0 < W.re ↔ 0 < ζ.re) := by
    rw [← hath]; exact ((A.map_neg_map_conj_re_pos_iff ζ hz).2.2).symm
  rw [h1]
  set η : ℂ := (Real.exp (2 * l) : ℂ) * ζ with hη
  have hv' : twistCoordOfLog l W = twistCoordinate η := rfl
  rw [hv'] at hv ⊢
  have hre : η.re = Real.exp (2 * l) * ζ.re := by rw [hη, Complex.re_ofReal_mul]
  have hE := Real.exp_pos (2 * l)
  have hd : 2 * η + 1 ≠ 0 := by
    intro h0; apply hv; simp [twistCoordinate, h0]
  have hn : 0 < ‖2 * η + 1‖ := norm_pos_iff.2 hd
  unfold twistCoordinate
  rw [norm_div, div_lt_one hn, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, one_re, one_im]
  norm_num
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
end

section
variable [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties] [Fact PunctureEstimatesHold]

lemma latticeTransplant_scaledBubbleTwist_puncture {l : ℝ} (hl : 10 < l) (t : TwistFunctions) (a : ℝ) (j k : ℤ) :
    latticeTransplant l (scaledBubbleTwist t.radialTwist l a) (rectangularLatticePoint l j k + (puncturePos l : ℂ)) = rectangularLatticePoint l j k + (puncturePos l : ℂ) ∧
    latticeTransplant l (scaledBubbleTwist t.radialTwist l a) (rectangularLatticePoint l j k - (puncturePos l : ℂ)) = rectangularLatticePoint l j k - (puncturePos l : ℂ) := by
  have A : TwoArtanhHalfProperties := Fact.out
  have T : BubbleTwistProperties := Fact.out
  have Pn : LengthIndependentData.PunctureCoordSpec l := (Fact.out : PunctureEstimatesHold) l hl
  have hp := Pn.puncturePos_bounds
  have hs := exp_neg_two_mul_le hl
  have hpn : ‖(puncturePos l : ℂ)‖ < 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [Real.exp_pos (-(2 * l))])]; linarith
  have h4 : (4 : ℝ) ≤ l := by linarith
  constructor
  · rw [latticeTransplant_latticePoint_add h4 _ j k _ hpn, Pn.localCoordAtOne_exp_puncturePos.1]
    unfold scaledBubbleTwist
    rw [exp_two_mul_mul_exp_neg_half]
    obtain ⟨-, -, -, -, -, hm, -⟩ := (T t).2.2 a (1 / 2)
    have : bubbleTwist t.radialTwist a (1 / 2) = 1 / 2 := by
      have := hm.2 (by norm_num); linear_combination this / 2
    rw [this, show ((Real.exp (-(2 * l)) : ℝ) : ℂ) * (1 / 2) = ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Pn.localCoordAtOne_exp_puncturePos.1, (A.twoArtanhHalf_localCoord_exp _ (by linarith)).1]
  · rw [sub_eq_add_neg, latticeTransplant_latticePoint_add h4 _ j k _ (by rwa [norm_neg]), Pn.localCoordAtOne_exp_puncturePos.2]
    unfold scaledBubbleTwist
    rw [mul_neg, exp_two_mul_mul_exp_neg_half]
    obtain ⟨-, -, -, -, hp', -, -⟩ := (T t).2.2 a (-(1 / 2))
    have : bubbleTwist t.radialTwist a (-(1 / 2)) = -(1 / 2) := by
      have := hp'.2 (by norm_num); linear_combination this / 2
    rw [this, show ((Real.exp (-(2 * l)) : ℝ) : ℂ) * (-(1 / 2)) = -((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Pn.localCoordAtOne_exp_puncturePos.2, (A.twoArtanhHalf_localCoord_exp _ (by rw [norm_neg]; linarith)).1]

lemma latticeTransplant_scaledBubbleTwist_near_puncture {l : ℝ} (hl : 10 < l) (t : TwistFunctions) (a : ℝ) (W : ℂ) (hW : ‖W‖ < 1) (hv : 2 < |logNorm (twistCoordOfLog l W)|) :
    ‖latticeTransplant l (scaledBubbleTwist t.radialTwist l a) W‖ < 1 / 4 ∧ logNorm (twistCoordOfLog l (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) W)) = logNorm (twistCoordOfLog l W) ∧
    puncturePos l / 2 < |(latticeTransplant l (scaledBubbleTwist t.radialTwist l a) W).re| ∧ (0 < (latticeTransplant l (scaledBubbleTwist t.radialTwist l a) W).re ↔ 0 < W.re) ∧
    puncturePos l / 2 < |W.re| := by
  have A : TwoArtanhHalfProperties := Fact.out
  have T : BubbleTwistProperties := Fact.out
  have Pn : LengthIndependentData.PunctureCoordSpec l := (Fact.out : PunctureEstimatesHold) l hl
  have hs := exp_neg_two_mul_le hl
  have hE := Real.exp_pos (-(2 * l))
  have hmid := Pn.abs_logNorm_le_two_of_between W (by linarith)
  have hc : ¬ (|W.re| ≤ puncturePos l / 2 ∨ 3 * Real.exp (-(2 * l)) ≤ ‖localCoordAtOne (exp W)‖) := fun h => by
    have := hmid h; linarith
  push Not at hc
  obtain ⟨hre, hζ⟩ := hc
  have hWs : ‖W‖ < 1 / 2 := by
    have := (A.norm_localCoord_exp_bounds W hW.le).1; linarith
  rw [latticeTransplant_of_norm_lt (by linarith) _ W hWs]
  set ζ := localCoordAtOne (exp W)
  set η : ℂ := (Real.exp (2 * l) : ℂ) * ζ with hη
  have hηn : ‖η‖ < 3 := by
    rw [hη, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (2 * l) * Real.exp (-(2 * l)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * l)]
  obtain ⟨-, -, -, hb, -, -, hvv⟩ := (T t).2.2 a η
  have hb := hb hηn
  set ζ' := scaledBubbleTwist t.radialTwist l a ζ with hζ'
  have hζ'n : ‖ζ'‖ < 3 * Real.exp (-(2 * l)) := by
    rw [hζ', scaledBubbleTwist, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
    nlinarith
  have hζ'1 : ‖ζ'‖ ≤ 1 := by linarith
  have hW'n : ‖twoArtanhHalf ζ'‖ < 1 / 4 := by
    have := (A.norm_twoArtanhHalf_bounds ζ' hζ'1).2; linarith
  have hXX : localCoordAtOne (exp (twoArtanhHalf ζ')) = ζ' := (A.localCoord_exp_twoArtanhHalf ζ' (by linarith)).1
  have hvW : twistCoordOfLog l (twoArtanhHalf ζ') = twistCoordOfLog l W * exp (((a * t.radialTwist (logNorm (twistCoordOfLog l W)) : ℝ) : ℂ) * I) := by
    show twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp (twoArtanhHalf ζ'))) = _
    rw [hXX, hζ', scaledBubbleTwist, exp_two_mul_mul_exp_neg_two_mul]
    exact hvv
  have hlg : logNorm (twistCoordOfLog l (twoArtanhHalf ζ')) = logNorm (twistCoordOfLog l W) := by
    rw [hvW]; unfold logNorm; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hW'n, hlg, ?_, ?_, hre⟩
  · have hmid' := Pn.abs_logNorm_le_two_of_between (twoArtanhHalf ζ') (by linarith)
    by_contra hc
    push Not at hc
    have := hmid' (Or.inl hc); rw [hlg] at this; linarith
  · have hv0 : twistCoordOfLog l W ≠ 0 := fun h0 => by simp [h0, logNorm] at hv; linarith
    have hv0' : twistCoordOfLog l (twoArtanhHalf ζ') ≠ 0 := fun h0 => by rw [← hlg] at hv; simp [h0, logNorm] at hv; linarith
    rw [re_pos_iff_norm_twistCoordOfLog_lt_one l _ (by linarith) hv0', re_pos_iff_norm_twistCoordOfLog_lt_one l W hW hv0]
    have hn : ‖twistCoordOfLog l (twoArtanhHalf ζ')‖ = ‖twistCoordOfLog l W‖ := by rw [hvW, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hn]
end

section
variable [Fact TwoArtanhHalfProperties] [Fact BubbleTwistProperties]
lemma latticeTransplant_scaledBubbleTwist_zero {l : ℝ} (hl : 4 ≤ l) (t : TwistFunctions) (y : ℂ) : latticeTransplant l (scaledBubbleTwist t.radialTwist l 0) y = y := by
  have A : TwoArtanhHalfProperties := Fact.out
  have T : BubbleTwistProperties := Fact.out
  unfold latticeTransplant
  split_ifs with h
  · have e : scaledBubbleTwist t.radialTwist l 0 (localCoordAtOne (exp (latticeReduce l y))) = localCoordAtOne (exp (latticeReduce l y)) := by
      rw [scaledBubbleTwist, ((T t).2.2 0 _).1, exp_neg_two_mul_mul_exp_two_mul]
    rw [e, (A.twoArtanhHalf_localCoord_exp _ (by linarith)).1]
    simp [latticeReduce]
  · rfl
end

lemma twistedCoordinate_baseModulus [Fact ModulusTransitionPropertiesHold] (P : LengthIndependentData) (h : P.IsAdmissible) (a : ℝ) :
    P.twistedCoordinate P.baseModulus a = latticeTransplant P.baseModulus (scaledBubbleTwist P.twists.radialTwist P.baseModulus a) := by
  have hN := (Fact.out : ModulusTransitionPropertiesHold) P h
  have hl : 10 < P.baseModulus := by
    have := h.hundred_mul_terminalDepth_add_lengthOffset_le; have := h.initialDepth_add_two_le_terminalDepth; have := h.twenty_le_initialDepth; have := h.one_le_lengthOffset; nlinarith
  funext x
  simp only [LengthIndependentData.twistedCoordinate, Function.comp_apply, (hN.modulusChange_comp _ _ _ hl hl hl x).2]

lemma le_baseModulus (P : LengthIndependentData) (h : P.IsAdmissible) : 2300 ≤ P.baseModulus := by
  have := h.hundred_mul_terminalDepth_add_lengthOffset_le; have := h.initialDepth_add_two_le_terminalDepth; have := h.twenty_le_initialDepth; have := h.one_le_lengthOffset; nlinarith

lemma latticeTransplant_scaledBubbleTwist_injective [Fact LatticeTransplantSmoothFamily] [Fact SmoothDiffeoFamilyClosure] [Fact BubbleTwistProperties] {l : ℝ} (hl : 10 < l) (t : TwistFunctions) (a : ℝ) :
    Function.Injective (latticeTransplant l (scaledBubbleTwist t.radialTwist l a)) := by
  have T := ((Fact.out : BubbleTwistProperties) t).2.1
  have hD := @Fact.out SmoothDiffeoFamilyClosure _
  unfold SmoothDiffeoFamilyClosure at hD
  have hc := (hD (E := ℝ × ℝ) (E' := ℝ) (A := ℂ) univ _ _ (fun p : ℝ × ℝ => scaledBubbleTwist t.radialTwist p.1 p.2)
    (fun p : ℝ × ℝ => scaledBubbleTwist t.radialTwist p.1 (-p.2))).2.2.1 univ (fun a : ℝ => (l, a))
    (by fun_prop) (mapsTo_univ _ _) T
  have hL := @Fact.out LatticeTransplantSmoothFamily _
  unfold LatticeTransplantSmoothFamily at hL
  have hs := le_exp_two_mul hl
  have := (hL (E := ℝ) univ (fun _ => l) _ _ isOpen_univ contDiffOn_const (fun _ _ => by linarith) hc
    (fun p _ ζ hζ => by
      show scaledBubbleTwist t.radialTwist l p ζ = ζ
      obtain ⟨-, -, hbig, -⟩ := ((Fact.out : BubbleTwistProperties) t).2.2 p ((Real.exp (2 * l) : ℂ) * ζ)
      rw [scaledBubbleTwist, hbig, exp_neg_two_mul_mul_exp_two_mul]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      nlinarith)).1
  exact Function.LeftInverse.injective (this.left_inv a (mem_univ _))

end MonopoleEquations.DeformedCoordinateInjectivity
