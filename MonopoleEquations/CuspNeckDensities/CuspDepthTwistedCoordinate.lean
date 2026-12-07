import MonopoleEquations.CuspNeckDensities.TwistedCoordinateModulusChange
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma exp_neg_le_one_div_eleven {y : ℝ} (hy : 10 < y) : Real.exp (-y) ≤ 1 / 11 := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp y])

section
variable [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact NeckRescalingFamilyProperties]

lemma cuspDepth_twistedCoordinate (P : LengthIndependentData) (h : P.IsAdmissible) {l : ℝ} (hl : 10 < l) (a : ℝ) (x : ℂ) :
    cuspDepth P.constants l (P.twistedCoordinate l a x) = P.cuspDepthOfData x := by
  have hN := (Fact.out : ModulusTransitionPropertiesHold) P h
  have h0 := ten_lt_baseModulus h
  have hs : 20 ≤ P.constants.initialDepth := h.twenty_le_initialDepth
  have h4 : (4:ℝ) ≤ P.baseModulus := by linarith
  have hK := ((Fact.out : NeckRescalingFamilyProperties) P.profile P.profileInv h.isNeckCoordinate).2.2.2.2
  have hd := twistedCoordinate_lattice_equivariant P h l a hl x 0 0
  have hrr : latticeReduce P.baseModulus (latticeReduce P.baseModulus x) = latticeReduce P.baseModulus x := latticeReduce_latticeReduce h4 x
  simp only [LengthIndependentData.cuspDepthOfData, cuspDepth, hd.2.2.2.1]
  generalize latticeReduce P.baseModulus x = r at hrr ⊢
  rcases le_or_gt 1 ‖r‖ with hr1 | hr1
  · have hn : 1 ≤ ‖P.modulusChange P.baseModulus l r‖ := by
      by_contra hc; rw [not_le] at hc
      have := (hN.map_near_latticePoint P.baseModulus l h0 hl r 0 0).1; simp only [latticePoint_zero_zero, sub_zero] at this
      linarith [this.2 hc]
    have hred : latticeReduce l (P.modulusChange P.baseModulus l r) = P.modulusChange P.baseModulus l r := by rw [(hN.map_latticeIndex P.baseModulus l h0 hl r).2.2.1, hrr]
    have hw : P.twistedCoordinate l a r = P.modulusChange P.baseModulus l r := latticeTransplant_eq_self_of_le_norm_latticeReduce P.twists hl a (by rw [hred]; linarith)
    rw [if_neg (by rw [hw]; linarith), if_neg (by linarith)]
  · have hnr := hN.map_near_latticePoint P.baseModulus l h0 hl r 0 0
    simp only [latticePoint_zero_zero, sub_zero, zero_add] at hnr
    obtain ⟨eN, eX⟩ := hnr.2 hr1
    have hz1 : ‖P.modulusChange P.baseModulus l r‖ < 1 := hnr.1.1 hr1
    have ht := twistCoordOfLog_twistedCoordinate P h hl a hr1
    set m := min P.baseModulus l with hm
    have hm10 : 10 < m := lt_min h0 hl
    have hml : m ≤ l := min_le_right _ _
    have hm0 : m ≤ P.baseModulus := min_le_left _ _
    have hm3 : 3 ≤ Real.exp (m / 2) := by linarith [Real.add_one_le_exp (m / 2)]
    rcases le_or_gt ‖localCoordAtOne (exp r)‖ (Real.exp (-(2 * P.baseModulus) + m / 2)) with hζ | hζ
    · have hb := hN.twistCoordOfLog_map_of_deep P.baseModulus l h0 hl r hr1 hζ
      have hsm : Real.exp (-(2 * P.baseModulus) + m / 2) ≤ 1 / 11 :=
        (Real.exp_le_exp.2 (by linarith : -(2 * P.baseModulus) + m / 2 ≤ -P.baseModulus)).trans (exp_neg_le_one_div_eleven h0)
      have e1 : ‖r‖ < 1 / 2 := by
        have := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds r hr1.le).1; linarith
      have e2 : ‖P.twistedCoordinate l a r‖ < 1 / 2 := by
        have e := (latticeTransplant_eq_of_norm_sub_latticePoint_lt P.twists hl a (j := 0) (k := 0) (z := P.modulusChange P.baseModulus l r) (by rwa [latticePoint_zero_zero, sub_zero])).1
        rw [latticePoint_zero_zero, sub_zero, zero_add] at e
        change ‖latticeTransplant l (scaledBubbleTwist P.twists.radialTwist l a) (P.modulusChange P.baseModulus l r)‖ < 1 / 2
        rw [e, eX, ((hK P.baseModulus l (by linarith) (by linarith)).2.2 _).2.2.2.2.2 hζ]
        have hr : ‖localCoordAtOne (exp r) * ((Real.exp (2 * P.baseModulus - 2 * l) : ℝ) : ℂ)‖ ≤ 1 / 11 := by
          rw [norm_mul, norm_ofReal_exp]
          calc _ ≤ Real.exp (-(2 * P.baseModulus) + m / 2) * Real.exp (2 * P.baseModulus - 2 * l) :=
                mul_le_mul_of_nonneg_right hζ (Real.exp_pos _).le
            _ = Real.exp (-(2 * l) + m / 2) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-l) := Real.exp_le_exp.2 (by linarith)
            _ ≤ 1 / 11 := exp_neg_le_one_div_eleven hl
        have hf := norm_scaledBubbleTwist_le_max P.twists (l := l) (a := a) (localCoordAtOne (exp r) * ((Real.exp (2 * P.baseModulus - 2 * l) : ℝ) : ℂ))
        have := exp_neg_two_mul_le_of_ten_lt hl
        have hf' : ‖scaledBubbleTwist P.twists.radialTwist l a (localCoordAtOne (exp r) * ((Real.exp (2 * P.baseModulus - 2 * l) : ℝ) : ℂ))‖ ≤ 1 / 11 :=
          hf.trans (max_le hr (by linarith))
        have := ((Fact.out : TwoArtanhHalfProperties).norm_twoArtanhHalf_bounds _ (by linarith)).2
        linarith
      rw [if_pos e1, if_pos e2, ht, hb]; exact triangularEndDepthSum_horizontalNeg_conj_congr _ (logNorm_radialTwistMap P a _)
    · have e1 : P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog P.baseModulus r)) = 0 := by
        apply triangularEndDepthSum_horizontalNeg_conj_eq_zero hs; apply abs_logNorm_twistCoordinate_le_one
        rw [norm_exp_two_mul_mul]
        calc (3:ℝ) ≤ Real.exp (m / 2) := hm3
          _ = Real.exp (2 * P.baseModulus) * Real.exp (-(2 * P.baseModulus) + m / 2) := by rw [← Real.exp_add]; ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left hζ.le (Real.exp_pos _).le
      have e2 : P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l (P.twistedCoordinate l a r))) = 0 := by
        rw [ht]; apply triangularEndDepthSum_horizontalNeg_conj_eq_zero hs; rw [logNorm_radialTwistMap]; apply abs_logNorm_twistCoordinate_le_one
        show 3 ≤ ‖((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp (P.modulusChange P.baseModulus l r))‖
        rw [norm_exp_two_mul_mul, eX]
        by_contra hc; rw [not_le] at hc
        set ξ := radialNeckMap P.profile P.profileInv P.baseModulus l (localCoordAtOne (exp r)) with hξ
        have hξ3 : ‖ξ‖ < 3 * Real.exp (-(2 * l)) := by
          rw [← exp_two_mul_mul_three_mul_exp_neg l] at hc
          exact lt_of_mul_lt_mul_left hc (Real.exp_pos _).le
        have hKl := hK l P.baseModulus (by linarith) (by linarith)
        have hK0 := hK P.baseModulus l (by linarith) (by linarith)
        have hback : radialNeckMap P.profile P.profileInv l P.baseModulus ξ = localCoordAtOne (exp r) := by
          rw [hξ, (hK0.1 P.baseModulus (by linarith)).2, ((hK P.baseModulus P.baseModulus (by linarith) (by linarith)).2.2 _).1]
        have hsm : ‖ξ‖ ≤ Real.exp (-(2 * l) + min l P.baseModulus / 2) := by
          rw [min_comm, ← hm, Real.exp_add]
          nlinarith [Real.exp_pos (-(2 * l))]
        rw [(hKl.2.2 ξ).2.2.2.2.2 hsm] at hback
        have : ‖localCoordAtOne (exp r)‖ < Real.exp (-(2 * P.baseModulus) + m / 2) := by
          rw [← hback, norm_mul, norm_ofReal_exp]
          calc ‖ξ‖ * Real.exp (2 * l - 2 * P.baseModulus) < 3 * Real.exp (-(2 * l)) * Real.exp (2 * l - 2 * P.baseModulus) :=
                mul_lt_mul_of_pos_right hξ3 (Real.exp_pos _)
            _ = 3 * Real.exp (-(2 * P.baseModulus)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
            _ ≤ Real.exp (m / 2) * Real.exp (-(2 * P.baseModulus)) :=
                mul_le_mul_of_nonneg_right hm3 (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; ring_nf
        linarith
      rw [e1, e2]; split_ifs <;> rfl

end
end MonopoleEquations.LatticeTransplantCoordinates
