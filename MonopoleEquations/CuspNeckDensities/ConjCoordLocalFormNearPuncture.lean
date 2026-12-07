import MonopoleEquations.CuspNeckDensities.InitialDensityCuspDepth
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.TwistCoordOfLogDepth
open MonopoleEquations.PeriodicInitialDensity

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties]

lemma neighbourDepth_twistCoordOfLog_le (c : ConstantChoice) (hc : MonopoleEquations.PeriodicInitialDensity.AdmissibleConstants c) {l : ℝ} (hl : 0 < l) {V : ℂ}
    (h2 : ‖localCoordAtOne (exp V)‖ < Real.exp (-(l / 2))) (h1 : 2 * scaledLocalCoord (l, V) + 1 ≠ 0) :
    c.neighbourDepth .horizontalNeg 2 (conj (twistCoordOfLog l V)) ≤ 3 / 2 * l := by
  have hD : isVertical .horizontalNeg = false := rfl
  rw [neighbourDepth_two_of_not_isVertical hD, localCoordAtOne_conj, logNorm_conj]
  refine (smoothRamp_le_max_zero (by linarith [hc.twenty_le_initialDepth])).trans ?_
  by_cases hζ : localCoordAtOne (exp V) = 0
  · have : twistCoordOfLog l V = -1 := by simp only [twistCoordOfLog, hζ, mul_zero, twistCoordinate]; norm_num
    rw [this, localCoordAtOne_eq]; norm_num [logNorm]; linarith
  · have hη : ((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp V) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hζ
    have hv : twistCoordOfLog l V = twistCoordinate (((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp V)) := rfl
    rw [hv, localCoordAtOne_twistCoordinate hη h1, neg_div, logNorm_neg, one_div, logNorm_inv, neg_neg, logNorm_exp_mul l hζ]
    have := logNorm_lt_of_norm_lt_exp hζ h2
    apply max_le <;> linarith

lemma initialDensity_eq_potentialViaConjCoord (P : LengthIndependentData) (hP : P.IsAdmissible) (j k : ℤ) (q : ℝ × ℝ × ℂ) (hl : P.baseModulus / 2 < q.1)
    (hV : ‖latticeRelativeCoord j k q‖ < 1) (hS : latticeRelativeCoord j k q ∈ offPunctures q.1)
    (h2 : ‖localCoordAtOne (exp (latticeRelativeCoord j k q))‖ < Real.exp (-(q.1 / 2))) :
    initialDensity P.constants q.1 q.2.1 q.2.2 = potentialViaConjCoord P.constants j k q := by
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl10 : 10 < q.1 := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hlt : latticeRelativeCoord j k q = 0 ∨ logNorm (localCoordAtOne (exp (latticeRelativeCoord j k q))) < -(q.1 / 2) := by
    by_cases h0 : latticeRelativeCoord j k q = 0
    · exact Or.inl h0
    · exact Or.inr (logNorm_lt_of_norm_lt_exp (exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) h0).2.2 h2)
  have hA : -(3 / 2 * q.1) < logNorm (localCoordAtOne (twistCoordOfLog q.1 (latticeRelativeCoord j k q))) := by
    rcases hlt with h0 | h
    · rw [h0]
      have : twistCoordOfLog q.1 0 = -1 := by simp only [twistCoordOfLog, Complex.exp_zero, localCoordAtOne_eq]; norm_num [twistCoordinate]
      rw [this, localCoordAtOne_eq]; norm_num [logNorm]; linarith
    · have hζ : localCoordAtOne (exp (latticeRelativeCoord j k q)) ≠ 0 := by
        intro h0; rw [h0] at h; simp [logNorm] at h; linarith
      obtain ⟨h1, -⟩ := add_one_ne_zero_and_sub_one_ne_zero_of_mem_offPunctures hl10 hV hS
      have hη : ((Real.exp (2 * q.1) : ℝ) : ℂ) * localCoordAtOne (exp (latticeRelativeCoord j k q)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hζ
      have hv : twistCoordOfLog q.1 (latticeRelativeCoord j k q) = twistCoordinate (((Real.exp (2 * q.1) : ℝ) : ℂ) * localCoordAtOne (exp (latticeRelativeCoord j k q))) := rfl
      rw [hv, localCoordAtOne_twistCoordinate hη h1, neg_div, logNorm_neg, one_div, logNorm_inv, logNorm_exp_mul _ hζ]
      linarith
  have hor : q.1 / 2 < -logNorm (localCoordAtOne (exp (latticeRelativeCoord j k q))) ∨ latticeRelativeCoord j k q = 0 := by
    rcases hlt with h | h
    · exact Or.inr h
    · left; linarith
  rw [eq_latticeRelativeCoord_add_latticePoint j k q, initialDensity_add_latticePoint_of_four_le (by linarith) q.2.1 (latticeRelativeCoord j k q) j k,
    initialDensity_eq_basePotentialNeck P hP q.1 q.2.1 hl (latticeRelativeCoord j k q) hS hV hA hor, basePotentialNeck_eq_densityWithFreeParams]
  rfl

lemma continuousAt_triangularEndDepthSum_twistCoordOfLog (c : ConstantChoice) (hc : MonopoleEquations.PeriodicInitialDensity.AdmissibleConstants c) (j k : ℤ) {q0 : ℝ × ℝ × ℂ} (he : exp (latticeRelativeCoord j k q0) + 1 ≠ 0)
    (h1 : 2 * scaledLocalCoord (q0.1, latticeRelativeCoord j k q0) + 1 ≠ 0) (h2 : 2 * scaledLocalCoord (q0.1, latticeRelativeCoord j k q0) - 1 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℂ => c.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)))) q0 := by
  have hD : isVertical .horizontalNeg = false := rfl
  have hv : twistCoordOfLog q0.1 (latticeRelativeCoord j k q0) = twistCoordinate (scaledLocalCoord (q0.1, latticeRelativeCoord j k q0)) := rfl
  have hw0 : conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0)) ≠ 0 := by
    rw [hv]; exact (map_ne_zero _).2 (twistCoordinate_ne_zero h1 h2)
  have hw1 : conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0)) ≠ 1 := by
    rw [hv]; intro h; apply twistCoordinate_ne_one h1; have := congrArg conj h; simpa using this
  have hvq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => twistCoordOfLog q.1 (latticeRelativeCoord j k q)) q0 :=
    ContDiffAt.comp (g := fun p : ℝ × ℂ => twistCoordOfLog p.1 p.2) (f := fun q : ℝ × ℝ × ℂ => (q.1, latticeRelativeCoord j k q)) q0
      (contDiffAt_twistCoordOfLog (p := (q0.1, latticeRelativeCoord j k q0)) he h1) (contDiffAt_fst.prodMk (contDiff_latticeRelativeCoord j k).contDiffAt)
  have hwq : ContinuousAt (fun q : ℝ × ℝ × ℂ => conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))) q0 :=
    Complex.continuous_conj.continuousAt.comp hvq.continuousAt
  simp only [triangularEndDepthSum_horizontalNeg]
  exact (ContinuousAt.comp (g := c.neighbourDepth .horizontalNeg 0) (f := fun q : ℝ × ℝ × ℂ => conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)))
    (contDiffAt_neighbourDepth hc hD 0 hw0 hw1).continuousAt hwq).add
    (ContinuousAt.comp (g := c.neighbourDepth .horizontalNeg 1) (f := fun q : ℝ × ℝ × ℂ => conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q)))
    (contDiffAt_neighbourDepth hc hD 1 hw0 hw1).continuousAt hwq)

end
end MonopoleEquations.TwistCoordOfLogDepth

namespace MonopoleEquations.PeriodicInitialDensity
open MonopoleEquations.TwistCoordOfLogDepth

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties]

lemma eventuallyEq_potentialViaConjCoord_of_norm_lt_half (P : LengthIndependentData) (hP : P.IsAdmissible) {q0 : ℝ × ℝ × ℂ} (hq : q0 ∈ admissibleDomain P) {j k : ℤ}
    (hred : latticeReduce q0.1 q0.2.2 = latticeRelativeCoord j k q0) (h1 : ‖latticeRelativeCoord j k q0‖ < 1 / 2)
    (h2 : ‖localCoordAtOne (exp (latticeRelativeCoord j k q0))‖ < Real.exp (-(q0.1 / 2))) :
    ContDiffAt ℝ ∞ (potentialViaConjCoord P.constants j k) q0 ∧ ∀ᶠ q in 𝓝 q0, q ∈ admissibleDomain P ∧ initialDensity P.constants q.1 q.2.1 q.2.2 = potentialViaConjCoord P.constants j k q := by
  have hc := admissibleConstants_of_isAdmissible P hP
  obtain ⟨hl, hS, ht⟩ := hq
  have hl10 : 10 < q0.1 := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hl4 : (4 : ℝ) ≤ q0.1 := by linarith
  have hS0 : latticeRelativeCoord j k q0 ∈ offPunctures q0.1 := by
    rw [← add_latticePoint_mem_offPunctures_iff hl4 (latticeRelativeCoord j k q0) j k, ← eq_latticeRelativeCoord_add_latticePoint]; exact hS
  have he0 : exp (latticeRelativeCoord j k q0) + 1 ≠ 0 := exp_add_one_ne_zero_of_norm_lt_three (by linarith)
  obtain ⟨hη1, hη2⟩ := add_one_ne_zero_and_sub_one_ne_zero_of_mem_offPunctures hl10 (by linarith : ‖latticeRelativeCoord j k q0‖ < 1) hS0
  have hbe : cuspDepth P.constants q0.1 q0.2.2 = P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0))) := by
    rw [eq_latticeRelativeCoord_add_latticePoint j k q0, cuspDepth_add_latticePoint P.constants hl4, cuspDepth_eq_of_norm_lt_half hl4 h1]
  have ht0 : |q0.2.1| * (P.constants.lengthOffset + P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0)))) < 1 := by rw [← hbe]; exact ht
  have ht' := ht0
  rw [triangularEndDepthSum_horizontalNeg] at ht'
  have hb0 := neighbourDepth_nonneg hc .horizontalNeg 0 (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0)))
  have hb1 := neighbourDepth_nonneg hc .horizontalNeg 1 (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0)))
  have hb2 := neighbourDepth_nonneg hc .horizontalNeg 2 (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0)))
  have hA := hc.one_le_lengthOffset
  have hlb2 := neighbourDepth_twistCoordOfLog_le P.constants hc (by linarith) h2 hη1
  obtain ⟨htl1, htl2⟩ := scaleOfModulus_estimate_of_le_two_mul P.constants hc (by linarith : 0 < q0.1) hb2 (by linarith)
  have habs := abs_nonneg q0.2.1
  refine ⟨contDiffAt_potentialViaConjCoord hc (Fact.out : ProfileFunctionProperties) j k (by linarith) he0 hη1 hη2 ?_ ?_ ?_ htl1 htl2, ?_⟩
  · rw [abs_mul, abs_of_pos (by linarith : 0 < P.constants.lengthOffset)]; nlinarith
  · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0))))]
    nlinarith
  · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog q0.1 (latticeRelativeCoord j k q0))))]
    nlinarith
  have cphi : ContinuousAt (latticeRelativeCoord j k) q0 := (continuous_latticeRelativeCoord j k).continuousAt
  have E1 : ∀ᶠ q in 𝓝 q0, P.baseModulus / 2 < q.1 :=
    ContinuousAt.eventually_lt (f := fun _ : ℝ × ℝ × ℂ => P.baseModulus / 2) (g := fun q : ℝ × ℝ × ℂ => q.1)
      continuousAt_const continuousAt_fst hl
  have E2 : ∀ᶠ q in 𝓝 q0, ‖latticeRelativeCoord j k q‖ < 1 / 2 := cphi.norm.eventually_lt continuousAt_const h1
  have cz : ContinuousAt (fun q : ℝ × ℝ × ℂ => ‖localCoordAtOne (exp (latticeRelativeCoord j k q))‖) q0 :=
    (ContinuousAt.comp (g := fun V : ℂ => localCoordAtOne (exp V)) (f := latticeRelativeCoord j k) (contDiffAt_localCoordAtOne_exp he0).continuousAt cphi).norm
  have cr : ContinuousAt (fun q : ℝ × ℝ × ℂ => Real.exp (-(q.1 / 2))) q0 := by fun_prop
  have E3 := cz.eventually_lt cr h2
  have cE : ContinuousAt (fun q : ℝ × ℝ × ℂ => scaledLocalCoord (q.1, latticeRelativeCoord j k q)) q0 :=
    ContinuousAt.comp (g := scaledLocalCoord) (f := fun q : ℝ × ℝ × ℂ => (q.1, latticeRelativeCoord j k q))
      (contDiffAt_scaledLocalCoord (p := (q0.1, latticeRelativeCoord j k q0)) he0).continuousAt (continuousAt_fst.prodMk cphi)
  have E4 := ((continuousAt_const.mul cE).add continuousAt_const).eventually_ne hη1
  have E5 := ((continuousAt_const.mul cE).sub continuousAt_const).eventually_ne hη2
  have cT : ContinuousAt (fun q : ℝ × ℝ × ℂ =>
      |q.2.1| * (P.constants.lengthOffset + P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog q.1 (latticeRelativeCoord j k q))))) q0 :=
    (continuousAt_fst.comp continuousAt_snd).abs.mul (continuousAt_const.add (continuousAt_triangularEndDepthSum_twistCoordOfLog P.constants hc j k he0 hη1 hη2))
  have E6 := cT.eventually_lt continuousAt_const ht0
  filter_upwards [E1, E2, E3, E4, E5, E6] with q a1 a2 a3 a4 a5 a6
  have hq10 : 10 < q.1 := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hq4 : (4 : ℝ) ≤ q.1 := by linarith
  have hpp := ((Fact.out : PunctureEstimatesHold) q.1 hq10).localCoordAtOne_exp_puncturePos
  have c1r : Real.exp (2 * q.1) * (Real.exp (-(2 * q.1)) / 2) = 1 / 2 := by
    rw [Real.exp_neg]; field_simp
  have c1 : ((Real.exp (2 * q.1) : ℝ) : ℂ) * ((Real.exp (-(2 * q.1)) / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, c1r]; norm_num
  have a4' : 2 * (((Real.exp (2 * q.1) : ℝ) : ℂ) * localCoordAtOne (exp (latticeRelativeCoord j k q))) + 1 ≠ 0 := a4
  have a5' : 2 * (((Real.exp (2 * q.1) : ℝ) : ℂ) * localCoordAtOne (exp (latticeRelativeCoord j k q))) - 1 ≠ 0 := a5
  have hSq : latticeRelativeCoord j k q ∈ offPunctures q.1 := by
    simp only [offPunctures, Set.mem_ofPred_eq, latticeReduce_eq_self_of_norm_lt hq4 (by linarith : ‖latticeRelativeCoord j k q‖ < 2)]
    constructor
    · intro h; apply a5'; rw [h, hpp.1, c1]; norm_num
    · intro h; apply a4'; rw [h, hpp.2, mul_neg, c1]; norm_num
  refine ⟨⟨a1, ?_, ?_⟩, initialDensity_eq_potentialViaConjCoord P hP j k q a1 (by linarith) hSq a3⟩
  · rw [eq_latticeRelativeCoord_add_latticePoint j k q]; exact (add_latticePoint_mem_offPunctures_iff hq4 _ j k).2 hSq
  · rw [eq_latticeRelativeCoord_add_latticePoint j k q, cuspDepth_add_latticePoint P.constants hq4, cuspDepth_eq_of_norm_lt_half hq4 a2]; exact a6

end
end MonopoleEquations.PeriodicInitialDensity
