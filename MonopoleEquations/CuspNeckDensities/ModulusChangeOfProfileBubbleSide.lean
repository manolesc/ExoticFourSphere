import MonopoleEquations.CuspNeckDensities.ModulusChangeOfProfile
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescaleTransplant
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

section
variable (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hA : TwoArtanhHalfProperties) (hD : SmoothDiffeoFamilyClosure) (hL : LatticeTransplantSmoothFamily)
include hN hG hA hD hL

lemma isSmoothDiffeomorphFamily_modulusChangeOfProfile : IsSmoothDiffeomorphFamily largeModulusPairs (fun p : ℝ × ℝ => modulusChangeOfProfile G Gi p.1 p.2) (fun p => modulusChangeOfProfile G Gi p.2 p.1) := by
  have h1 : IsSmoothDiffeomorphFamily largeModulusPairs (fun p : ℝ × ℝ => latticeTransplant p.1 (radialNeckMap G Gi p.1 p.2)) (fun p => latticeTransplant p.1 (radialNeckMap G Gi p.2 p.1)) :=
    (hL (E := ℝ × ℝ) largeModulusPairs Prod.fst (fun p => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1) isOpen_largeModulusPairs
      contDiff_fst.contDiffOn (fun p hp => by have : 10 < p.1 := hp.1; linarith) (isSmoothDiffeomorphFamily_radialNeckRescale hN hG hD)
      (radialNeckRescale_eq_self_of_mem_largeModulusPairs hN hG)).1
  have h3 := (hD (E' := ℝ × ℝ) largeModulusPairs (fun p : ℝ × ℝ => latticeTransplant p.1 (radialNeckMap G Gi p.1 p.2))
    (fun p => latticeTransplant p.1 (radialNeckMap G Gi p.2 p.1)) (fun p : ℝ × ℝ => stripNeckRescale G Gi p.1 p.2)
    (fun p => stripNeckRescale G Gi p.2 p.1)).1 h1 (isSmoothDiffeomorphFamily_stripNeckRescale hN hG hD)
  refine isSmoothDiffeomorphFamily_congr_inverse h3 fun p hp => funext fun z => ?_
  have a : 10 < p.1 := hp.1
  have b : 10 < p.2 := hp.2
  simp only [Function.comp_apply]
  rw [latticeTransplant_stripNeckRescale_comm hN hG hA hD hL b a b a, modulusChangeOfProfile_apply]

variable {l l' : ℝ} (hl : 10 < l) (hl' : 10 < l')
include hl hl'

lemma modulusChangeOfProfile_neg_conj (z : ℂ) : modulusChangeOfProfile G Gi l l' (-conj z) = -conj (modulusChangeOfProfile G Gi l l' z) ∧
    modulusChangeOfProfile G Gi l l' (-z) = -modulusChangeOfProfile G Gi l l' z := by
  obtain ⟨a1, a2⟩ := latticeTransplant_radialNeckRescale_neg_conj hN hG hA hD hL hl hl hl' z
  rw [modulusChangeOfProfile_apply, modulusChangeOfProfile_apply, modulusChangeOfProfile_apply, a1, a2, (stripNeckRescale_neg_conj hN hG (by linarith) (by linarith) _).1,
    (stripNeckRescale_neg_conj hN hG (by linarith) (by linarith) _).2]
  exact ⟨rfl, rfl⟩

lemma onBubbleSide_modulusChangeOfProfile_of_onBubbleSide {z : ℂ} (h : OnBubbleSide l z) : OnBubbleSide l' (modulusChangeOfProfile G Gi l l' z) := by
  obtain ⟨h1, h2⟩ := h
  have hd := modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' (z := latticeReduce l z) (j := 0) (k := 0)
    (by rw [latticePoint_zero, sub_zero]; linarith)
  simp only [latticePoint_zero, sub_zero, zero_add] at hd
  have hr := norm_radialNeckRescale_lt_exp_neg hN hG (by linarith) (by linarith) h2 (A' := l')
  have hs : Real.exp (-l') ≤ 1 / 20 := exp_neg_le_of_five_le (by linarith)
  have hz := (hA.norm_twoArtanhHalf_bounds (radialNeckMap G Gi l l' (localCoordAtOne (exp (latticeReduce l z)))) (by linarith)).2
  rw [OnBubbleSide, (latticeIndex_modulusChangeOfProfile hN hG hA hD hL hl hl' z).2.2]
  exact ⟨by rw [hd.1]; linarith, by rw [hd.2.2]; exact hr⟩

lemma onBubbleSide_modulusChangeOfProfile_iff (z : ℂ) : OnBubbleSide l' (modulusChangeOfProfile G Gi l l' z) ↔ OnBubbleSide l z := by
  refine ⟨fun h => ?_, onBubbleSide_modulusChangeOfProfile_of_onBubbleSide hN hG hA hD hL hl hl'⟩
  have := onBubbleSide_modulusChangeOfProfile_of_onBubbleSide hN hG hA hD hL hl' hl h
  rwa [modulusChangeOfProfile_swap_apply_apply hN hG hA hD hL hl hl'] at this

lemma modulusChangeOfProfile_puncturePos (hP : PunctureEstimatesHold) : modulusChangeOfProfile G Gi l l' (puncturePos l : ℂ) = (puncturePos l' : ℂ) := by
  have l0 : 0 < l := by linarith
  have l0' : 0 < l' := by linarith
  have p := hP l hl
  have p' := hP l' hl'
  have e2 : Real.exp (-(2 * l)) ≤ 1 / 20 := exp_neg_le_of_five_le (by linarith)
  have hpos : 0 ≤ puncturePos l := le_trans (by positivity) p.puncturePos_bounds.1
  have hn : ‖(puncturePos l : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]; linarith [p.puncturePos_bounds.2]
  have hd := modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one hN hG hA hD hL hl hl' (z := (puncturePos l : ℂ)) (j := 0) (k := 0)
    (by rwa [latticePoint_zero, sub_zero])
  simp only [latticePoint_zero, sub_zero, zero_add] at hd
  have hm : 0 ≤ min l l' := le_of_lt (lt_min l0 l0')
  have hb : ‖((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)‖ ≤ Real.exp (-(2 * l) + min l l' / 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.exp (-(2 * l)) ≤ Real.exp (-(2 * l) + min l l' / 2) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-(2 * l))]
  rw [hd.1, p.localCoordAtOne_exp_puncturePos.1, radialNeckRescale_eq_mul_exp_of_norm_le hN hG l0 l0' hb]
  have e : ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) * ((Real.exp (2 * l - 2 * l') : ℝ) : ℂ) =
      ((Real.exp (-(2 * l')) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
  have hn' : ‖(puncturePos l' : ℂ)‖ < 3 := by
    have e2' : Real.exp (-(2 * l')) ≤ 1 / 20 := exp_neg_le_of_five_le (by linarith)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) p'.puncturePos_bounds.1)]
    linarith [p'.puncturePos_bounds.2]
  rw [e, ← p'.localCoordAtOne_exp_puncturePos.1, (hA.twoArtanhHalf_localCoord_exp _ hn').1]

end

end MonopoleEquations.RadialNeckRescaleTransplant
