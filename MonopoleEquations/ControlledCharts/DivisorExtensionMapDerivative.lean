import MonopoleEquations.ControlledCharts.DivisorExtensionMapAnalyticity
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivisorExtensionMap
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma mul_fderiv_mul_sub_mul_fderiv_eq_sq_mul_fderiv {h r : ComplexTwoSpace → ℂ} {q : ComplexTwoSpace} (hh : DifferentiableAt ℂ h q) (hr : DifferentiableAt ℂ r q) (z : ComplexTwoSpace) :
    h q * fderiv ℂ (fun y => r y * h y) q z - (r q * h q) * fderiv ℂ h q z = h q ^ 2 * fderiv ℂ r q z := by
  have H : HasFDerivAt (fun y => r y * h y) (r q • fderiv ℂ h q + h q • fderiv ℂ r q) q :=
    hr.hasFDerivAt.mul hh.hasFDerivAt
  rw [H.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

lemma fderiv_apply_zero_pair_eq_mul_of_hasDerivAt_snd {h : ComplexTwoSpace → ℂ} {q : ComplexTwoSpace} (hh : DifferentiableAt ℂ h q) {d : ℂ}
    (hd : HasDerivAt (fun b => h (q.1, b)) d q.2) (c : ℂ) : fderiv ℂ h q (0, c) = c * d := by
  have h1 : HasDerivAt (fun b : ℂ => ((q.1, b) : ComplexTwoSpace)) ((0 : ℂ), (1 : ℂ)) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h2 : HasDerivAt (fun b => h (q.1, b)) (fderiv ℂ h q ((0 : ℂ), (1 : ℂ))) q.2 :=
    hh.hasFDerivAt.comp_hasDerivAt q.2 h1
  rw [hd.unique h2, show ((0 : ℂ), c) = c • ((0 : ℂ), (1 : ℂ)) by simp, map_smul, smul_eq_mul]

lemma fderiv_apply_pair_zero_eq_mul_of_hasDerivAt_fst {h : ComplexTwoSpace → ℂ} {q : ComplexTwoSpace} (hh : DifferentiableAt ℂ h q) {d : ℂ}
    (hd : HasDerivAt (fun a => h (a, q.2)) d q.1) (c : ℂ) : fderiv ℂ h q (c, 0) = c * d := by
  have h1 : HasDerivAt (fun a : ℂ => ((a, q.2) : ComplexTwoSpace)) ((1 : ℂ), (0 : ℂ)) q.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun a => h (a, q.2)) (fderiv ℂ h q ((1 : ℂ), (0 : ℂ))) q.1 :=
    hh.hasFDerivAt.comp_hasDerivAt q.1 h1
  rw [hd.unique h2, show (c, (0 : ℂ)) = c • ((1 : ℂ), (0 : ℂ)) by simp, map_smul, smul_eq_mul]

lemma extensionMap_three_ne_zero (D : TubeFace) {w : ℂ} (hw1 : w ≠ 1) : extensionMap D (0, w) 3 ≠ 0 := by
  have hw' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  rw [extensionMap_zero_left_eq_extensionOnDivisor D w hw1]; unfold extensionOnDivisor
  have h7 : ((√7 : ℝ) : ℂ) ≠ 0 := by simp
  split_ifs <;> simp [h7, hw']

lemma differentiableAt_extensionMap (D : TubeFace) (i : Fin 5) {w : ℂ} (hw1 : w ≠ 1) :
    DifferentiableAt ℂ (fun q => extensionMap D q i) ((0 : ℂ), w) :=
  (analyticAt_extensionMap D i (extensionDenominator_zero_left_ne_zero D w hw1)).differentiableAt

lemma hasDerivAt_extensionMap_zero_of_hasDerivAt (D : TubeFace) (i : Fin 5) {w : ℂ} (hw1 : w ≠ 1) {d : ℂ}
    (hd : HasDerivAt (fun b => extensionOnDivisor D b i) d w) : HasDerivAt (fun b => extensionMap D ((0 : ℂ), b) i) d w := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hw1] with b hb using extensionMap_zero_left_eq_extensionOnDivisor D b hb i

lemma exists_extensionMap_minor_fderiv_ne_zero (D : TubeFace) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (z : ComplexTwoSpace) (hz : z ≠ 0) :
    ∃ i j : Fin 5, extensionMap D ((0 : ℂ), w) i * fderiv ℂ (fun q => extensionMap D q j) ((0 : ℂ), w) z -
      extensionMap D ((0 : ℂ), w) j * fderiv ℂ (fun q => extensionMap D q i) ((0 : ℂ), w) z ≠ 0 := by
  have h7 : ((√7 : ℝ) : ℂ) ≠ 0 := by simp
  have hw' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  have h3 := extensionMap_three_ne_zero D hw1
  obtain ⟨z1, z2⟩ := z
  rcases isVertical_eq_true_or_eq_false D with hD | hD
  · by_cases hz1 : z1 = 0
    · subst hz1
      have hz2 : z2 ≠ 0 := by intro h; apply hz; simp [h]
      refine ⟨3, 4, ?_⟩
      have d3 : HasDerivAt (fun b => extensionOnDivisor D b 3) (-(√7 : ℝ) / 4) w := by
        have : (fun b => extensionOnDivisor D b 3) = fun b => (-(√7 : ℝ) / 4 : ℂ) * b + (√7 : ℝ) / 4 := by
          funext b; simp [extensionOnDivisor, hD]; ring
        rw [this]; simpa using ((hasDerivAt_id w).const_mul (-(√7 : ℝ) / 4 : ℂ)).add_const (((√7 : ℝ) : ℂ) / 4)
      have d4 : HasDerivAt (fun b => extensionOnDivisor D b 4) (1 / 2) w := by
        have : (fun b => extensionOnDivisor D b 4) = fun b => (1 / 2 : ℂ) * b + 1 / 2 := by
          funext b; simp [extensionOnDivisor, hD]; ring
        rw [this]; simpa using ((hasDerivAt_id w).const_mul (1 / 2 : ℂ)).add_const (1 / 2 : ℂ)
      rw [fderiv_apply_zero_pair_eq_mul_of_hasDerivAt_snd (differentiableAt_extensionMap D 4 hw1) (hasDerivAt_extensionMap_zero_of_hasDerivAt D 4 hw1 d4), fderiv_apply_zero_pair_eq_mul_of_hasDerivAt_snd (differentiableAt_extensionMap D 3 hw1) (hasDerivAt_extensionMap_zero_of_hasDerivAt D 3 hw1 d3),
        extensionMap_zero_left_eq_extensionOnDivisor D w hw1, extensionMap_zero_left_eq_extensionOnDivisor D w hw1]
      simp only [extensionOnDivisor, hD, if_true]
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      intro h
      have : z2 * ((√7 : ℝ) / 4 : ℂ) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact hz2 h'
      · exact h7 (by linear_combination 4 * h')
    · refine ⟨3, 1, ?_⟩
      have e : (fun q => extensionMap D q 1) = fun q => q.1 * extensionMap D q 3 := funext fun q => by rw [extensionMap_one_eq_mul_extensionMap_three]; simp [hD]
      rw [e, show extensionMap D ((0 : ℂ), w) 1 = ((0 : ℂ), w).1 * extensionMap D ((0 : ℂ), w) 3 from congrFun e _,
        mul_fderiv_mul_sub_mul_fderiv_eq_sq_mul_fderiv (differentiableAt_extensionMap D 3 hw1) differentiableAt_fst]
      simp [fderiv_fst, hz1, h3]
  · by_cases hz2 : z2 = 0
    · subst hz2
      have hz1 : z1 ≠ 0 := by intro h; apply hz; simp [h]
      refine ⟨3, 2, ?_⟩
      set r : ComplexTwoSpace → ℂ := fun q => 2 / (√7 : ℝ) * (2 * q.1 * q.2 + q.2 - 1) with hr
      have e : (fun q => extensionMap D q 2) = fun q => r q * extensionMap D q 3 := funext fun q => extensionMap_two_eq_mul_three_of_not_isVertical D hD q
      have hrd : DifferentiableAt ℂ r ((0 : ℂ), w) := by rw [hr]; fun_prop
      have dr : HasDerivAt (fun a => r (a, w)) (2 / (√7 : ℝ) * (2 * w)) 0 := by
        have : (fun a => r (a, w)) = fun a => (2 / (√7 : ℝ) * (2 * w) : ℂ) * a + 2 / (√7 : ℝ) * (w - 1) := by
          funext a; simp only [hr]; ring
        rw [this]; simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 / (√7 : ℝ) * (2 * w) : ℂ)).add_const (2 / ((√7 : ℝ) : ℂ) * (w - 1))
      rw [e, show extensionMap D ((0 : ℂ), w) 2 = r ((0 : ℂ), w) * extensionMap D ((0 : ℂ), w) 3 from congrFun e _,
        mul_fderiv_mul_sub_mul_fderiv_eq_sq_mul_fderiv (differentiableAt_extensionMap D 3 hw1) hrd, fderiv_apply_pair_zero_eq_mul_of_hasDerivAt_fst hrd dr]
      simp [hz1, h3, hw0, h7]
    · refine ⟨3, 1, ?_⟩
      have e : (fun q => extensionMap D q 1) = fun q => q.2 * extensionMap D q 3 := funext fun q => by rw [extensionMap_one_eq_mul_extensionMap_three]; simp [hD]
      rw [e, show extensionMap D ((0 : ℂ), w) 1 = ((0 : ℂ), w).2 * extensionMap D ((0 : ℂ), w) 3 from congrFun e _,
        mul_fderiv_mul_sub_mul_fderiv_eq_sq_mul_fderiv (differentiableAt_extensionMap D 3 hw1) differentiableAt_snd]
      simp [fderiv_snd, hz2, h3]

end MonopoleEquations.DivisorExtensionMap
