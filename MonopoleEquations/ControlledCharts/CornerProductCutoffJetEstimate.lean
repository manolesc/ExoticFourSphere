import MonopoleEquations.ControlledCharts.CornerComplexCoordCutoff
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

abbrev fstCLM : ComplexTwoSpace →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
abbrev sndCLM : ComplexTwoSpace →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

def ThirdOrderDerivBoundedOnBall (f : RealFourSpace → ℝ) (δ C : ℝ) : Prop := ∀ y ∈ ball (0 : RealFourSpace) δ, ContDiffAt ℝ ∞ f y ∧ ‖fderiv ℝ f y‖ ≤ C ∧
  ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ ≤ C

def weightedNorm (p q : ℝ) (v : RealFourSpace) : ℝ := ‖(realFourSpaceToComplexPair v).1‖ / p + ‖(realFourSpaceToComplexPair v).2‖ / q

theorem mul_mul_sq_le_one_div_sixteen {A M s3 l t W : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (h1 : 2 * A + 3 ≤ s3) (h2 : 3072 * M ≤ s3)
    (hl : s3 ≤ l) (ht0 : 0 ≤ t) (ht : t ≤ Real.exp (-l / 2)) (hW0 : 0 ≤ W) (hW : W ≤ 2 * A + 3 + l) :
    M * (t * W ^ 2) ≤ 1 / 16 := by
  have hs : 0 < s3 := by linarith
  have hl0 : 0 < l := by linarith
  have e1 : t * W ^ 2 ≤ Real.exp (-l / 2) * (2 * A + 3 + l) ^ 2 := by gcongr
  have e2 := exp_neg_half_mul_sq_le_div (c := 2 * A + 3) (l := l) (by linarith) (by linarith) hl0
  have e3 : 192 / l ≤ 192 / s3 := by gcongr
  have e4 : M * (192 / s3) ≤ 1 / 16 := by
    rw [mul_div_assoc', div_le_iff₀ hs]; linarith
  calc M * (t * W ^ 2) ≤ M * (192 / s3) := by gcongr; linarith
    _ ≤ _ := e4

section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

set_option maxHeartbeats 800000 in
theorem jet_estimate_product_cutoffs_two_coords {x : RealFourSpace} (hd : (realFourSpaceToComplexPair x).1 ≠ 0) (he : (realFourSpaceToComplexPair x).2 ≠ 0) {m1 m2 s3 A K C δ : ℝ}
    (hK : ∀ t, |deriv smoothStep t| ≤ K ∧ |deriv (deriv smoothStep) t| ≤ K) (hK0 : 0 ≤ K)
    (hm1 : 1 ≤ m1) (hm1' : m1 ≤ 2) (hm2 : 1 ≤ m2) (hm2' : m2 ≤ 2) (hA : 1 ≤ A) (hC : 0 ≤ C)
    {PD PE S : RealFourSpace → ℝ} (cPD : ThirdOrderDerivBoundedOnBall PD δ C) (cPE : ThirdOrderDerivBoundedOnBall PE δ C) (cS : ThirdOrderDerivBoundedOnBall S δ C)
    (zPD : ∀ y ∈ ball (0 : RealFourSpace) δ, projSecondComplexCoord y = y → PD y = 0) (zS : ∀ y ∈ ball (0 : RealFourSpace) δ, projSecondComplexCoord y = y → S y = 0)
    (zPE : ∀ y ∈ ball (0 : RealFourSpace) δ, projFirstComplexCoord y = y → PE y = 0) (hx : x ∈ ball (0 : RealFourSpace) δ)
    (hlD : s3 ≤ -m1 * logNormCoordinate fstCLM x) (hlE : 0 ≤ -m2 * logNormCoordinate sndCLM x)
    (hs1 : 2 * A + 3 ≤ s3) (hs2 : 3072 * (4 * (2 * K + 1) * C + 16 * (2 * K + 1) ^ 2 * C) ≤ s3) (v : RealFourSpace) :
    |⟪complexSecondDeriv (fun y => complexCoordCutoff fstCLM m1 s3 y * PD y + complexCoordCutoff sndCLM m2 s3 y * PE y -
        complexCoordCutoff fstCLM m1 s3 y * (complexCoordCutoff sndCLM m2 s3 y * S y)) x v, v⟫| ≤
      1 / 8 * weightedNorm (‖(realFourSpaceToComplexPair x).1‖ * (A + -m1 * logNormCoordinate fstCLM x)) (‖(realFourSpaceToComplexPair x).2‖ * (A + -m2 * logNormCoordinate sndCLM x)) v ^ 2 := by
  set dd := ‖(realFourSpaceToComplexPair x).1‖ with hdd
  set ee := ‖(realFourSpaceToComplexPair x).2‖ with hee
  set lD := -m1 * logNormCoordinate fstCLM x with hlDd
  set lE := -m2 * logNormCoordinate sndCLM x with hlEd
  set a := A + lD with ha
  set b := A + lE with hb
  set N := weightedNorm (dd * a) (ee * b) with hNd
  set K1 := 2 * K + 1 with hK1
  set M := 4 * K1 * C + 16 * K1 ^ 2 * C with hM
  have dd0 : 0 < dd := norm_pos_iff.mpr hd
  have ee0 : 0 < ee := norm_pos_iff.mpr he
  have lD0 : 0 ≤ lD := by linarith
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  obtain ⟨dde, dd1⟩ := le_exp_neg_half_of_eq_neg_mul_log dd0 hm1 hm1' (l := lD) rfl lD0
  obtain ⟨eee, ee1⟩ := le_exp_neg_half_of_eq_neg_mul_log ee0 hm2 hm2' (l := lE) rfl hlE
  have hN0 : ∀ w, 0 ≤ N w := fun w => by rw [hNd, weightedNorm]; positivity
  have hNJ : ∀ w, N (complexStructure w) = N w := fun w => by rw [hNd, weightedNorm, weightedNorm, norm_fst_realFourSpaceToComplexPair_complexStructure, norm_snd_realFourSpaceToComplexPair_complexStructure]
  have hn1 : ∀ w, ‖(realFourSpaceToComplexPair w).1‖ ≤ dd * a * N w := by
    intro w; rw [hNd, weightedNorm, mul_add, mul_div_cancel₀ _ (by positivity)]
    have : 0 ≤ dd * a * (‖(realFourSpaceToComplexPair w).2‖ / (ee * b)) := by positivity
    linarith
  have hn2 : ∀ w, ‖(realFourSpaceToComplexPair w).2‖ ≤ ee * b * N w := by
    intro w; rw [hNd, weightedNorm, mul_add, mul_div_cancel₀ _ (by positivity)]
    have : 0 ≤ ee * b * (‖(realFourSpaceToComplexPair w).1‖ / (dd * a)) := by positivity
    linarith
  have tD : ee * b ≤ A + 2 := by
    calc ee * b ≤ Real.exp (-lE / 2) * b := by gcongr
      _ = (A + lE) * Real.exp (-lE / 2) := by ring
      _ ≤ _ := add_mul_exp_neg_half_le (by linarith) hlE
  have tE : dd * a ≤ A + 2 := by
    calc dd * a ≤ Real.exp (-lD / 2) * a := by gcongr
      _ = (A + lD) * Real.exp (-lD / 2) := by ring
      _ ≤ _ := add_mul_exp_neg_half_le (by linarith) lD0
  have hσ : 0 ≤ A + s3 + 1 := by linarith
  have hK10 : 1 ≤ K1 := by linarith
  have hM0 : 0 ≤ M := by positivity
  set WD := a + ee * b + 1 with hWD
  set WE := b + dd * a + 1 with hWE
  have eb0 : 0 ≤ ee * b := by positivity
  have da0 : 0 ≤ dd * a := by positivity
  have WD0 : 0 ≤ WD := by linarith
  have WE0 : 0 ≤ WE := by linarith
  have x2 : ‖x - projSecondComplexCoord x‖ = dd := by rw [← projFirstComplexCoord_eq_sub, norm_projFirstComplexCoord]
  have x1 : ‖x - projFirstComplexCoord x‖ = ee := by rw [← projSecondComplexCoord_eq_sub, norm_projSecondComplexCoord]
  have jD : ∀ {f : RealFourSpace → ℝ}, ThirdOrderDerivBoundedOnBall f δ C → (∀ y ∈ ball (0 : RealFourSpace) δ, projSecondComplexCoord y = y → f y = 0) →
      ScaledJetBound f x N WD (C * dd) := by
    intro f cf zf
    have := scaledJetBound_of_eq_zero_on_fixedPoints (ρ := f) (Q := projSecondComplexCoord) projSecondComplexCoord_idem norm_projSecondComplexCoord_le (y := x) (δ := δ) (C := C) (fun y hy => (cf y hy).1) zf
      (fun y hy => (cf y hy).2.1) (fun y hy => (cf y hy).2.2.1) (fun y hy => (cf y hy).2.2.2) hx
      (N := N) (α := a) (τ := ee * b) (fun w => by rw [x2, ← projFirstComplexCoord_eq_sub, norm_projFirstComplexCoord]; exact hn1 w)
      (fun w => by rw [norm_projSecondComplexCoord]; exact hn2 w) hNJ hN0 a0.le eb0 (by rw [x2]; exact dd1)
    rw [x2] at this
    exact this.mono hN0 le_rfl (by linarith) (by linarith)
  have jE : ScaledJetBound PE x N WE (C * ee) := by
    have := scaledJetBound_of_eq_zero_on_fixedPoints (ρ := PE) (Q := projFirstComplexCoord) projFirstComplexCoord_idem norm_projFirstComplexCoord_le (y := x) (δ := δ) (C := C) (fun y hy => (cPE y hy).1) zPE
      (fun y hy => (cPE y hy).2.1) (fun y hy => (cPE y hy).2.2.1) (fun y hy => (cPE y hy).2.2.2) hx
      (N := N) (α := b) (τ := dd * a) (fun w => by rw [x1, ← projSecondComplexCoord_eq_sub, norm_projSecondComplexCoord]; exact hn2 w)
      (fun w => by rw [norm_projFirstComplexCoord]; exact hn1 w) hNJ hN0 b0.le da0 (by rw [x1]; exact ee1)
    rw [x1] at this
    exact this.mono hN0 le_rfl (by linarith) (by linarith)
  obtain ⟨bD, -⟩ := weightedJetBound_complexCoordCutoff fstCLM (x := x) hd (m := m1) (s3 := s3) (A := A) (N := N) hK hK0 hm1 hm1' a0 hσ hn1 hN0
  obtain ⟨bE, bE0⟩ := weightedJetBound_complexCoordCutoff sndCLM (x := x) he (m := m2) (s3 := s3) (A := A) (N := N) hK hK0 hm2 hm2' b0 hσ hn2 hN0
  have toJP : ∀ {f : RealFourSpace → ℝ} {W : ℝ}, WeightedJetBound f x N 1 (2 * K * (A + s3 + 1)) (2 * K * (A + s3 + 1) ^ 2) →
      A + s3 + 1 ≤ W → ScaledJetBound f x N W K1 := by
    intro f W hf hW
    refine hf.mono hN0 hK10 ?_ ?_
    · calc 2 * K * (A + s3 + 1) ≤ 2 * K * W := by gcongr
        _ ≤ K1 * W := by nlinarith
    · have : (A + s3 + 1) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hσ hW 2
      calc 2 * K * (A + s3 + 1) ^ 2 ≤ 2 * K * W ^ 2 := by gcongr
        _ ≤ K1 * W ^ 2 := by nlinarith [sq_nonneg W]
  have sWD : A + s3 + 1 ≤ WD := by linarith
  have T1 := ScaledJetBound.mul WD0 hN0 hNJ (toJP bD sWD) (jD cPD zPD)
  have T3 := ScaledJetBound.mul WD0 hN0 hNJ (toJP bD sWD) (ScaledJetBound.mul WD0 hN0 hNJ (toJP bE sWD) (jD cS zS))
  have smD : M * (dd * WD ^ 2) ≤ 1 / 16 :=
    mul_mul_sq_le_one_div_sixteen (by linarith) hM0 hs1 hs2 hlD dd0.le dde WD0 (by linarith)
  have T2 : ∃ c0 c1 X, WeightedJetBound (fun y => complexCoordCutoff sndCLM m2 s3 y * PE y) x N c0 c1 X ∧ X ≤ 1 / 16 := by
    rcases lt_or_ge lE s3 with h | h
    · exact ⟨_, _, _, WeightedJetBound.mul hNJ (bE0 h) jE, by norm_num⟩
    · have sWE : A + s3 + 1 ≤ WE := by linarith
      refine ⟨_, _, _, ScaledJetBound.mul WE0 hN0 hNJ (toJP bE sWE) jE, ?_⟩
      have smE : M * (ee * WE ^ 2) ≤ 1 / 16 :=
        mul_mul_sq_le_one_div_sixteen (by linarith) hM0 hs1 hs2 h ee0.le eee WE0 (by linarith)
      have : 4 * (K1 * (C * ee)) * WE ^ 2 ≤ M * (ee * WE ^ 2) := by
        have h0 : 0 ≤ 16 * K1 ^ 2 * C * (ee * WE ^ 2) := by positivity
        have h1 : M * (ee * WE ^ 2) = 4 * (K1 * (C * ee)) * WE ^ 2 + 16 * K1 ^ 2 * C * (ee * WE ^ 2) := by
          rw [hM]; ring
        linarith
      linarith
  obtain ⟨c0, c1, X, hT2, hX⟩ := T2
  have hall := (WeightedJetBound.sub (WeightedJetBound.add T1 hT2) T3).2.2.2 v
  refine le_trans hall (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have : 4 * (K1 * (C * dd)) * WD ^ 2 + 4 * (K1 * (4 * (K1 * (C * dd)))) * WD ^ 2 = M * (dd * WD ^ 2) := by
    rw [hM]; ring
  linarith
end

end MonopoleEquations.CornerOverlapCorrection
