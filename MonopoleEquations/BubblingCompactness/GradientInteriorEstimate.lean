import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseDerivativeEstimate

theorem directionalDeriv_const_add (e : Frame) (a : ℝ) (f : RealFourSpace → ℝ) (i : Fin 4) :
    e.directionalDeriv i (fun y => a + f y) = e.directionalDeriv i f := by
  funext x
  simp [Frame.directionalDeriv, fderiv_const_add]

theorem frameSumSecondDeriv_const_add (e : Frame) (a : ℝ) (f : RealFourSpace → ℝ) :
    frameSumSecondDeriv e (fun y => a + f y) = frameSumSecondDeriv e f := by
  funext x
  simp only [frameSumSecondDeriv, directionalDeriv_const_add]

theorem neg_add_le_two_mul_of_sq_le {p f g h S : ℝ} (hp : 32 * f ≤ p) (hp0 : 0 ≤ p) (hh : 0 ≤ h)
    (hS : S ^ 2 ≤ (4 * f * g) * (4 * g * h)) : -(p * h + g ^ 2 / 2) ≤ 2 * S := by
  have h1 : 32 * f * (h * g ^ 2) ≤ p * (h * g ^ 2) :=
    mul_le_mul_of_nonneg_right hp (mul_nonneg hh (sq_nonneg g))
  have h2 : (2 * S) ^ 2 ≤ (p * h + g ^ 2 / 2) ^ 2 := by
    nlinarith [sq_nonneg (p * h - g ^ 2 / 2)]
  have h3 : 0 ≤ p * h + g ^ 2 / 2 := by positivity
  exact (abs_le_of_sq_le_sq' h2 h3).1

theorem sq_div_four_sub_le_of_sq_eq {g s B D : ℝ} (hs : s ^ 2 = g) (hg : 0 ≤ g) :
    g ^ 2 / 4 - (4 * B ^ 2 + 16 * D ^ 4 + D) ≤ g ^ 2 / 2 - B * g - D * (1 + g * s) := by
  have h1 := sq_nonneg (g / 4 - 2 * B)
  have h2 := mul_nonneg hg (sq_nonneg (s - 4 * D))
  have h3 := sq_nonneg (g / 4 - 4 * D ^ 2)
  have e : g * (s - 4 * D) ^ 2 = g * g - 8 * D * (g * s) + 16 * D ^ 2 * g := by
    have : g * (s - 4 * D) ^ 2 = g * s ^ 2 - 8 * D * (g * s) + 16 * D ^ 2 * g := by ring
    rw [this, hs]
  nlinarith [h1, h2, h3, e]

theorem inv_mul_sq_sub_le_of_sq_le {a f g h M B s Lf Lg S LG : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (ha : 32 * M + 1 ≤ a)
    (hf0 : 0 ≤ f) (hfM : f ≤ M) (hg : 0 ≤ g) (hh : 0 ≤ h) (hs0 : 0 ≤ s) (hs : s ^ 2 = g)
    (hLf : g - B ≤ Lf) (hLg : h - B * (1 + g * s) ≤ Lg)
    (hS : S ^ 2 ≤ (4 * f * g) * (4 * g * h))
    (hLG : LG = (a + f) * Lg + g * Lf + 2 * S) {A : ℝ} (hA : A = a + M) :
    1 / (4 * A ^ 2) * ((a + f) * g) ^ 2 - (4 * B ^ 2 + 16 * (A * B) ^ 4 + A * B) ≤ LG := by
  have hp0 : 0 ≤ a + f := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hpA : a + f ≤ A := by linarith
  have hc := neg_add_le_two_mul_of_sq_le (p := a + f) (by linarith) hp0 hh hS
  have t1 : (a + f) * (h - B * (1 + g * s)) ≤ (a + f) * Lg :=
    mul_le_mul_of_nonneg_left hLg hp0
  have t2 : g * (g - B) ≤ g * Lf := mul_le_mul_of_nonneg_left hLf hg
  have hw : 0 ≤ B * (1 + g * s) := mul_nonneg hB (by positivity)
  have t3 : (a + f) * (B * (1 + g * s)) ≤ A * (B * (1 + g * s)) :=
    mul_le_mul_of_nonneg_right hpA hw
  have hy := sq_div_four_sub_le_of_sq_eq (B := B) (D := A * B) hs hg
  have hquarter : 1 / (4 * A ^ 2) * ((a + f) * g) ^ 2 ≤ g ^ 2 / 4 := by
    have hA0 : 0 < A := by linarith
    have hpg : ((a + f) * g) ^ 2 ≤ (A * g) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hp0 hg) (mul_le_mul_of_nonneg_right hpA hg) 2
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    calc ((a + f) * g) ^ 2 ≤ (A * g) ^ 2 := hpg
      _ = 4 * A ^ 2 * (g ^ 2 / 4) := by ring
  have e1 : (a + f) * (h - B * (1 + g * s)) =
      (a + f) * h - (a + f) * (B * (1 + g * s)) := by ring
  have e2 : A * (B * (1 + g * s)) = A * B * (1 + g * s) := by ring
  have e3 : g * (g - B) = g ^ 2 - B * g := by ring
  rw [hLG]
  linarith

end PointwiseDerivativeEstimate

open PointwiseDerivativeEstimate in
theorem gradientInteriorEstimate_holds [Fact FrameSumSecondDerivRules] [Fact QuadraticSubsolutionInteriorBound] : GradientInteriorEstimate := by
  intro K M B
  set M' := |M| with hM'
  set B' := |B| with hB'
  have hM0 : 0 ≤ M' := abs_nonneg M
  have hB0 : 0 ≤ B' := abs_nonneg B
  set a : ℝ := 32 * M' + 1 with ha
  set A : ℝ := a + M' with hA
  have hA1 : 1 ≤ A := by rw [hA, ha]; linarith
  have hA0 : 0 < A := by linarith
  set C1 : ℝ := 4 * B' ^ 2 + 16 * (A * B') ^ 4 + A * B' with hC1
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hc : 0 < 1 / (4 * A ^ 2) := by positivity
  obtain ⟨C0, hC0, hKO⟩ := (Fact.out : QuadraticSubsolutionInteriorBound) K (1 / (4 * A ^ 2)) hc
  refine ⟨C0 * (1 + √C1), by positivity, ?_⟩
  intro e f g h x r hr0 hr1 he hK hf hg hy
  have hxb : x ∈ ball x r := mem_ball_self hr0
  have hLB := (Fact.out : FrameSumSecondDerivRules) e (ball x r) he
  have hu : ContDiffOn ℝ ∞ (fun y => a + f y) (ball x r) := contDiffOn_const.add hf
  have hG : ContDiffOn ℝ ∞ (fun y => (a + f y) * g y) (ball x r) := hu.mul hg
  have hbound : ∀ y ∈ ball x r, 0 ≤ (a + f y) * g y ∧
      1 / (4 * A ^ 2) * ((a + f y) * g y) ^ 2 - C1 ≤ frameSumSecondDeriv e (fun y => (a + f y) * g y) y := by
    intro y hy'
    obtain ⟨hf0, hfM, hg0, hh0, hLf, hLg, hgf, hgg⟩ := hy y hy'
    have hfM' : f y ≤ M' := hfM.trans (le_abs_self M)
    have hpos : 0 ≤ a + f y := by rw [ha]; linarith
    refine ⟨mul_nonneg hpos hg0, ?_⟩
    have hprod := (hLB.2.1 (fun y => a + f y) g hu hg y hy').1
    simp only [frameSumSecondDeriv_const_add, directionalDeriv_const_add] at hprod
    have hS : (∑ i, e.directionalDeriv i f y * e.directionalDeriv i g y) ^ 2 ≤ (4 * f y * g y) * (4 * g y * h y) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      exact mul_le_mul hgf hgg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    have hBB : B ≤ B' := le_abs_self B
    have hLf' : g y - B' ≤ frameSumSecondDeriv e f y := by linarith
    have hLg' : h y - B' * (1 + g y * √(g y)) ≤ frameSumSecondDeriv e g y := by
      have : B * (1 + g y * √(g y)) ≤ B' * (1 + g y * √(g y)) :=
        mul_le_mul_of_nonneg_right hBB (by positivity)
      linarith
    exact inv_mul_sq_sub_le_of_sq_le hM0 hB0 ha.ge hf0 hfM' hg0 hh0 (Real.sqrt_nonneg _) (Real.sq_sqrt hg0)
      hLf' hLg' hS hprod hA
  have hKx := hKO e (fun y => (a + f y) * g y) x r C1 hr0 hr1 hC10 he hK hG hbound
  obtain ⟨hf0, -, hg0, -⟩ := hy x hxb
  have h1 : 1 ≤ a + f x := by rw [ha]; linarith
  have hgx : g x ≤ (a + f x) * g x := le_mul_of_one_le_left hg0 h1
  have hr2 : 0 < r ^ 2 := by positivity
  have ht : 1 ≤ 1 / r ^ 2 := by
    rw [le_div_iff₀ hr2]
    nlinarith
  have hw : 0 ≤ √C1 := Real.sqrt_nonneg _
  have hfin : C0 * (1 / r ^ 2 + √C1) ≤ C0 * (1 + √C1) / r ^ 2 := by
    have e1 : C0 * (1 + √C1) / r ^ 2 = C0 * ((1 + √C1) * (1 / r ^ 2)) := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    nlinarith
  exact hgx.trans (hKx.trans hfin)

instance instFactGradientInteriorEstimate [Fact FrameSumSecondDerivRules] [Fact QuadraticSubsolutionInteriorBound] :
    Fact GradientInteriorEstimate := ⟨gradientInteriorEstimate_holds⟩

end MonopoleEquations
