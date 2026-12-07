import MonopoleEquations.AreaEstimates.TotalInteractionProfile
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TotalInteractionProfile
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.LongNeckCharts

theorem lineNeckRescale_le_mul [Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) : ∃ c : ℝ, 0 < c ∧
    ∀ A A' x, 0 < A → A ≤ 3 * A' → A' ≤ 3 * A → 0 < x → x < A → lineNeckRescale G Gi A A' x ≤ 2 / c * x := by
  obtain ⟨c, c0, hc⟩ := exists_pos_le_deriv_lineNeckRescale hG
  refine ⟨c, c0, fun A A' x hA h1 h2 x0 x1 => ?_⟩
  have hA' : 0 < A' := by linarith
  have mono := lineNeckRescale_strictMono hG hA hA'
  have mono' := lineNeckRescale_strictMono hG hA' hA
  have e0 : lineNeckRescale G Gi A A' 0 = 0 := lineNeckRescale_eq_self_of_le hG hA hA' (by have := le_min hA.le hA'.le; linarith)
  have eA : lineNeckRescale G Gi A A' A = A' := by rw [lineNeckRescale_eq_shift_of_le hG hA hA' (by have := le_min hA.le hA'.le; linarith)]; ring
  set y := lineNeckRescale G Gi A A' x with hy
  have y0 : 0 < y := by rw [← e0]; exact mono x0
  have y1 : y < A' := by rw [← eA]; exact mono x1
  have inv : lineNeckRescale G Gi A' A y = x := by rw [hy, lineNeckRescale_comp hG hA hA' hA, lineNeckRescale_self hG hA]
  rcases le_total y (5 / 6 * A') with q | q
  · have := (hc A' A y hA' h2 h1 y0 y1).2 q
    rw [inv] at this
    have : y ≤ x / c := by rw [le_div_iff₀ c0]; linarith
    calc y ≤ x / c := this
      _ ≤ 2 / c * x := by rw [div_mul_eq_mul_div]; gcongr; linarith
  · have a := (hc A' A (5 / 6 * A') hA' h2 h1 (by positivity) (by linarith)).2 le_rfl
    have b := mono'.monotone q
    rw [inv] at b
    have : c * A' ≤ 6 / 5 * x := by nlinarith
    have : y ≤ 2 / c * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ c0]; nlinarith
    exact this

theorem isSmoothNear_and_traceSecondDeriv_comp_re [Fact TraceSecondDerivRules] (F : ℝ → ℝ) (N ε : ℝ) (w : ℂ) (hF : IsSmoothNear F (N - ε * w.re)) :
    IsSmoothNear (fun y : ℂ => F (N - ε * y.re)) w ∧
      traceSecondDeriv (fun y : ℂ => F (N - ε * y.re)) w = ε ^ 2 * deriv (deriv F) (N - ε * w.re) := by
  have L := (@Fact.out TraceSecondDerivRules _)
  have hre : ContDiff ℝ ∞ (fun y : ℂ => y.re) := Complex.reCLM.contDiff
  have hu : ContDiff ℝ ∞ (fun y : ℂ => N - ε * y.re) := contDiff_const.sub (contDiff_const.mul hre)
  refine ⟨isSmoothNear_comp hu hF, ?_⟩
  have c := (L.traceSecondDeriv_comp (u := fun y : ℂ => N - ε * y.re) (F := F) (isSmoothNear_of_contDiff hu w) hF).1
  have l0 : traceSecondDeriv (fun y : ℂ => N - ε * y.re) w = 0 := by
    have s := (L.traceSecondDeriv_add_sub (u := fun _ : ℂ => N) (v := fun y : ℂ => ε * y.re) (z := w) (isSmoothNear_of_contDiff contDiff_const w)
      (isSmoothNear_of_contDiff (contDiff_const.mul hre) w)).2
    rw [s, L.traceSecondDeriv_const, L.traceSecondDeriv_const_mul ε (isSmoothNear_of_contDiff hre w), (L.traceSecondDeriv_re w).1]; ring
  have hd : HasFDerivAt (fun y : ℂ => N - ε * y.re) ((0 : ℂ →L[ℝ] ℝ) - ε • Complex.reCLM) w :=
    (hasFDerivAt_const N w).sub (Complex.reCLM.hasFDerivAt.const_mul ε)
  have g : gradNormSq (fun y : ℂ => N - ε * y.re) w = ε ^ 2 := by
    simp only [gradNormSq, hd.fderiv]
    simp
  rw [c, l0, g]; ring

theorem inv_max_one_sq_div_le_sq_mul {r M Y ε A μ D : ℝ} (r0 : 0 < r) (M0 : 0 < M) (Y0 : 0 < Y) (he : ε = r * Y) (p : 0 < A + μ)
    (hb : A + μ ≤ M * Y) (hD : ((A + μ) ^ 2)⁻¹ ≤ D) : (max 1 (M ^ 2 / r ^ 2))⁻¹ ≤ ε ^ 2 * D := by
  have h1 : (max 1 (M ^ 2 / r ^ 2))⁻¹ ≤ (M ^ 2 / r ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (le_max_right _ _)
  have h2 : ((M * Y) ^ 2)⁻¹ ≤ ((A + μ) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
  have h3 : (M ^ 2 / r ^ 2)⁻¹ = ε ^ 2 * ((M * Y) ^ 2)⁻¹ := by
    rw [he]; field_simp
  have e2 : 0 ≤ ε ^ 2 := sq_nonneg _
  calc (max 1 (M ^ 2 / r ^ 2))⁻¹ ≤ (M ^ 2 / r ^ 2)⁻¹ := h1
    _ = ε ^ 2 * ((M * Y) ^ 2)⁻¹ := h3
    _ ≤ ε ^ 2 * D := by gcongr; linarith

end MonopoleEquations.TotalInteractionProfile
