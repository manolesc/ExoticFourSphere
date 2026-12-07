import MonopoleEquations.CuspNeckDensities.TraceSecondDerivOfSmoothNear
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.TraceSecondDerivCalculus
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

theorem traceSecondDeriv_gradNormSq_congr {u v : ℂ → ℝ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) : traceSecondDeriv u z = traceSecondDeriv v z ∧ gradNormSq u z = gradNormSq v z := by
  have h2 : iteratedFDeriv ℝ 2 u z = iteratedFDeriv ℝ 2 v z := (h.iteratedFDeriv ℝ 2).eq_of_nhds
  have h1 : fderiv ℝ u z = fderiv ℝ v z := h.fderiv_eq
  simp [traceSecondDeriv, gradNormSq, h1, h2]

theorem traceSecondDeriv_const (c : ℝ) (z : ℂ) : traceSecondDeriv (fun _ => c) z = 0 := by
  rw [traceSecondDeriv, iteratedFDeriv_const_of_ne (by norm_num)]; simp

theorem traceSecondDeriv_add_sub {u v : ℂ → ℝ} {z : ℂ} (hu : IsSmoothNear u z) (hv : IsSmoothNear v z) :
    traceSecondDeriv (fun y => u y + v y) z = traceSecondDeriv u z + traceSecondDeriv v z ∧
    traceSecondDeriv (fun y => u y - v y) z = traceSecondDeriv u z - traceSecondDeriv v z := by
  have ha := iteratedFDeriv_add_apply (contDiffAt_two_of_isSmoothNear hu) (contDiffAt_two_of_isSmoothNear hv)
  have hs := iteratedFDeriv_sub_apply (contDiffAt_two_of_isSmoothNear hu) (contDiffAt_two_of_isSmoothNear hv)
  constructor
  · simp only [traceSecondDeriv]
    rw [show (fun y => u y + v y) = u + v from rfl, ha]; simp; ring
  · simp only [traceSecondDeriv]
    rw [show (fun y => u y - v y) = u - v from rfl, hs]; simp; ring

theorem traceSecondDeriv_const_mul {u : ℂ → ℝ} {z : ℂ} (c : ℝ) (hu : IsSmoothNear u z) : traceSecondDeriv (fun y => c * u y) z = c * traceSecondDeriv u z := by
  have h := iteratedFDeriv_const_smul_apply' (a := c) (contDiffAt_two_of_isSmoothNear hu)
  simp only [traceSecondDeriv]
  rw [show (fun y => c * u y) = fun y => c • u y from rfl, h]; simp; ring

theorem traceSecondDeriv_sum {ι : Type} (s : Finset ι) {u : ι → ℂ → ℝ} {z : ℂ} (hu : ∀ i ∈ s, IsSmoothNear (u i) z) :
    traceSecondDeriv (fun y => ∑ i ∈ s, u i y) z = ∑ i ∈ s, traceSecondDeriv (u i) z := by
  have h := iteratedFDeriv_fun_sum_apply (fun i hi => contDiffAt_two_of_isSmoothNear (hu i hi))
  simp [traceSecondDeriv, h, Finset.sum_add_distrib]

theorem traceSecondDeriv_mul {u v : ℂ → ℝ} {z : ℂ} (hu : IsSmoothNear u z) (hv : IsSmoothNear v z) : traceSecondDeriv (fun y => u y * v y) z =
    u z * traceSecondDeriv v z + v z * traceSecondDeriv u z + 2 * (fderiv ℝ u z 1 * fderiv ℝ v z 1 + fderiv ℝ u z I * fderiv ℝ v z I) := by
  have hL : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun y => u y * v y) (u y • fderiv ℝ v y + v y • fderiv ℝ u y) y :=
    ((eventually_hasFDerivAt_of_isSmoothNear hu).and (eventually_hasFDerivAt_of_isSmoothNear hv)).mono fun y hy => hy.1.mul hy.2
  have hL' := ((eventually_hasFDerivAt_of_isSmoothNear hu).self_of_nhds.smul (hasFDerivAt_fderiv_of_isSmoothNear hv)).add
    ((eventually_hasFDerivAt_of_isSmoothNear hv).self_of_nhds.smul (hasFDerivAt_fderiv_of_isSmoothNear hu))
  rw [traceSecondDeriv_eq_fderiv_fderiv, fderiv_fderiv_eq_of_eventually_hasFDerivAt hL hL', traceSecondDeriv_eq_fderiv_fderiv, traceSecondDeriv_eq_fderiv_fderiv]
  simp; ring

theorem traceSecondDeriv_gradNormSq_comp {u : ℂ → ℝ} {G : ℝ → ℝ} {z : ℂ} (hu : IsSmoothNear u z) (hG : IsSmoothNear G (u z)) :
    traceSecondDeriv (fun y => G (u y)) z = deriv G (u z) * traceSecondDeriv u z + deriv (deriv G) (u z) * gradNormSq u z ∧
    gradNormSq (fun y => G (u y)) z = deriv G (u z) ^ 2 * gradNormSq u z := by
  have hGe : ∀ᶠ y in 𝓝 z, HasDerivAt G (deriv G (u y)) (u y) :=
    (contDiffAt_of_isSmoothNear hu).continuousAt.tendsto.eventually
      (hG.mono fun x hx => (hx.differentiableAt infty_ne_zero).hasDerivAt)
  have hL : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun y => G (u y)) (deriv G (u y) • fderiv ℝ u y) y :=
    (hGe.and (eventually_hasFDerivAt_of_isSmoothNear hu)).mono fun y hy => hy.1.comp_hasFDerivAt y hy.2
  have hg : HasFDerivAt (fun y => deriv G (u y)) (deriv (deriv G) (u z) • fderiv ℝ u z) z :=
    (differentiableAt_deriv_of_isSmoothNear hG).hasDerivAt.comp_hasFDerivAt z (eventually_hasFDerivAt_of_isSmoothNear hu).self_of_nhds
  have hL' := hg.smul (hasFDerivAt_fderiv_of_isSmoothNear hu)
  constructor
  · rw [traceSecondDeriv_eq_fderiv_fderiv, fderiv_fderiv_eq_of_eventually_hasFDerivAt hL hL', traceSecondDeriv_eq_fderiv_fderiv, gradNormSq]; simp; ring
  · rw [gradNormSq, gradNormSq, fderiv_eq_of_eventually_hasFDerivAt hL]; simp; ring

lemma bilin_add_bilin_I_mul_eq_norm_sq_mul (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (hs : B 1 I = B I 1) (w : ℂ) :
    B w w + B (I * w) (I * w) = ‖w‖ ^ 2 * (B 1 1 + B I I) := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, w = x • (1 : ℂ) + y • I := ⟨w.re, w.im, by apply Complex.ext <;> simp⟩
  have h2 : I * (x • (1 : ℂ) + y • I) = (-y) • (1 : ℂ) + x • I := by apply Complex.ext <;> simp
  have hn : ‖x • (1 : ℂ) + y • I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [h2, hn]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hs]
  ring

lemma sq_add_sq_I_mul_eq_norm_sq_mul (L : ℂ →L[ℝ] ℝ) (w : ℂ) : L w ^ 2 + L (I * w) ^ 2 = ‖w‖ ^ 2 * (L 1 ^ 2 + L I ^ 2) := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, w = x • (1 : ℂ) + y • I := ⟨w.re, w.im, by apply Complex.ext <;> simp⟩
  have h2 : I * (x • (1 : ℂ) + y • I) = (-y) • (1 : ℂ) + x • I := by apply Complex.ext <;> simp
  have hn : ‖x • (1 : ℂ) + y • I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [h2, hn]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

lemma clm_apply_eq_mul_apply_one (N : ℂ →L[ℂ] ℂ) (a : ℂ) : N a = a * N 1 := by
  simpa using N.map_smul a 1

lemma clm_apply_apply_eq_mul_apply_one_one (N : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a b : ℂ) : N a b = a * b * N 1 1 := by
  have h1 : N a = a • N 1 := by simpa using N.map_smul a 1
  rw [clm_apply_eq_mul_apply_one (N a) b, h1]; simp; ring

theorem traceSecondDeriv_gradNormSq_comp_analytic {u : ℂ → ℝ} {h : ℂ → ℂ} {z : ℂ} (hA : AnalyticAt ℂ h z) (hu : IsSmoothNear u (h z)) :
    traceSecondDeriv (fun y => u (h y)) z = ‖deriv h z‖ ^ 2 * traceSecondDeriv u (h z) ∧
    gradNormSq (fun y => u (h y)) z = ‖deriv h z‖ ^ 2 * gradNormSq u (h z) := by
  set M : ℂ → ℂ →L[ℝ] ℂ := fun y => (fderiv ℂ h y).restrictScalars ℝ with hMdef
  have hh : ∀ᶠ y in 𝓝 z, HasFDerivAt h (M y) y :=
    hA.eventually_analyticAt.mono fun y hy => hy.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hue : ∀ᶠ y in 𝓝 z, HasFDerivAt u (fderiv ℝ u (h y)) (h y) :=
    hA.continuousAt.tendsto.eventually (eventually_hasFDerivAt_of_isSmoothNear hu)
  have hL : ∀ᶠ y in 𝓝 z, HasFDerivAt (fun y => u (h y)) ((fderiv ℝ u (h y)).comp (M y)) y :=
    (hue.and hh).mono fun y hy => hy.1.comp y hy.2
  have hD : HasFDerivAt (fun y => fderiv ℝ u (h y)) ((fderiv ℝ (fderiv ℝ u) (h z)).comp (M z)) z :=
    (hasFDerivAt_fderiv_of_isSmoothNear hu).comp z hh.self_of_nhds
  have hN : HasFDerivAt (fderiv ℂ h) (fderiv ℂ (fderiv ℂ h) z) z :=
    hA.fderiv.differentiableAt.hasFDerivAt
  have hM : HasFDerivAt M ((ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).comp
      ((fderiv ℂ (fderiv ℂ h) z).restrictScalars ℝ)) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).hasFDerivAt.comp z (hN.restrictScalars ℝ)
  have hL' := hD.clm_comp hM
  have hsym := (contDiffAt_of_isSmoothNear hu).isSymmSndFDerivAt (by simpa using natCast_two_le_infty)
  have hw : ∀ a, M z a = a * deriv h z := fun a => by
    simp only [hMdef, ContinuousLinearMap.coe_restrictScalars', deriv]; exact clm_apply_eq_mul_apply_one _ a
  have hN2 : ∀ a b, fderiv ℂ (fderiv ℂ h) z a b = a * b * fderiv ℂ (fderiv ℂ h) z 1 1 := clm_apply_apply_eq_mul_apply_one_one _
  have hb := bilin_add_bilin_I_mul_eq_norm_sq_mul (fderiv ℝ (fderiv ℝ u) (h z)) (hsym 1 I) (deriv h z)
  have hl := sq_add_sq_I_mul_eq_norm_sq_mul (fderiv ℝ u (h z)) (deriv h z)
  constructor
  · rw [traceSecondDeriv_eq_fderiv_fderiv, fderiv_fderiv_eq_of_eventually_hasFDerivAt hL hL', traceSecondDeriv_eq_fderiv_fderiv]
    simp [hw]
    rw [clm_apply_eq_mul_apply_one (deriv (fderiv ℂ h) z) I, ← mul_assoc, I_mul_I, neg_one_mul, map_neg]
    linarith [hb]
  · rw [gradNormSq, gradNormSq, fderiv_eq_of_eventually_hasFDerivAt hL]
    simp [hw]
    exact hl

theorem traceSecondDeriv_gradNormSq_comp_conj (u : ℂ → ℝ) (z : ℂ) : traceSecondDeriv (fun y => u (conj y)) z = traceSecondDeriv u (conj z) ∧
    gradNormSq (fun y => u (conj y)) z = gradNormSq u (conj z) := by
  have e : (fun y => u (conj y)) = u ∘ conjCLE := by funext y; simp
  have h2 : iteratedFDeriv ℝ 2 (u ∘ conjCLE) z = (iteratedFDeriv ℝ 2 u (conjCLE z)).compContinuousLinearMap
      fun _ => (conjCLE : ℂ →L[ℝ] ℂ) := by
    simpa [← iteratedFDerivWithin_univ] using
      conjCLE.iteratedFDerivWithin_comp_right u uniqueDiffOn_univ (mem_univ (conjCLE z)) 2
  have h1 : fderiv ℝ (u ∘ conjCLE) z = (fderiv ℝ u (conjCLE z)).comp (conjCLE : ℂ →L[ℝ] ℂ) :=
    conjCLE.comp_right_fderiv
  rw [e]
  constructor
  · simp only [traceSecondDeriv, h2]
    simp [iteratedFDeriv_two_apply]
  · rw [gradNormSq, gradNormSq, h1]; simp

theorem traceSecondDeriv_gradNormSq_log_norm {h : ℂ → ℂ} {z : ℂ} (hA : AnalyticAt ℂ h z) (h0 : h z ≠ 0) :
    IsSmoothNear (fun y => Real.log ‖h y‖) z ∧ traceSecondDeriv (fun y => Real.log ‖h y‖) z = 0 ∧
    gradNormSq (fun y => Real.log ‖h y‖) z = ‖deriv h z / h z‖ ^ 2 := by
  have ev : ∀ᶠ y in 𝓝 z, AnalyticAt ℂ h y ∧ h y ≠ 0 :=
    hA.eventually_analyticAt.and (hA.continuousAt.eventually_ne h0)
  refine ⟨ev.mono fun y hy => ?_, ?_, ?_⟩
  · have hc : ContDiffAt ℝ ∞ h y := hy.1.contDiffAt.restrict_scalars ℝ
    exact (hc.norm ℝ hy.2).log (norm_ne_zero_iff.2 hy.2)
  · have H := (hA.harmonicAt_log_norm h0).2.self_of_nhds
    simpa [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, traceSecondDeriv] using H
  · set M : ℂ →L[ℝ] ℂ := (fderiv ℂ h z).restrictScalars ℝ with hMdef
    have hf : HasFDerivAt h M z := hA.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hn := hf.norm_sq
    have hn0 : ‖h z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
    have hl := (hn.log hn0).const_mul (1 / 2 : ℝ)
    have e : (fun y => Real.log ‖h y‖) = fun y => (1 / 2 : ℝ) * Real.log (‖h y‖ ^ 2) := by
      funext y; rw [Real.log_pow]; push_cast; ring
    have hw : ∀ a, M a = a * deriv h z := fun a => by
      simp only [hMdef, ContinuousLinearMap.coe_restrictScalars', deriv]; exact clm_apply_eq_mul_apply_one _ a
    rw [gradNormSq, e, hl.fderiv]
    simp [hw, Complex.inner]
    have hr : ‖h z‖ ^ 2 = (h z).re ^ 2 + (h z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hw2 : ‖deriv h z‖ ^ 2 = (deriv h z).re ^ 2 + (deriv h z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hp : (h z).re ^ 2 + (h z).im ^ 2 ≠ 0 := by rw [← hr]; exact hn0
    rw [div_pow, hr, hw2]
    generalize (h z).re = a at *
    generalize (h z).im = b at *
    generalize (deriv h z).re = c
    generalize (deriv h z).im = d
    field_simp
    ring

theorem traceSecondDeriv_gradNormSq_re (z : ℂ) : traceSecondDeriv (fun y => y.re) z = 0 ∧ gradNormSq (fun y => y.re) z = 1 := by
  have h1 : ∀ y : ℂ, HasFDerivAt (fun y : ℂ => y.re) reCLM y := fun y => reCLM.hasFDerivAt
  have hf : fderiv ℝ (fun y : ℂ => y.re) = fun _ => reCLM := funext fun y => (h1 y).fderiv
  constructor
  · rw [traceSecondDeriv_eq_fderiv_fderiv, hf]; simp
  · simp [gradNormSq, hf]

theorem traceSecondDeriv_gradNormSq_bounds (u : ℂ → ℝ) (z : ℂ) : |traceSecondDeriv u z| ≤ 2 * ‖iteratedFDeriv ℝ 2 u z‖ ∧ 0 ≤ gradNormSq u z ∧
    gradNormSq u z ≤ 2 * ‖fderiv ℝ u z‖ ^ 2 := by
  have hA : ∀ m : Fin 2 → ℂ, (∀ i, ‖m i‖ = 1) → |iteratedFDeriv ℝ 2 u z m| ≤ ‖iteratedFDeriv ℝ 2 u z‖ := by
    intro m hm
    have := (iteratedFDeriv ℝ 2 u z).le_opNorm m
    simpa [hm, Real.norm_eq_abs] using this
  have hB : ∀ a : ℂ, ‖a‖ = 1 → (fderiv ℝ u z a) ^ 2 ≤ ‖fderiv ℝ u z‖ ^ 2 := by
    intro a ha
    have h := (fderiv ℝ u z).le_opNorm a
    rw [ha, mul_one, Real.norm_eq_abs] at h
    calc (fderiv ℝ u z a) ^ 2 = |fderiv ℝ u z a| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h 2
  have h11 := hA ![1, 1] (by intro i; fin_cases i <;> simp)
  have hII := hA ![I, I] (by intro i; fin_cases i <;> simp)
  refine ⟨?_, by unfold gradNormSq; positivity, ?_⟩
  · unfold traceSecondDeriv; linarith [abs_add_le (iteratedFDeriv ℝ 2 u z ![1, 1]) (iteratedFDeriv ℝ 2 u z ![I, I])]
  · unfold gradNormSq; linarith [hB 1 (by simp), hB I (by simp)]

theorem isSmoothNear_traceSecondDeriv_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E × ℂ → ℝ} {p : E × ℂ}
    (hu : IsSmoothNear u p) : IsSmoothNear (fun q : E × ℂ => traceSecondDeriv (fun y => u (q.1, y)) q.2) p := by
  refine hu.eventually_nhds.mono fun q hq => ?_
  have heq : (fun q' : E × ℂ => traceSecondDeriv (fun y => u (q'.1, y)) q'.2) =ᶠ[𝓝 q] fun q' =>
      fderiv ℝ (fderiv ℝ u) q' (0, 1) (0, 1) + fderiv ℝ (fderiv ℝ u) q' (0, I) (0, I) := by
    refine hq.eventually_nhds.mono fun q' h => ?_
    have hc : ((q'.1, 0) : E × ℂ) + ContinuousLinearMap.inr ℝ E ℂ q'.2 = q' := by ext <;> simp
    have ef : (fun y => u (q'.1, y)) = fun t => u ((q'.1, 0) + ContinuousLinearMap.inr ℝ E ℂ t) := by
      funext t; congr 1; ext <;> simp
    have h' : IsSmoothNear u ((q'.1, 0) + ContinuousLinearMap.inr ℝ E ℂ q'.2) := by rw [hc]; exact h
    simp only
    rw [traceSecondDeriv_eq_fderiv_fderiv, ef, fderiv_fderiv_comp_affine h', fderiv_fderiv_comp_affine h', hc]
    simp
  have hc : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ u)) q := (contDiffAt_fderiv_of_isSmoothNear hq).fderiv_right infty_add_one_le
  exact (((hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).congr_of_eventuallyEq heq

end MonopoleEquations.TraceSecondDerivCalculus

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.TraceSecondDerivCalculus

theorem traceSecondDerivRules_holds : TraceSecondDerivRules where
  traceSecondDeriv_congr_of_eventuallyEq h := traceSecondDeriv_gradNormSq_congr h
  traceSecondDeriv_const := traceSecondDeriv_const
  traceSecondDeriv_add_sub hu hv := traceSecondDeriv_add_sub hu hv
  traceSecondDeriv_const_mul c hu := traceSecondDeriv_const_mul c hu
  traceSecondDeriv_sum s := fun hu => traceSecondDeriv_sum s hu
  traceSecondDeriv_mul hu hv := traceSecondDeriv_mul hu hv
  traceSecondDeriv_comp hu hF := traceSecondDeriv_gradNormSq_comp hu hF
  traceSecondDeriv_comp_analyticAt hA hu := traceSecondDeriv_gradNormSq_comp_analytic hA hu
  traceSecondDeriv_comp_conj := traceSecondDeriv_gradNormSq_comp_conj
  traceSecondDeriv_log_norm hA h0 := traceSecondDeriv_gradNormSq_log_norm hA h0
  traceSecondDeriv_re := traceSecondDeriv_gradNormSq_re
  abs_traceSecondDeriv_le := traceSecondDeriv_gradNormSq_bounds
  isSmoothNear_traceSecondDeriv hu := isSmoothNear_traceSecondDeriv_param hu

instance instFactTraceSecondDerivProperties : Fact TraceSecondDerivRules := ⟨traceSecondDerivRules_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
