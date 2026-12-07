import MonopoleEquations.CuspNeckDensities.RescaledChartDensityBounds
open scoped ContDiff Topology Real
open Set Metric Filter Complex
noncomputable section

namespace MonopoleEquations.AffineRealPartTraceSecondDeriv
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem isSmoothNear_traceSecondDeriv_affine_re [hL : Fact TraceSecondDerivRules] (p q : ℝ) (z : ℂ) :
    IsSmoothNear (fun y : ℂ => p + q * y.re) z ∧ traceSecondDeriv (fun y : ℂ => p + q * y.re) z = 0 ∧
    gradNormSq (fun y : ℂ => p + q * y.re) z = q ^ 2 := by
  have hF : ContDiff ℝ ∞ (fun s : ℝ => p + q * s) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hre : ContDiff ℝ ∞ (fun y : ℂ => y.re) := Complex.reCLM.contDiff
  have hs : IsSmoothNear (fun y : ℂ => y.re) z := Filter.Eventually.of_forall fun y => hre.contDiffAt
  have hsF : IsSmoothNear (fun s : ℝ => p + q * s) z.re := Filter.Eventually.of_forall fun y => hF.contDiffAt
  have hd : deriv (fun s : ℝ => p + q * s) = fun _ => q := by
    funext s
    have : HasDerivAt (fun s : ℝ => p + q * s) q s := by
      simpa using ((hasDerivAt_id s).const_mul q).const_add p
    exact this.deriv
  have e := hL.out.traceSecondDeriv_comp (u := fun y : ℂ => y.re) (F := fun s : ℝ => p + q * s) hs hsF
  have h1 : traceSecondDeriv (fun y : ℂ => p + q * y.re) z = deriv (fun s : ℝ => p + q * s) z.re * traceSecondDeriv (fun y : ℂ => y.re) z +
      deriv (deriv (fun s : ℝ => p + q * s)) z.re * gradNormSq (fun y : ℂ => y.re) z := e.1
  have h2 : gradNormSq (fun y : ℂ => p + q * y.re) z = deriv (fun s : ℝ => p + q * s) z.re ^ 2 * gradNormSq (fun y : ℂ => y.re) z := e.2
  have r := hL.out.traceSecondDeriv_re z
  refine ⟨Filter.Eventually.of_forall fun y => (hF.comp hre).contDiffAt, ?_, ?_⟩
  · rw [h1, r.1, r.2, hd]; simp
  · rw [h2, r.2, hd]; simp

theorem isSmoothNear_traceSecondDeriv_comp_affine_re [hL : Fact TraceSecondDerivRules] (F : ℝ → ℝ) (p q : ℝ) (z : ℂ) (h : IsSmoothNear F (p + q * z.re)) :
    IsSmoothNear (fun y : ℂ => F (p + q * y.re)) z ∧
    traceSecondDeriv (fun y : ℂ => F (p + q * y.re)) z = deriv (deriv F) (p + q * z.re) * q ^ 2 := by
  obtain ⟨hs, hl, hg⟩ := isSmoothNear_traceSecondDeriv_affine_re p q z
  have e := (hL.out.traceSecondDeriv_comp (u := fun y : ℂ => p + q * y.re) (F := F) hs h).1
  have hcd : ContDiff ℝ ∞ (fun y : ℂ => p + q * y.re) :=
    contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
  refine ⟨?_, ?_⟩
  · have h' : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F (p + q * y.re) := (hcd.continuous.tendsto z).eventually h
    exact h'.mono fun y hy => hy.comp y hcd.contDiffAt
  · rw [e, hl, hg]; ring

end MonopoleEquations.AffineRealPartTraceSecondDeriv

namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

def chartComplexCoord (G Gi : ℝ → ℝ) (q : ChartPointData) (x : ℝ × ℂ) : ℂ := (normalizedDepthOffset G Gi q x : ℂ) + (x.2.im : ℂ) * I

theorem exists_inv_le_traceSecondDeriv_rescaledChartDensity [Fact NeckRescaleProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] [Fact TraceSecondDerivRules]
    [Fact CarriesHolomorphicallySpec] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) (A : ℝ) : ∃ C > 0, ∀ i : AdmissibleChartPoint A, ‖i.1.pointCoord‖ < 1 →
    ∃ Ut : ℂ → ℝ, IsSmoothNear Ut (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) ∧
      (∀ᶠ y in 𝓝 i.1.pointCoord, rescaledChartDensity G Gi A i.1 (i.1.pointTime, y) = Ut (chartComplexCoord G Gi i.1 (i.1.pointTime, y))) ∧
      C⁻¹ ≤ Laplacian.laplacian Ut (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) := by
  have hp : ProfileFunctionProperties := Fact.out
  have hL : TraceSecondDerivRules := Fact.out
  have hCa : CarriesHolomorphicallySpec := Fact.out
  obtain ⟨c, hc, hr⟩ := exists_pos_mem_Icc_at_point hG
  obtain ⟨c', hc', hn⟩ := exists_pos_lower_bounds_rescaledDepth_point hG
  obtain ⟨C0, hC0, hb⟩ := exists_norm_le_of_hasUniformDerivBounds (hasUniformDerivBounds_rescaledDepth_div_chartRadius hG (A := A))
  refine ⟨max C0 1 ^ 2 / 4, by positivity, fun i _ => ?_⟩
  have hA : 1 ≤ A := i.2.1
  have hε : i.1.side ^ 2 = 1 := by rcases i.2.2.2.2.2.2.1 with h | h <;> simp [h]
  have hρ := chartRadius_pos i
  have hLp : 0 < modulusAtTime i.1 i.1.pointTime := by have := modulusAtTime_pointTime_bounds i; have := i.2.2.2.1; linarith
  have ht : 0 < inverseScale A i.1 i.1.pointTime := by unfold inverseScale; have := hLp; positivity
  have hN : 0 < rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord) := (hn i).2.2.2
  have key : ∀ y : ℂ, inverseScale A i.1 i.1.pointTime * (A + 2 * rescaledCentreDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) +
      2 * inverseScale A i.1 i.1.pointTime * i.1.side * chartRadius i.1 * (chartComplexCoord G Gi i.1 (i.1.pointTime, y)).re = scaledPosition G Gi A i.1 (i.1.pointTime, y) := by
    intro y
    have : (chartComplexCoord G Gi i.1 (i.1.pointTime, y)).re = normalizedDepthOffset G Gi i.1 (i.1.pointTime, y) := by simp [chartComplexCoord]
    rw [this]
    have hZ : normalizedDepthOffset G Gi i.1 (i.1.pointTime, y) * chartRadius i.1 = i.1.side * (rescaledDepth G Gi i.1 (i.1.pointTime, y) - rescaledCentreDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) := by
      simp only [normalizedDepthOffset]; rw [div_mul_cancel₀ _ hρ.ne']; rfl
    simp only [scaledPosition]
    linear_combination (2 * inverseScale A i.1 i.1.pointTime * i.1.side) * hZ +
      (2 * inverseScale A i.1 i.1.pointTime * (rescaledDepth G Gi i.1 (i.1.pointTime, y) - rescaledCentreDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord))) * hε
  obtain ⟨a, ha⟩ : ∃ a, a = inverseScale A i.1 i.1.pointTime * (A + 2 * rescaledCentreDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = 2 * inverseScale A i.1 i.1.pointTime * i.1.side * chartRadius i.1 := ⟨_, rfl⟩
  obtain ⟨K0, hK⟩ : ∃ K : ℝ, K = 2 * Real.log (inverseScale A i.1 i.1.pointTime * chartRadius i.1) + 2 * Real.log A -
      regularizedLogSincProfile (inverseScale A i.1 i.1.pointTime * A) - logSincProfile (1 - inverseScale A i.1 i.1.pointTime * A) := ⟨_, rfl⟩
  have key' : ∀ y : ℂ, a + b * (chartComplexCoord G Gi i.1 (i.1.pointTime, y)).re = scaledPosition G Gi A i.1 (i.1.pointTime, y) := by
    subst ha hb'; exact key
  have key2 : ∀ y : ℂ, (1 - a) + (-b) * (chartComplexCoord G Gi i.1 (i.1.pointTime, y)).re = 1 - scaledPosition G Gi A i.1 (i.1.pointTime, y) :=
    fun y => by rw [← key' y]; ring
  have hpos : 0 < inverseScale A i.1 i.1.pointTime * chartRadius i.1 := mul_pos ht hρ
  have hy' : ∀ y : ℂ, scaledPosition G Gi A i.1 (i.1.pointTime, y) =
      (inverseScale A i.1 i.1.pointTime * chartRadius i.1) * ((A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, y)) / chartRadius i.1) := fun y => by
    simp only [scaledPosition]; field_simp
  have hY0 : 0 < scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) := by
    simp only [scaledPosition]; have : 0 < A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord) := by linarith
    positivity
  have hY1 : scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) < 1 := by have := (hr i).2.1.2; linarith
  have hu := key' i.1.pointCoord
  have hv := key2 i.1.pointCoord
  have sk1 : IsSmoothNear logSincProfile (a + b * (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)).re) := by
    rw [hu]; exact hp.profile_isSmoothNear _ ⟨hY0, by linarith⟩
  have sk2 : IsSmoothNear logSincProfile ((1 - a) + (-b) * (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)).re) := by
    rw [hv]; exact hp.profile_isSmoothNear _ ⟨by linarith, by linarith⟩
  obtain ⟨s1, l1⟩ := MonopoleEquations.AffineRealPartTraceSecondDeriv.isSmoothNear_traceSecondDeriv_comp_affine_re logSincProfile a b _ sk1
  obtain ⟨s2, l2⟩ := MonopoleEquations.AffineRealPartTraceSecondDeriv.isSmoothNear_traceSecondDeriv_comp_affine_re logSincProfile (1 - a) (-b) _ sk2
  have s12 : IsSmoothNear (fun y : ℂ => logSincProfile (a + b * y.re) + logSincProfile ((1 - a) + (-b) * y.re))
      (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) := (s1.and s2).mono fun y h => h.1.add h.2
  have sK : IsSmoothNear (fun _ : ℂ => K0) (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) :=
    Filter.Eventually.of_forall fun _ => contDiffAt_const
  refine ⟨fun ζ => logSincProfile (a + b * ζ.re) + logSincProfile ((1 - a) + (-b) * ζ.re) + K0,
    (s12.and sK).mono fun y h => h.1.add h.2, ?_, ?_⟩
  · have hcont : ContinuousAt (fun y : ℂ => scaledPosition G Gi A i.1 (i.1.pointTime, y)) i.1.pointCoord := by
      have h0 := ((hasUniformDerivBounds_scaledPosition hG (A := A)).1 i (i.1.pointTime, i.1.pointCoord) rfl).self_of_nhds.continuousAt
      exact h0.comp (continuousAt_const.prodMk continuousAt_id)
    have hev : ∀ᶠ y in 𝓝 i.1.pointCoord, scaledPosition G Gi A i.1 (i.1.pointTime, y) ∈ Ioo (0 : ℝ) 1 :=
      hcont.eventually (isOpen_Ioo.mem_nhds ⟨hY0, hY1⟩)
    filter_upwards [hev] with y hy
    rw [key' y, key2 y, hp.profile_eq_neg_two_log_add _ hy, hK]
    have hq : 0 < (A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, y)) / chartRadius i.1 := by
      have := hy.1; rw [hy' y] at this; exact pos_of_mul_pos_right this hpos.le
    have hlog : Real.log (scaledPosition G Gi A i.1 (i.1.pointTime, y)) = Real.log (inverseScale A i.1 i.1.pointTime * chartRadius i.1) +
        Real.log ((A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, y)) / chartRadius i.1) := by
      rw [hy' y]; exact Real.log_mul hpos.ne' hq.ne'
    rw [hlog]; simp only [rescaledChartDensity]; ring
  · rw [hCa.traceIteratedFDeriv_eq_traceSecondDeriv]
    have e1 : traceSecondDeriv (fun y : ℂ => logSincProfile (a + b * y.re) + logSincProfile ((1 - a) + (-b) * y.re) + K0)
        (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) = traceSecondDeriv (fun y : ℂ => logSincProfile (a + b * y.re) + logSincProfile ((1 - a) + (-b) * y.re))
        (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) + traceSecondDeriv (fun _ : ℂ => K0) (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) :=
      (hL.traceSecondDeriv_add_sub s12 sK).1
    have e2 : traceSecondDeriv (fun y : ℂ => logSincProfile (a + b * y.re) + logSincProfile ((1 - a) + (-b) * y.re))
        (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) = traceSecondDeriv (fun y : ℂ => logSincProfile (a + b * y.re)) (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) +
        traceSecondDeriv (fun y : ℂ => logSincProfile ((1 - a) + (-b) * y.re)) (chartComplexCoord G Gi i.1 (i.1.pointTime, i.1.pointCoord)) :=
      (hL.traceSecondDeriv_add_sub s1 s2).1
    rw [e1, e2, l1, l2, hL.traceSecondDeriv_const, hu, hv]
    have hc1 := hp.inv_sq_le_deriv_deriv_profile _ ⟨hY0, hY1.le⟩
    have hc2 := hp.inv_sq_le_deriv_deriv_profile (1 - scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord)) ⟨by linarith, by linarith⟩
    have hc2' : 0 ≤ deriv (deriv logSincProfile) (1 - scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord)) := le_trans (by positivity) hc2
    have hR := hb i (i.1.pointTime, i.1.pointCoord) rfl
    simp only [Pi.one_apply, mul_one, Real.norm_eq_abs] at hR
    have hR0 : 0 < (A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) / chartRadius i.1 := by
      have := hY0; rw [hy' _] at this; exact pos_of_mul_pos_right this hpos.le
    have hRM : (A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) / chartRadius i.1 ≤ max C0 1 :=
      ((le_abs_self _).trans hR).trans (le_max_left _ _)
    have hb2 : b ^ 2 = 4 * (inverseScale A i.1 i.1.pointTime * chartRadius i.1) ^ 2 := by
      rw [hb']; linear_combination (4 * inverseScale A i.1 i.1.pointTime ^ 2 * chartRadius i.1 ^ 2) * hε
    have hbY : b ^ 2 * (scaledPosition G Gi A i.1 (i.1.pointTime, i.1.pointCoord) ^ 2)⁻¹ =
        4 / ((A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) / chartRadius i.1) ^ 2 := by
      rw [hb2, hy' _]; field_simp
    have hM : (max C0 1 ^ 2 / 4)⁻¹ ≤ 4 / ((A + 2 * rescaledDepth G Gi i.1 (i.1.pointTime, i.1.pointCoord)) / chartRadius i.1) ^ 2 := by
      rw [inv_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hR0.le hRM 2)
    have h3 := mul_le_mul_of_nonneg_left hc1 (sq_nonneg b)
    have h4 := mul_nonneg hc2' (sq_nonneg (-b))
    nlinarith

end MonopoleEquations.NeckCollarCharts
