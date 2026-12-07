import MonopoleEquations.CuspNeckDensities.NeighbourDepthExp
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

def logBasePotential (c : ConstantChoice) (σ : ℝ) (x : ℂ) : ℝ := c.basePotential σ .horizontalDeck (exp x) + 2 * x.re

theorem isSmoothNear_two_mul_re (x : ℂ) : IsSmoothNear (fun y : ℂ => 2 * y.re) x :=
  isSmoothNear_of_contDiff (contDiff_const.mul Complex.reCLM.contDiff) x

theorem isSmoothNear_basePotential_scaleOfModulus [Fact PunctureEstimatesHold] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) :
    IsSmoothNear (fun y => P.constants.basePotential (scaleOfModulus P.constants P.baseModulus) .horizontalDeck (exp y)) x := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have h1 : IsSmoothNear (fun q : ℝ × ℝ × ℂ => initialDensity P.constants q.1 q.2.1 q.2.2) (P.baseModulus, 0, x) :=
    isSmoothNear_of_contDiffOn hS.initialDensityProperties.isOpen_initialDensity_domain hS.initialDensityProperties.contDiffOn_initialDensity ⟨by show P.baseModulus / 2 < P.baseModulus; linarith, mem_offPunctures_of_mem_openCothBoundRegion hS hx le_rfl, by simp⟩
  have h2 : IsSmoothNear (fun y : ℂ => initialDensity P.constants P.baseModulus 0 y) x :=
    isSmoothNear_comp (g := fun q : ℝ × ℝ × ℂ => initialDensity P.constants q.1 q.2.1 q.2.2) (f := fun y : ℂ => (P.baseModulus, (0 : ℝ), y)) h1
      (isSmoothNear_of_contDiff (by fun_prop) x)
  refine isSmoothNear_congr (isSmoothNear_sub h2 (isSmoothNear_two_mul_re x)) ?_
  filter_upwards [(isOpen_openCothBoundRegion P.thickRadius).mem_nhds hx] with y hy
  rw [initialDensity_eq_of_mem_openCothBoundRegion hS hy le_rfl]; ring

theorem isSmoothNear_selfInteractionTerm_farInteractionTerm [Fact ProfileFunctionProperties] {A σ b M : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hM : b ≤ M) (h : |σ| * (A + M) < 1) :
    IsSmoothNear (fun z : ℝ × ℝ => selfInteractionTerm A z.1 z.2) (σ, b) ∧ IsSmoothNear (fun z : ℝ × ℝ => farInteractionTerm A z.1 z.2) (σ, b) := by
  have h0 := abs_nonneg σ
  apply (Fact.out : ProfileFunctionProperties).isSmoothNear_jointly A hA (σ, b)
  · show 0 < A + b; linarith
  · show |σ * A| < 1
    rw [abs_mul, abs_of_pos hA]; nlinarith
  · show |σ * (A + b)| < 1
    rw [abs_mul, abs_of_pos (by linarith : 0 < A + b)]; nlinarith

theorem scaleOfModulus_pos_and_abs_mul_lt_half (hS : P.StandardHypotheses) : 0 < scaleOfModulus P.constants P.baseModulus ∧ |scaleOfModulus P.constants P.baseModulus| * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) < 1 / 2 := by
  obtain ⟨-, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have hp : 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset := by linarith
  have h1 : 0 < scaleOfModulus P.constants P.baseModulus := inv_pos.2 hp
  refine ⟨h1, ?_⟩
  rw [abs_of_pos h1]
  unfold scaleOfModulus
  rw [inv_mul_lt_iff₀ hp]; linarith

theorem isSmoothNear_logBasePotential_uncurry [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {σ : ℝ}
    (hσ : |σ| * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) < 1) : IsSmoothNear (fun q : ℝ × ℂ => logBasePotential P.constants q.1 q.2) (σ, x) := by
  obtain ⟨n1, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have e : (fun q : ℝ × ℂ => logBasePotential P.constants q.1 q.2) = fun q => (P.constants.basePotential (scaleOfModulus P.constants P.baseModulus) .horizontalDeck (exp q.2) +
      ∑ j, (selfInteractionTerm P.constants.lengthOffset q.1 (neighbourDepthExp P.constants j q.2) - selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants P.baseModulus) (neighbourDepthExp P.constants j q.2) +
        (farInteractionTerm P.constants.lengthOffset q.1 (neighbourDepthExp P.constants j q.2) - farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants P.baseModulus) (neighbourDepthExp P.constants j q.2)))) + 2 * q.2.re := by
    ext q; unfold logBasePotential; rw [basePotential_exp_eq_add_sum_sub P.constants q.1 (scaleOfModulus P.constants P.baseModulus) q.2]
  rw [e]
  have hsnd : IsSmoothNear (fun q : ℝ × ℂ => q.2) (σ, x) := isSmoothNear_of_contDiff contDiff_snd _
  have hfst : IsSmoothNear (fun q : ℝ × ℂ => q.1) (σ, x) := isSmoothNear_of_contDiff contDiff_fst _
  have hT : IsSmoothNear (fun _ : ℝ × ℂ => scaleOfModulus P.constants P.baseModulus) (σ, x) := isSmoothNear_of_contDiff contDiff_const _
  have hlb : ∀ j, IsSmoothNear (fun q : ℝ × ℂ => neighbourDepthExp P.constants j q.2) (σ, x) := fun j =>
    isSmoothNear_comp (g := neighbourDepthExp P.constants j) (f := fun q : ℝ × ℂ => q.2) (isSmoothNear_neighbourDepthExp P.constants (by linarith) hx j) hsnd
  have hj : ∀ j, IsSmoothNear (fun q : ℝ × ℂ => selfInteractionTerm P.constants.lengthOffset q.1 (neighbourDepthExp P.constants j q.2) - selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants P.baseModulus) (neighbourDepthExp P.constants j q.2) +
        (farInteractionTerm P.constants.lengthOffset q.1 (neighbourDepthExp P.constants j q.2) - farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants P.baseModulus) (neighbourDepthExp P.constants j q.2))) (σ, x) := by
    intro j
    obtain ⟨b0, b1⟩ := neighbourDepthExp_nonneg_and_le P.constants (by linarith) n6 hx j
    obtain ⟨g1, f1⟩ := isSmoothNear_selfInteractionTerm_farInteractionTerm (A := P.constants.lengthOffset) (by linarith) b0 b1 hσ
    obtain ⟨g2, f2⟩ := isSmoothNear_selfInteractionTerm_farInteractionTerm (A := P.constants.lengthOffset) (σ := scaleOfModulus P.constants P.baseModulus) (by linarith) b0 b1 (by linarith [(scaleOfModulus_pos_and_abs_mul_lt_half hS).2])
    exact isSmoothNear_add
      (isSmoothNear_sub (isSmoothNear_comp (g := fun z : ℝ × ℝ => selfInteractionTerm P.constants.lengthOffset z.1 z.2) (f := fun q : ℝ × ℂ => (q.1, neighbourDepthExp P.constants j q.2)) g1
          (isSmoothNear_prodMk hfst (hlb j)))
        (isSmoothNear_comp (g := fun z : ℝ × ℝ => selfInteractionTerm P.constants.lengthOffset z.1 z.2) (f := fun q : ℝ × ℂ => (scaleOfModulus P.constants P.baseModulus, neighbourDepthExp P.constants j q.2)) g2
          (isSmoothNear_prodMk hT (hlb j))))
      (isSmoothNear_sub (isSmoothNear_comp (g := fun z : ℝ × ℝ => farInteractionTerm P.constants.lengthOffset z.1 z.2) (f := fun q : ℝ × ℂ => (q.1, neighbourDepthExp P.constants j q.2)) f1
          (isSmoothNear_prodMk hfst (hlb j)))
        (isSmoothNear_comp (g := fun z : ℝ × ℝ => farInteractionTerm P.constants.lengthOffset z.1 z.2) (f := fun q : ℝ × ℂ => (scaleOfModulus P.constants P.baseModulus, neighbourDepthExp P.constants j q.2)) f2
          (isSmoothNear_prodMk hT (hlb j))))
  simp only [Fin.sum_univ_three]
  exact isSmoothNear_add (isSmoothNear_add (isSmoothNear_comp (g := fun y => P.constants.basePotential (scaleOfModulus P.constants P.baseModulus) .horizontalDeck (exp y)) (f := fun q : ℝ × ℂ => q.2)
    (isSmoothNear_basePotential_scaleOfModulus hS hx) hsnd) (isSmoothNear_add (isSmoothNear_add (hj 0) (hj 1)) (hj 2)))
    (isSmoothNear_comp (g := fun y : ℂ => 2 * y.re) (f := fun q : ℝ × ℂ => q.2) (isSmoothNear_two_mul_re x) hsnd)

theorem isSmoothNear_logBasePotential [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {σ : ℝ}
    (hσ : |σ| * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) < 1) : IsSmoothNear (logBasePotential P.constants σ) x :=
  isSmoothNear_comp (g := fun q : ℝ × ℂ => logBasePotential P.constants q.1 q.2) (f := fun y : ℂ => (σ, y)) (isSmoothNear_logBasePotential_uncurry hS hx hσ)
    (isSmoothNear_of_contDiff (by fun_prop) x)

theorem traceSecondDeriv_logBasePotential_zero_pos [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses)
    (hB : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => P.constants.basePotential 0 .horizontalDeck w) w)
    {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) : 0 < traceSecondDeriv (logBasePotential P.constants 0) x := by
  have hL := (Fact.out : TraceSecondDerivRules)
  have s0 : IsSmoothNear (logBasePotential P.constants 0) x := isSmoothNear_logBasePotential hS hx (by simp)
  have s1 : IsSmoothNear (fun y => P.constants.basePotential 0 .horizontalDeck (exp y)) x := by
    refine isSmoothNear_congr (isSmoothNear_sub s0 (isSmoothNear_two_mul_re x)) (Eventually.of_forall fun y => ?_)
    simp [logBasePotential]
  have hb := hB (exp x) (exp_ne_zero x) (exp_ne_one_of_mem_openCothBoundRegion hx)
  rw [(Fact.out : CarriesHolomorphicallySpec).traceIteratedFDeriv_eq_traceSecondDeriv] at hb
  set Lg : ℂ → ℂ := fun w => x + Complex.log (w / exp x) with hLg
  have hLx : Lg (exp x) = x := by simp [hLg]
  have an : AnalyticAt ℂ Lg (exp x) := by
    apply analyticAt_const.add
    apply AnalyticAt.clog (analyticAt_id.div analyticAt_const (exp_ne_zero x))
    simp
  have h1 := (hL.traceSecondDeriv_comp_analyticAt (u := fun y => P.constants.basePotential 0 .horizontalDeck (exp y)) an (by rw [hLx]; exact s1)).1
  have e : (fun w : ℂ => P.constants.basePotential 0 .horizontalDeck w) =ᶠ[𝓝 (exp x)] fun y => P.constants.basePotential 0 .horizontalDeck (exp (Lg y)) := by
    filter_upwards [isOpen_ne.mem_nhds (exp_ne_zero x)] with y hy
    have : exp (Lg y) = y := by
      rw [hLg]
      simp only
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero hy (exp_ne_zero x))]
      field_simp
    rw [this]
  rw [(hL.traceSecondDeriv_congr_of_eventuallyEq e).1, h1, hLx] at hb
  have h2 : 0 < traceSecondDeriv (fun y => P.constants.basePotential 0 .horizontalDeck (exp y)) x := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖deriv Lg (exp x)‖) (not_lt.1 hn)
    linarith
  have h3 := (hL.traceSecondDeriv_add_sub s1 (isSmoothNear_two_mul_re x)).1
  have h4 := hL.traceSecondDeriv_const_mul (u := fun y : ℂ => y.re) (z := x) 2 (isSmoothNear_of_contDiff Complex.reCLM.contDiff x)
  rw [(hL.traceSecondDeriv_re x).1] at h4
  show 0 < traceSecondDeriv (fun y => P.constants.basePotential 0 .horizontalDeck (exp y) + 2 * y.re) x
  rw [h3, h4]; linarith

theorem traceSecondDeriv_logBasePotential_pos [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses)
    (hB : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => P.constants.basePotential 0 .horizontalDeck w) w)
    {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ scaleOfModulus P.constants P.baseModulus) : 0 < traceSecondDeriv (logBasePotential P.constants σ) x := by
  rcases h0.eq_or_lt with rfl | h0
  · exact traceSecondDeriv_logBasePotential_zero_pos hS hB hx
  obtain ⟨-, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  set l : ℝ := (2 * σ)⁻¹ - P.constants.lengthOffset with hl
  have e1 : scaleOfModulus P.constants l = σ := by
    unfold scaleOfModulus; rw [hl]; field_simp; ring
  have hll : P.baseModulus ≤ l := by
    have hp : 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset := by linarith
    have : 2 * P.baseModulus + 2 * P.constants.lengthOffset ≤ σ⁻¹ := by
      rw [le_inv_comm₀ hp h0]; exact h1
    rw [hl, mul_inv]; linarith
  have hp := hS.traceSecondDerivInitialDensity_pos 0 l ⟨le_rfl, (scaleOfModulus_pos_and_abs_mul_lt_half hS).1.le⟩ hll x (mem_offPunctures_of_mem_openCothBoundRegion hS hx hll) (by simp)
  have e : initialDensity P.constants l 0 =ᶠ[𝓝 x] logBasePotential P.constants σ := by
    filter_upwards [(isOpen_openCothBoundRegion P.thickRadius).mem_nhds hx] with y hy
    rw [initialDensity_eq_of_mem_openCothBoundRegion hS hy hll, e1]; rfl
  rwa [((Fact.out : TraceSecondDerivRules).traceSecondDeriv_congr_of_eventuallyEq e).1] at hp

end MonopoleEquations.ThickCothRegionCharts
