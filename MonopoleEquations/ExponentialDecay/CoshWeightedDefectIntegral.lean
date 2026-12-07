import MonopoleEquations.ExponentialDecay.AnnularCutoff
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimate
open PlanarFieldEquations

theorem fieldEquations_currents_defect_eq_of_eventuallyEq (hS : SeedReferenceProperties) {c₁ c₂ : ℂ → FieldSpace} {z : ℂ} (h : c₁ =ᶠ[𝓝 z] c₂) (t₀ t' : ℝ) :
    fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c₁ z = fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c₂ z ∧ sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c₁ z = sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c₂ z ∧
    sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c₁ z = sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c₂ z ∧ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c₁ z = planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c₂ z := by
  have := hS.2.2.2.2.2.2 hyperbolicPlaneProductMetric hyperbolicPlaneProductMetric c₁ c₂ z (h.mono fun x hx => ⟨rfl, rfl, rfl, hx⟩)
  exact ⟨(this.1 _).1, (this.1 _).2.1, (this.1 _).2.2, this.2.1 t₀ t'⟩

theorem derivAlong_eq_zero_of_eq_zero_of_norm_gt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {a : ℝ}
    (hf : ∀ y : ℂ, a < ‖y‖ → f y = 0) {z : ℂ} (hz : a < ‖z‖) : derivAlongReal f z = 0 ∧ derivAlongImag f z = 0 := by
  have : f =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem ((isOpen_openExterior a).mem_nhds hz) fun y hy => hf y hy
  simp [derivAlongReal, derivAlongImag, this.fderiv_eq]

theorem hasCompactSupport_of_eq_zero_of_norm_gt {E : Type} [NormedAddCommGroup E] {f : ℂ → E} {a : ℝ}
    (hf : ∀ y : ℂ, a < ‖y‖ → f y = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) a) fun y hy => hf y (by simpa using hy)

theorem continuous_coshWeight : Continuous coshWeight := by
  show Continuous fun z : ℂ => Real.cosh z.re * Real.cosh z.im
  exact (Real.continuous_cosh.comp Complex.continuous_re).mul
    (Real.continuous_cosh.comp Complex.continuous_im)

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem continuous_derivAlongReal_and_derivAlongImag {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (derivAlongReal f) ∧ Continuous (derivAlongImag f) :=
  ⟨(hf.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const⟩

theorem derivAlong_sub {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => f y - g y) z = derivAlongReal f z - derivAlongReal g z ∧ derivAlongImag (fun y => f y - g y) z = derivAlongImag f z - derivAlongImag g z := by
  simp [derivAlongReal, derivAlongImag, fderiv_fun_sub hf hg]

theorem exists_setIntegral_defectDensity_mul_coshWeight_le (hP : PointwiseSumOfSquaresIdentity) (hQ : CutoffSeedEquationEstimate) (hS : SeedReferenceProperties) (hM : InterpolatedMetricFamilyProperties) (hD : DbarIntegralIdentities)
    {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ (R' R L : ℝ) (c : ℂ → FieldSpace),
    0 ≤ R' → R' < R → R + 1 ≤ L → ContDiffOn ℝ ∞ c (openExterior R') →
    (∀ z ∈ openExterior R', fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0) → (∀ z ∈ closedExterior R, ‖c z - hyperbolicProductSeed z‖ ≤ M) →
    IntegrableOn (fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) (closedExterior R) →
    IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) (closedExterior (R + 1) ∩ closedBall 0 L) ∧
    ∫ z in closedExterior (R + 1) ∩ closedBall 0 L, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z ≤
      K * ((∫ z in closedExterior R \ closedExterior (R + 1), ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) +
        ∫ z in closedExterior L, ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) := by
  obtain ⟨C0, hC0, hQd, hdfc, hcut⟩ := hQ t₀ t' h0 h1
  obtain ⟨B, hB0, hB⟩ := exists_abs_smoothTransitionDeriv_le
  have hs : ContDiff ℝ ∞ hyperbolicProductSeed := hS.1
  have hseed := hS.2.2.2.2.1
  obtain ⟨-, -, hsm, -, hvol, -⟩ := hM
  have hQ0 : equationWeightedNormSq (doubletCouplings t₀ t') 0 = 0 := le_antisymm (by simpa using (hQd 0).2) (hQd 0).1
  refine ⟨C0 * (C0 * (16 * B + |M|)) ^ 2, by positivity,
    fun R' R L c hR' hRR hL hc hsol hbound hint => ?_⟩
  have hR : 0 < R := by linarith
  have hu : ContDiff ℝ ∞ (seedCutoffInterpolation c R L) := contDiff_seedCutoffInterpolation hR' hRR hs hc
  have ht0 : 0 < t₀ := by linarith
  have ht1 : 0 < t' := by linarith
  obtain ⟨hXu, hYu, hFu, hIu⟩ := hP hyperbolicPlaneProductMetric Set.univ hsm t₀ t' (seedCutoffInterpolation c R L) ht0 ht1 hu.contDiffOn
  obtain ⟨hXs, hYs, -, hIs⟩ := hP hyperbolicPlaneProductMetric Set.univ hsm t₀ t' hyperbolicProductSeed ht0 ht1 hs.contDiffOn
  set D : ℂ → ℝ := fun y => sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) y - sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed y
  set E : ℂ → ℝ := fun y => sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) y - sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed y
  set F : ℂ → ℝ := fun y => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) y * coshWeight y
  have hDc : ContDiff ℝ ∞ D := (contDiffOn_univ.1 hXu).sub (contDiffOn_univ.1 hXs)
  have hEc : ContDiff ℝ ∞ E := (contDiffOn_univ.1 hYu).sub (contDiffOn_univ.1 hYs)
  have hfar : ∀ y : ℂ, L + 3 / 4 < ‖y‖ → seedCutoffInterpolation c R L =ᶠ[𝓝 y] hyperbolicProductSeed := fun y hy => seedCutoffInterpolation_eventuallyEq_seed (Or.inr hy)
  have hD0 : ∀ y : ℂ, L + 3 / 4 < ‖y‖ → D y = 0 := fun y hy => by
    simp only [D, (fieldEquations_currents_defect_eq_of_eventuallyEq hS (hfar y hy) t₀ t').2.1, sub_self]
  have hE0 : ∀ y : ℂ, L + 3 / 4 < ‖y‖ → E y = 0 := fun y hy => by
    simp only [E, (fieldEquations_currents_defect_eq_of_eventuallyEq hS (hfar y hy) t₀ t').2.2.1, sub_self]
  have hF0 : ∀ y : ℂ, L + 3 / 4 < ‖y‖ → F y = 0 := fun y hy => by
    simp only [F, (fieldEquations_currents_defect_eq_of_eventuallyEq hS (hfar y hy) t₀ t').2.2.2, (hseed t₀ t' y).2.1, zero_mul]
  have hFi : Integrable F :=
    ((contDiffOn_univ.1 hFu).continuous.mul continuous_coshWeight).integrable_of_hasCompactSupport (hasCompactSupport_of_eq_zero_of_norm_gt hF0)
  have hGi : Integrable fun y => derivAlongReal D y + derivAlongImag E y := by
    refine ((continuous_derivAlongReal_and_derivAlongImag hDc).1.add (continuous_derivAlongReal_and_derivAlongImag hEc).2).integrable_of_hasCompactSupport (hasCompactSupport_of_eq_zero_of_norm_gt (a := L + 3 / 4) ?_)
    intro y hy; show derivAlongReal D y + derivAlongImag E y = 0; rw [(derivAlong_eq_zero_of_eq_zero_of_norm_gt hD0 hy).1, (derivAlong_eq_zero_of_eq_zero_of_norm_gt hE0 hy).2, add_zero]
  have hG0 : ∫ y, (derivAlongReal D y + derivAlongImag E y) = 0 :=
    hD.1 D E (hDc.of_le (by simp)) (hEc.of_le (by simp)) (hasCompactSupport_of_eq_zero_of_norm_gt hD0) (hasCompactSupport_of_eq_zero_of_norm_gt hE0)
  have hid : ∀ z, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) * coshWeight z = F z + (derivAlongReal D z + derivAlongImag E z) := by
    intro z
    have hu1 := hIu z (Set.mem_univ z)
    have hs1 := hIs z (Set.mem_univ z)
    rw [(hvol z).2.1] at hu1 hs1
    rw [(hseed t₀ t' z).1, hQ0, (hseed t₀ t' z).2.1] at hs1
    have d1 : DifferentiableAt ℝ (sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L)) z :=
      ((contDiffOn_univ.1 hXu).differentiable (by simp)) z
    have d2 : DifferentiableAt ℝ (sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed) z := ((contDiffOn_univ.1 hXs).differentiable (by simp)) z
    have d3 : DifferentiableAt ℝ (sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L)) z :=
      ((contDiffOn_univ.1 hYu).differentiable (by simp)) z
    have d4 : DifferentiableAt ℝ (sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed) z := ((contDiffOn_univ.1 hYs).differentiable (by simp)) z
    have e1 := (derivAlong_sub d1 d2).1
    have e2 := (derivAlong_sub d3 d4).2
    simp only [D, E, F]
    rw [e1, e2]
    linarith
  have hQi : Integrable fun z => equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) * coshWeight z := by
    rw [funext hid]; exact hFi.add hGi
  have hQF : ∫ z, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) * coshWeight z = ∫ z, F z := by
    rw [funext hid, integral_add hFi hGi, hG0, add_zero]
  set g : ℂ → ℝ := fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z with hg
  set K := C0 * (C0 * (16 * B + |M|)) ^ 2 with hK
  set S1 := closedExterior R \ closedExterior (R + 1) with hS1d
  set S2 := closedExterior L with hS2d
  have hS1 : S1 ⊆ closedExterior R := Set.sdiff_subset
  have hS2 : S2 ⊆ closedExterior R := fun z hz => le_trans (by linarith) (show L ≤ ‖z‖ from hz)
  have mS1 : MeasurableSet S1 := (measurableSet_closedExterior R).diff (measurableSet_closedExterior (R + 1))
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (sq_nonneg _) (coshWeight_pos z).le
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ z, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) * coshWeight z ≤
      K * (S1.indicator g z + S2.indicator g z) := by
    intro z
    by_cases hz : z ∈ S1 ∪ S2
    · have hzR : R ≤ ‖z‖ := by
        rcases hz with hz | hz
        exacts [hS1 hz, hS2 hz]
      have hzE : z ∈ openExterior R' := show R' < ‖z‖ by linarith
      have hx : ‖c z - hyperbolicProductSeed z‖ ≤ M := hbound z hzR
      have hcd : DifferentiableAt ℝ c z :=
        (hc.contDiffAt ((isOpen_openExterior R').mem_nhds hzE)).differentiableAt (by simp)
      have hχd : DifferentiableAt ℝ (radialAnnularCutoff R L) z := ((contDiff_radialAnnularCutoff hR).differentiable (by simp)) z
      have h1 := hcut c (radialAnnularCutoff R L) z hcd hχd
      rw [hsol z hzE, smul_zero, sub_zero] at h1
      have hdd := abs_derivAlong_radialAnnularCutoff_le (L := L) hR hB0 hB z
      have hχ := annularBump_mem_Icc R L ‖z‖
      have hq : |radialAnnularCutoff R L z ^ 2 - radialAnnularCutoff R L z| ≤ 1 := by
        simp only [radialAnnularCutoff]; rw [abs_le]; constructor <;> nlinarith
      set x := ‖c z - hyperbolicProductSeed z‖ with hxd
      have hx0 : 0 ≤ x := norm_nonneg _
      have ha : (|derivAlongReal (radialAnnularCutoff R L) z| + |derivAlongImag (radialAnnularCutoff R L) z|) * x ≤ 16 * B * x :=
        mul_le_mul_of_nonneg_right hdd hx0
      have hb : |radialAnnularCutoff R L z ^ 2 - radialAnnularCutoff R L z| * x ^ 2 ≤ |M| * x := by
        have e1 : |radialAnnularCutoff R L z ^ 2 - radialAnnularCutoff R L z| * x ^ 2 ≤ 1 * x ^ 2 :=
          mul_le_mul_of_nonneg_right hq (sq_nonneg x)
        have e2 : x * x ≤ |M| * x := mul_le_mul_of_nonneg_right (hx.trans (le_abs_self M)) hx0
        nlinarith
      have h2 : ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z‖ ≤ C0 * (16 * B + |M|) * x := by
        refine le_trans h1 ?_
        calc C0 * ((|derivAlongReal (radialAnnularCutoff R L) z| + |derivAlongImag (radialAnnularCutoff R L) z|) * x + |radialAnnularCutoff R L z ^ 2 - radialAnnularCutoff R L z| * x ^ 2)
            ≤ C0 * (16 * B * x + |M| * x) := mul_le_mul_of_nonneg_left (by linarith) hC0.le
          _ = C0 * (16 * B + |M|) * x := by ring
      have h3 : equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) ≤ K * x ^ 2 := by
        refine (hQd _).2.trans ?_
        calc C0 * ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z‖ ^ 2 ≤ C0 * (C0 * (16 * B + |M|) * x) ^ 2 := by
              gcongr
          _ = K * x ^ 2 := by rw [hK]; ring
      have h4 : g z ≤ S1.indicator g z + S2.indicator g z := by
        rcases hz with hz | hz
        · rw [Set.indicator_of_mem hz]
          linarith [Set.indicator_nonneg (fun y _ => hg0 y) (s := S2) z]
        · rw [Set.indicator_of_mem hz (f := g)]
          linarith [Set.indicator_nonneg (fun y _ => hg0 y) (s := S1) z]
      calc _ ≤ K * x ^ 2 * coshWeight z := mul_le_mul_of_nonneg_right h3 (coshWeight_pos z).le
        _ = K * g z := by simp only [g, hxd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK0
    · have he : fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z = 0 := by
        simp only [Set.mem_union, S1, S2, closedExterior, Set.mem_diff, Set.mem_setOf_eq, not_or, not_and,
          not_le] at hz
        by_cases h : ‖z‖ < R
        · rw [(fieldEquations_currents_defect_eq_of_eventuallyEq hS (seedCutoffInterpolation_eventuallyEq_seed (Or.inl (by linarith))) t₀ t').1, (hseed t₀ t' z).1]
        · push_neg at h
          have h' : R + 1 ≤ ‖z‖ := not_lt.1 (hz.1 h)
          rw [(fieldEquations_currents_defect_eq_of_eventuallyEq hS (seedCutoffInterpolation_eventuallyEq_field (by linarith) (by linarith [hz.2])) t₀ t').1]
          exact hsol z (show R' < ‖z‖ by linarith)
      rw [he, hQ0, zero_mul]
      exact mul_nonneg hK0 (add_nonneg (Set.indicator_nonneg (fun y _ => hg0 y) z)
        (Set.indicator_nonneg (fun y _ => hg0 y) z))
  have hi1 := (hint.mono_set hS1).integrable_indicator mS1
  have hi2 := (hint.mono_set hS2).integrable_indicator (measurableSet_closedExterior L)
  have hbi : Integrable fun z => K * (S1.indicator g z + S2.indicator g z) := (hi1.add hi2).const_mul K
  have hup : ∫ z, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) * coshWeight z ≤
      K * ((∫ z in S1, g z) + ∫ z in S2, g z) := by
    refine (integral_mono hQi hbi hpt).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add hi1 hi2, integral_indicator mS1, integral_indicator (measurableSet_closedExterior L)]
  set A := closedExterior (R + 1) ∩ closedBall (0 : ℂ) L with hAd
  have mA : MeasurableSet A := (measurableSet_closedExterior _).inter measurableSet_closedBall
  have hEq : Set.EqOn F (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) A := by
    intro z hz
    have h1 : R + 1 ≤ ‖z‖ := hz.1
    have h2 : ‖z‖ ≤ L := by simpa using hz.2
    have hl := (fieldEquations_currents_defect_eq_of_eventuallyEq hS (seedCutoffInterpolation_eventuallyEq_field (c := c) (R := R) (L := L) (z := z) (by linarith) (by linarith)) t₀ t').2.2.2
    simp only [F, hl]
  refine ⟨(hFi.integrableOn).congr_fun hEq mA, ?_⟩
  rw [← setIntegral_congr_fun mA hEq]
  calc ∫ z in A, F z ≤ ∫ z, F z := setIntegral_le_integral hFi
        (Filter.Eventually.of_forall fun z => mul_nonneg (hdfc _ _ _) (coshWeight_pos z).le)
    _ = ∫ z, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (seedCutoffInterpolation c R L) z) * coshWeight z := hQF.symm
    _ ≤ _ := hup

end AnnularCutoffEstimate
end MonopoleEquations
