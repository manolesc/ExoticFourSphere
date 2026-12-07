import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AdmissiblePerturbationLinearCombination
open PlanarFieldEquations

def conjugateLinearMap (k : SpinGaugeMonoid 2 2) : BoundedPolynomialMap →ₗ[ℝ] BoundedPolynomialMap where
  toFun e := e.conjugate k
  map_add' a b := by funext d; ext v; simp [BoundedPolynomialMap.conjugate]
  map_smul' c a := by funext d; ext v; simp [BoundedPolynomialMap.conjugate]

theorem conjugate_sum_smul {N : ℕ} (k : SpinGaugeMonoid 2 2) (l : RealCoordinateSpace N) (f : Fin N → BoundedPolynomialMap) :
    (∑ j, l j • f j).conjugate k = ∑ j, l j • (f j).conjugate k := by
  change conjugateLinearMap k _ = _
  rw [map_sum]; simp only [map_smul]; rfl

theorem admissiblePerturbation_linearCombination {R₁ R₂ α : ℝ} {N : ℕ} (e : Fin N → ℂ → BoundedPolynomialMap) (l : RealCoordinateSpace N)
    (h : ∀ j, AdmissiblePerturbation R₁ R₂ α (e j)) : AdmissiblePerturbation R₁ R₂ α (linearCombination l e) where
  contDiff := by
    show ContDiff ℝ ∞ (fun z => ∑ j, l j • e j z)
    exact ContDiff.sum fun j _ => (h j).contDiff.const_smul (l j)
  eq_zero_of_norm_le_or_ge z hz := by simp [linearCombination, (h _).eq_zero_of_norm_le_or_ge z hz]
  isEquivariant z g hg := by
    simp only [linearCombination]; rw [conjugate_sum_smul]; congr 1; funext j; rw [(h j).isEquivariant z g hg]
  eq_conj_rotation z := by
    simp only [linearCombination]; rw [conjugate_sum_smul]; congr 1; funext j; rw [← (h j).eq_conj_rotation z]

theorem eval_zero_eq_zero (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by simp [BoundedPolynomialMap.eval]

theorem setIntegral_le_mul_volume_closedBall {f : ℂ → ℝ} {B R : ℝ} (h0 : ∀ z, 0 ≤ f z) (hB : 0 ≤ B)
    (h1 : ∀ z, f z ≤ (closedBall (0 : ℂ) R).indicator (fun _ => B) z) :
    ∫ z in puncturedPlane, f z ≤ B * volume.real (closedBall (0 : ℂ) R) := by
  have hfin : volume (closedBall (0 : ℂ) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hint : Integrable ((closedBall (0 : ℂ) R).indicator (fun _ => B)) (volume.restrict puncturedPlane) := by
    refine Integrable.restrict ?_
    exact (integrableOn_const hfin).integrable_indicator measurableSet_closedBall
  calc ∫ z in puncturedPlane, f z ≤ ∫ z in puncturedPlane, (closedBall (0 : ℂ) R).indicator (fun _ => B) z :=
        integral_mono_of_nonneg (ae_of_all _ h0) hint (ae_of_all _ h1)
    _ = (volume.restrict puncturedPlane).real (closedBall (0 : ℂ) R) • B :=
        integral_indicator_const B measurableSet_closedBall
    _ ≤ B * volume.real (closedBall (0 : ℂ) R) := by
        rw [smul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact ENNReal.toReal_mono hfin (Measure.restrict_apply_le _ _)
end AdmissiblePerturbationLinearCombination
open PlanarFieldEquations AdmissiblePerturbationLinearCombination

theorem defectIntegralUniformBound_of_defectInequality [hD : Fact DefectInequality] [hX : Fact ExcessDensityBounds] [hS : Fact PerturbationCombinationSmallness] [hQ : Fact CutoffSeedEquationEstimate]
    [hM : Fact InterpolatedMetricFamilyProperties] : DefectIntegralUniformBound := by
  intro t₀ t' h₀ h'
  obtain ⟨E, hE⟩ := hX.out.2
  obtain ⟨Cq, hCq, hQd, -, -⟩ := hQ.out t₀ t' h₀ h'
  refine ⟨E + 1, fun R₁ hR₁ R₂ N e he => ?_⟩
  obtain ⟨hs, -, hev⟩ := hS.out R₁ R₂ (-Real.pi) N e he
  obtain ⟨C₂, hC₂⟩ := hev 2
  set A := volume.real (closedBall (0 : ℂ) R₂) with hA
  have hA0 : 0 ≤ A := measureReal_nonneg
  set K := Real.cosh R₂ ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  set X := Cq * C₂ ^ 2 * K * A with hXd
  have hX0 : 0 ≤ X := by positivity
  set b := 1 / (X + 1) with hb
  have hbpos : 0 < b := by positivity
  have hbD : b * (X + 1) = 1 := by rw [hb]; field_simp
  obtain ⟨ε, hε, hsm⟩ := hs b hbpos 0
  refine ⟨ε, hε, fun τ y l c hg hl hN => ?_⟩
  obtain ⟨hi, hle⟩ := hD.out t₀ t' h₀ h' R₁ R₂ (linearCombination l e) hR₁ (admissiblePerturbation_linearCombination e l he) τ y c hg hN.1
  refine ⟨hi, hle.trans ?_⟩
  have hEx := (hE τ hg.mem_unitInterval).2.1
  obtain ⟨-, -, -, -, -, hτ, -⟩ := hM.out
  obtain ⟨-, -, -, -, hz⟩ := hτ τ hg.mem_unitInterval
  have hvol0 : ∀ z, 0 ≤ (warpedMetric τ).volumeDensity z := fun z => by
    obtain ⟨-, -, -, -, hP, hQ', -⟩ := hz z
    have : 0 ≤ (warpedMetric τ).fiberWarpProduct z := mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg (Real.exp_pos _).le this
  set B := Cq * (C₂ ^ 2 * b ^ 2) * K with hBd
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ z, equationWeightedNormSq (doubletCouplings t₀ t') ((linearCombination l e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z ≤
      (closedBall (0 : ℂ) R₂).indicator (fun _ => B) z := by
    intro z
    by_cases hc : ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖
    · have h0 : linearCombination l e z = 0 := (admissiblePerturbation_linearCombination e l he).eq_zero_of_norm_le_or_ge z hc
      have hq : equationWeightedNormSq (doubletCouplings t₀ t') ((linearCombination l e z).eval (spinorField c z)) = 0 := by
        rw [h0, eval_zero_eq_zero]
        exact le_antisymm (by simpa using (hQd 0).2) (hQd 0).1
      rw [hq, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => hB0) z
    · rw [not_or, not_le, not_le] at hc
      obtain ⟨hc1, hc2⟩ := hc
      have hmem : z ∈ closedBall (0 : ℂ) R₂ := by
        simpa [mem_closedBall, dist_zero_right] using hc2.le
      rw [Set.indicator_of_mem hmem]
      have hn : ‖(linearCombination l e z).eval (spinorField c z)‖ ≤ |C₂| * b := by
        have h1 := hC₂ (linearCombination l e z) (spinorField c z) (hN.2 z hc1.le)
        have h2 : ‖linearCombination l e z‖ ≤ b := by
          simpa using hsm l hl 0 le_rfl z (Set.mem_univ z)
        calc _ ≤ C₂ * ‖linearCombination l e z‖ := h1
          _ ≤ |C₂| * ‖linearCombination l e z‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
          _ ≤ |C₂| * b := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hq : equationWeightedNormSq (doubletCouplings t₀ t') ((linearCombination l e z).eval (spinorField c z)) ≤ Cq * (C₂ ^ 2 * b ^ 2) := by
        refine (hQd _).2.trans (mul_le_mul_of_nonneg_left ?_ hCq.le)
        calc _ ≤ (|C₂| * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
          _ = C₂ ^ 2 * b ^ 2 := by rw [mul_pow, sq_abs]
      have h1z : 1 ≤ ‖z‖ := by linarith
      obtain ⟨hσ, hP, hQ'⟩ := (hz z).1 h1z
      have hv : (warpedMetric τ).volumeDensity z ≤ K := by
        have hr : Real.cosh z.re ≤ Real.cosh R₂ := by
          rw [Real.cosh_le_cosh]
          exact (Complex.abs_re_le_norm z).trans (hc2.le.trans (le_abs_self _))
        have hi' : Real.cosh z.im ≤ Real.cosh R₂ := by
          rw [Real.cosh_le_cosh]
          exact (Complex.abs_im_le_norm z).trans (hc2.le.trans (le_abs_self _))
        have : (warpedMetric τ).volumeDensity z = Real.cosh z.re * Real.cosh z.im := by
          simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, hσ, hP, hQ']; simp
        rw [this, hK, sq]
        exact mul_le_mul hr hi' (Real.cosh_pos _).le (Real.cosh_pos _).le
      calc _ ≤ Cq * (C₂ ^ 2 * b ^ 2) * (warpedMetric τ).volumeDensity z :=
            mul_le_mul_of_nonneg_right hq (hvol0 z)
        _ ≤ B := mul_le_mul_of_nonneg_left hv (by positivity)
  have hI := setIntegral_le_mul_volume_closedBall (fun z => mul_nonneg (hQd _).1 (hvol0 z)) hB0 hpt
  have hBA : B * A ≤ 1 := by
    have h1 : B * A = X * b ^ 2 := by rw [hBd, hXd]; ring
    have hb1 : b * X + b = 1 := by linarith
    have hbX : 0 ≤ b * X := by positivity
    rw [h1]
    have : X * b ^ 2 = b * (b * X) := by ring
    rw [this]
    nlinarith
  linarith

instance instFactDefectIntegralUniformBound
    [Fact DefectInequality] [Fact ExcessDensityBounds] [Fact PerturbationCombinationSmallness] [Fact CutoffSeedEquationEstimate] [Fact InterpolatedMetricFamilyProperties] : Fact DefectIntegralUniformBound :=
  ⟨defectIntegralUniformBound_of_defectInequality⟩
end MonopoleEquations
