import MonopoleEquations.CuspNeckDensities.NeckDiscChartSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing


variable {P : LengthIndependentData} [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] {l l' X ε : ℝ} {ζ : ℂ}

theorem differentiableAt_angleShear (ε : ℝ) (y : ℂ) : DifferentiableAt ℝ (fun y : ℂ => (0 : ℂ) + (angleShear ε y : ℂ) * I) y := by
  have : (fun y : ℂ => (0 : ℂ) + (angleShear ε y : ℂ) * I) =
      fun y => (Complex.ofRealCLM (Complex.imCLM y)) * (-(ε : ℂ) * I) := by
    funext y; simp [angleShear]; ring
  rw [this]
  exact ((Complex.ofRealCLM.comp Complex.imCLM).differentiableAt).mul_const _

theorem unitVector_ne_zero {ζ : ℂ} (h : ζ ≠ 0) : unitVector ζ ≠ 0 :=
  div_ne_zero h (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

theorem carriesHolomorphicallyAt_neckDiscChart (hS : P.StandardHypotheses) (c : IsNeckCentre P l ζ X ε) (hl' : P.baseModulus ≤ l') (t : ℝ) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    CarriesHolomorphicallyAt ⟨holomorphicCoordAtModulus P l l' X ε, densityAtModulus P l l' X ε, fderiv ℝ fun y => (0 : ℂ) + angleShear ε y * I⟩
      ⟨P.twistedCoordinate l' 1, fun x => initialDensity P.constants l' t (P.twistedCoordinate l' 1 x), P.latticePhaseForm l'⟩ (neckDiscChart P l ε ζ) ξ := by
  have k := constant_bounds hS
  have e0 : 0 < ε := by linarith [(c.radius_bounds hS).1]
  have hl := c.baseModulus_le hS
  have hz : ∀ y ∈ ball (0 : ℂ) 1, IsNeckPoint P l' (radialNeckMap P.profile P.profileInv l l' ζ * exp (ε * holomorphicCoordAtModulus P l l' X ε y)) := fun y hy => by
    rw [← radialNeckRescale_mul_exp c e0.ne']; exact (c.isNeckPoint_mul_exp_of_mem_ball hS hy).radialNeckRescale hS hl hl'
  have hz2 : ∀ y ∈ ball (0 : ℂ) 1, ‖radialNeckMap P.profile P.profileInv l l' ζ * exp (ε * holomorphicCoordAtModulus P l l' X ε y)‖ < 1 := fun y hy => by
    linarith [(hz y hy).norm_le hS]
  refine ⟨twoArtanhHalfChart (radialNeckMap P.profile P.profileInv l l' ζ) ε, fun _ => 0, analyticAt_twoArtanhHalfChart (by linarith [hz2 ξ hξ]), ?_, analyticAt_const,
    isSmoothNear_neckDiscChart hS c hξ, ?_⟩
  · show deriv (twoArtanhHalfChart (radialNeckMap P.profile P.profileInv l l' ζ) ε) (holomorphicCoordAtModulus P l l' X ε ξ) ≠ 0
    rw [deriv_twoArtanhHalfChart (by linarith [hz2 ξ hξ])]
    exact mul_ne_zero (right_ne_zero_of_mul_eq_one (deriv_localCoordAtOne_exp_mul_deriv_twoArtanhHalf (hz2 ξ hξ).le))
      (mul_ne_zero (hz ξ hξ).1 (Complex.ofReal_ne_zero.mpr e0.ne'))
  · filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    have hW : P.twistedCoordinate l' 1 (neckDiscChart P l ε ζ y) = twoArtanhHalfChart (radialNeckMap P.profile P.profileInv l l' ζ) ε (holomorphicCoordAtModulus P l l' X ε y) := by
      rw [neckDiscChart, twistedCoordinate_surfacePoint hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hy) hl', radialNeckRescale_mul_exp c e0.ne']; rfl
    refine ⟨hW, ?_, ?_⟩
    · show initialDensity P.constants l' t (P.twistedCoordinate l' 1 (neckDiscChart P l ε ζ y)) + 2 * logNorm (deriv (twoArtanhHalfChart (radialNeckMap P.profile P.profileInv l l' ζ) ε) (holomorphicCoordAtModulus P l l' X ε y))
        = densityAtModulus P l l' X ε y
      rw [hW, deriv_twoArtanhHalfChart (by linarith [hz2 y hy]), twoArtanhHalfChart, initialDensity_twoArtanhHalf_of_isNeckPoint hS hl' (hz y hy) e0 t, densityAtModulus, densityOfHolomorphicCoord]
      have r := radialNeckRescale_ne_zero_and_logNorm hS.isAdmissible.isNeckCoordinate (show 0 < l by linarith) (show 0 < l' by linarith) c.coord_ne_zero
      have : -logNorm (radialNeckMap P.profile P.profileInv l l' ζ * exp (ε * holomorphicCoordAtModulus P l l' X ε y)) =
          lineNeckRescale P.profile P.profileInv (2 * l) (2 * l') X - ε * (holomorphicCoordAtModulus P l l' X ε y).re := by
        rw [logNorm_mul_exp r.1, neg_add, r.2.1, ← c.depth_eq_neg_logNorm]; simp; ring
      rw [this]
    · show (P.latticePhaseForm l' (neckDiscChart P l ε ζ y)).comp (fderiv ℝ (neckDiscChart P l ε ζ) y) =
        fderiv ℝ (fun y => (0 : ℂ) + angleShear ε y * I) y + fderiv ℝ ((fun _ => (0 : ℂ)) ∘ holomorphicCoordAtModulus P l l' X ε) y
      have a := hS.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalNeg l' 0 0 (by linarith) (neckDiscChart P l ε ζ y) (surfacePoint_mem_offPunctures hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hy))
        (by rw [latticePoint_zero_zero, sub_zero]; exact norm_surfacePoint_lt hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hy))
      have hconst : fderiv ℝ ((fun _ => (0 : ℂ)) ∘ holomorphicCoordAtModulus P l l' X ε) y = 0 := by
        rw [show ((fun _ => (0 : ℂ)) ∘ holomorphicCoordAtModulus P l l' X ε) = fun _ => (0 : ℂ) from rfl]; simp
      rw [a.2.2, hconst, add_zero]
      simp only [Int.cast_zero, zero_smul, sub_zero]
      refine logDerivative_comp_fderiv_of_eq_mul_exp (c := -conj (unitVector ζ)) (neg_ne_zero.mpr ((map_ne_zero _).mpr (unitVector_ne_zero c.coord_ne_zero)))
        (a.1.self_of_nhds.differentiableAt (by simp)) ((contDiffAt_neckDiscChart hS c hy).differentiableAt (by simp))
        (differentiableAt_angleShear ε y) ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      show P.fibreFactorHorizontalNeg 0 0 (neckDiscChart P l ε ζ y') = _
      rw [neckDiscChart, fibreFactorHorizontalNeg_surfacePoint hS hl (c.isNeckPoint_mul_exp_of_mem_ball hS hy'), unitVector_mul_exp, map_mul, ← Complex.exp_conj]
      simp [angleShear]

theorem fibreData_baseBound_eq (hS : P.StandardHypotheses) {σ : ℝ} (hσ : σ ≤ -2) (t : ℝ) : P.fibreData t σ P.baseBound =
    ⟨P.twistedCoordinate (P.rampedModulus σ) 1, fun x => initialDensity P.constants (P.rampedModulus σ) t (P.twistedCoordinate (P.rampedModulus σ) 1 x), P.latticePhaseForm (P.rampedModulus σ)⟩ := by
  have s1 : smoothStep (σ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have s0 : smoothStep σ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [LengthIndependentData.fibreData]
  congr 1
  · funext x; exact (hS.coordinateFamilySpec.complexCoordinate_eq_of_small_time σ P.baseBound (by linarith) x).1 (by linarith)
  · funext x; simp [LengthIndependentData.density, s1]
  · funext x; simp [LengthIndependentData.phaseForm, s0]

theorem modulusOfTime_eq_rampedModulus (hS : P.StandardHypotheses) {σ τ₀ : ℝ} (hσ : σ ≤ -2) (hτ : τ₀ ≤ -2) : modulusOfTime (P.rampedModulus τ₀) τ₀ σ = P.rampedModulus σ := by
  rw [modulusOfTime, ((hS.coordinateFamilySpec.contDiff_rampedModulus.2 σ).2.2.1 hσ), ((hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ₀).2.2.1 hτ), mul_assoc, ← Real.exp_add]
  congr 2; ring

end MonopoleEquations.LongNeckCharts
