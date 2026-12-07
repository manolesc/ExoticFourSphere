import MonopoleEquations.CuspNeckDensities.ThickScaleParametrization
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem contDiff_deriv_and_nonneg_of_isSmoothPositivePart {ρ : ℝ → ℝ} (hρ : IsSmoothPositivePart ρ) : ContDiff ℝ ∞ (deriv ρ) ∧
    HasCompactSupport (deriv (deriv ρ)) ∧ ∀ s, 0 ≤ ρ s := by
  have hd : Differentiable ℝ ρ := hρ.contDiff.differentiable (by simp)
  have h1 : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ.contDiff).2
  refine ⟨h1, ?_, ?_⟩
  · apply HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · have : deriv ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show x < -1 by linarith)] with y hy
        have : ρ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (show y < -1 from hy)] with z hz
          exact hρ.eq_zero_of_le_neg_one z (le_of_lt hz)
        rw [this.deriv_eq]; simp
      rw [this.deriv_eq]; simp
    · have : deriv ρ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with y hy
        have : ρ =ᶠ[𝓝 y] fun z => z := by
          filter_upwards [Ioi_mem_nhds (show 1 < y from hy)] with z hz
          exact hρ.eq_self_of_one_le z (le_of_lt hz)
        rw [this.deriv_eq]; simp
      rw [this.deriv_eq]; simp
  · have hm : Monotone ρ := monotone_of_deriv_nonneg hd (fun s => (hρ.deriv_nonneg_and_le_one s).1)
    intro s
    rcases le_or_gt s (-1) with h | h
    · rw [hρ.eq_zero_of_le_neg_one s h]
    · have := hm (le_of_lt h)
      rw [hρ.eq_zero_of_le_neg_one (-1) le_rfl] at this
      exact this

def negMulOfRealCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).comp (-Complex.ofRealCLM)

theorem negMulOfRealCLM_eq_toSpanSingleton (a : ℝ) : negMulOfRealCLM a = ContinuousLinearMap.toSpanSingleton ℝ (-(a : ℂ)) := by
  apply ContinuousLinearMap.ext_ring
  simp [negMulOfRealCLM]

theorem hasUniformDerivBounds_congr_weight {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds k S w g) (e : w = w') : HasUniformDerivBounds k S w' g := by
  subst e; exact h

theorem contDiff_scaleAtTime_and_iteratedFDeriv_bounded (P : LengthIndependentData) (hok : P.IsAdmissible) (hw : P.CoordinateFamilySpec) (hA : UniformDerivBoundsClosedUnderAlgebra) (hC : UniformDerivBoundsClosedUnderComp) (hF : UniformDerivBoundsSpecialFunctions) :
    ContDiff ℝ ∞ (scaleAtTime P) ∧ ∃ K : ℝ, ∀ j, 1 ≤ j → j ≤ 15 → ∀ σ, ‖iteratedFDeriv ℝ j (scaleAtTime P) σ‖ ≤ K := by
  have hρ := hok.isSmoothPositivePart
  obtain ⟨h1, h2, h3⟩ := contDiff_deriv_and_nonneg_of_isSmoothPositivePart hρ
  have hd : Differentiable ℝ P.cutoff := hρ.contDiff.differentiable (by simp)
  have hA1 := hok.one_le_lengthOffset
  have hl0 : 0 < P.baseModulus := by have := hok.hundred_mul_terminalDepth_add_lengthOffset_le; have := hok.initialDepth_add_two_le_terminalDepth; have := hok.twenty_le_initialDepth; nlinarith
  set S : Unit → Set ℝ := fun _ => univ with hS
  have hU1 : HasUniformDerivBounds 16 S 1 (fun _ => deriv P.cutoff) :=
    (hC (ι := Unit) (E := ℝ) (A := ℝ) (B := ℝ) 16 S (fun _ => 1)).2.2 (deriv P.cutoff) h1 h2
  have hU2 : HasUniformDerivBounds 16 S 1 (fun _ s => negMulOfRealCLM (deriv P.cutoff s)) :=
    (hA (ι := Unit) (E := ℝ) (A := ℝ) (B := ℝ →L[ℝ] ℂ) (D := ℝ) 16 S (fun _ => 1) (fun _ => 1)).2.2.2.2.2.2.2.2.2.1
      _ negMulOfRealCLM hU1
  set h : ℝ → ℂ := fun s => ((-P.cutoff s : ℝ) : ℂ) with hh
  have hfd : ∀ s, fderiv ℝ h s = negMulOfRealCLM (deriv P.cutoff s) := by
    intro s
    have := ((hd s).hasDerivAt.neg).ofReal_comp
    rw [show h = fun y => (((-P.cutoff) y : ℝ) : ℂ) from rfl, this.hasFDerivAt.fderiv, negMulOfRealCLM_eq_toSpanSingleton]
    simp
  have hU3 : HasUniformDerivBounds 16 S (fun _ => 1 + 0) (fun _ => fderiv ℝ h) := by
    refine hasUniformDerivBounds_congr_weight ((hA (ι := Unit) (E := ℝ) (A := ℝ →L[ℝ] ℂ) (B := ℝ) (D := ℝ) 16 S (fun _ => 1)
      (fun _ => 1)).2.2.2.1 _ _ hU2 ?_) (by simp)
    intro _ x _
    exact Eventually.of_forall fun y => hfd y
  have hsmh : ∀ x, IsSmoothNear h x := fun x => Eventually.of_forall fun y =>
    (ofRealCLM.contDiff.comp (hρ.contDiff.neg)).contDiffAt
  have hU4 : HasUniformDerivBounds 16 S (fun _ => 1) (fun _ s => Complex.exp (h s)) := by
    refine hasUniformDerivBounds_congr_weight ((hF (ι := Unit) (E := ℝ) 16 S (fun _ => 1) 1 one_pos).2.2.2.2.2.2 (fun _ => 0) (fun _ => 0)
      (fun _ => h) (fun _ => le_rfl) (fun _ x _ => hsmh x) hU3 ?_) (by simp)
    intro _ x _
    simp only [hh, Complex.ofReal_re]
    linarith [h3 x]
  have hU5 : HasUniformDerivBounds 16 S 1 (fun _ s => Real.exp (-P.cutoff s)) := by
    refine (hA (ι := Unit) (E := ℝ) (A := ℝ) (B := ℝ) (D := ℝ) 16 S (fun _ => 1)
      (fun _ => 1)).2.2.2.1 _ _ ((hA (ι := Unit) (E := ℝ) (A := ℂ) (B := ℝ) (D := ℝ) 16 S (fun _ => 1)
      (fun _ => 1)).2.2.2.2.2.2.2.2.2.1 _ reCLM hU4) ?_
    intro _ x _
    exact Eventually.of_forall fun y => by
      simp only [hh, reCLM_apply]
      rw [Complex.exp_ofReal_re]
  set af : ℝ → ℝ := fun σ => -σ - 1 with haf
  have hfa : ∀ x, fderiv ℝ af x = -ContinuousLinearMap.id ℝ ℝ := fun x =>
    ((hasFDerivAt_id x).neg.sub_const 1).fderiv
  have hU6 : HasUniformDerivBounds 15 S 1 (fun _ => fderiv ℝ af) := by
    refine (hA (ι := Unit) (E := ℝ) (A := ℝ →L[ℝ] ℝ) (B := ℝ) (D := ℝ) 15 S (fun _ => 1)
      (fun _ => 1)).2.2.2.1 _ _ ((hA (ι := Unit) (E := ℝ) (A := ℝ →L[ℝ] ℝ) (B := ℝ) (D := ℝ) 15 S
      (fun _ => 1) (fun _ => 1)).1 (fun _ => -ContinuousLinearMap.id ℝ ℝ) ⟨1, fun _ => by simp⟩
      (fun _ => zero_le_one)) ?_
    intro _ x _
    exact Eventually.of_forall fun y => hfa y
  have hU7 : HasUniformDerivBounds 16 S 1 (fun _ => (fun s => Real.exp (-P.cutoff s)) ∘ af) :=
    (hC (ι := Unit) (E := ℝ) (A := ℝ) (B := ℝ) 15 S (fun _ => 1)).1 S _ (fun _ => af) hU5
      (fun _ => mapsTo_univ _ _) (fun _ x _ => Eventually.of_forall fun y =>
        (contDiff_id.neg.sub contDiff_const).contDiffAt) hU6
  set Φ : ℝ → ℝ := fun m => m / (2 * P.baseModulus + 2 * P.constants.lengthOffset * m) with hΦ
  have hsmΦ : ∀ y ∈ Icc (0 : ℝ) 1, IsSmoothNear Φ y := by
    intro y hy
    have hop : IsOpen {m : ℝ | 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset * m} :=
      isOpen_lt continuous_const (by fun_prop)
    have hy' : y ∈ {m : ℝ | 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset * m} := by
      simp only [mem_setOf_eq]; nlinarith [hy.1]
    filter_upwards [hop.mem_nhds hy'] with z hz
    exact contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (ne_of_gt hz)
  have hU8 : HasUniformDerivBounds 16 S 1 (fun _ => Φ ∘ ((fun s => Real.exp (-P.cutoff s)) ∘ af)) :=
    ((hC (ι := Unit) (E := ℝ) (A := ℝ) (B := ℝ) 16 S (fun _ => 1)).2.1 (Icc 0 1) Φ (fun _ => (fun s => Real.exp (-P.cutoff s)) ∘ af)
      (fun _ => (fun s => Real.exp (-P.cutoff s)) ∘ af) isCompact_Icc
      hsmΦ hU7 (fun _ x _ => ⟨(Real.exp_pos _).le, by
        simp only [Function.comp_apply]
        rw [Real.exp_le_one_iff]; linarith [h3 (af x)]⟩)).1
  have heq : ∀ σ, scaleAtTime P σ = (Φ ∘ ((fun s => Real.exp (-P.cutoff s)) ∘ af)) σ := by
    intro σ
    simp only [scaleAtTime, scaleOfModulus, LengthIndependentData.rampedModulus, Function.comp_apply, hΦ, haf]
    have he := Real.exp_pos (P.cutoff (-σ - 1))
    rw [Real.exp_neg]
    field_simp
  have hU9 : HasUniformDerivBounds 16 S 1 (fun _ => scaleAtTime P) :=
    (hA (ι := Unit) (E := ℝ) (A := ℝ) (B := ℝ) (D := ℝ) 16 S (fun _ => 1) (fun _ => 1)).2.2.2.1 _ _ hU8
      (fun _ x _ => Eventually.of_forall fun y => heq y)
  refine ⟨?_, ?_⟩
  · have hl := hw.contDiff_rampedModulus.1
    have : scaleAtTime P = fun σ => (2 * P.rampedModulus σ + 2 * P.constants.lengthOffset)⁻¹ := rfl
    rw [this]
    exact (contDiff_const.mul hl |>.add contDiff_const).inv fun σ => by
      have := (hw.contDiff_rampedModulus.2 σ).1; nlinarith
  · obtain ⟨_, C, _, hCb⟩ := hU9
    refine ⟨C, fun j _ hj σ => ?_⟩
    have := hCb () σ (mem_univ _) j (by omega)
    simpa using this

end MonopoleEquations.ThickPuncturedDiscCharts
