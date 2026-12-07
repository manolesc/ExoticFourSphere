import MonopoleEquations.CuspNeckDensities.LatticePhaseFormPeriodicity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeFibreFactor
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}
attribute [local irreducible] LengthIndependentData.twistedCoordinate

lemma exists_local_primitive_phaseForm (h : AdmissibilityHypotheses P) (τ : ℝ) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) :
    ∃ ph : ℂ → ℂ, IsSmoothNear ph x ∧ ∀ᶠ y in 𝓝 x, P.phaseForm τ y = fderiv ℝ ph y := by
  have hl : P.baseModulus / 2 < P.rampedModulus τ := by linarith [(h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1, two_thousand_le_baseModulus h]
  have hl10 : 10 < P.rampedModulus τ := by linarith [two_thousand_le_baseModulus h]
  obtain ⟨E, j, hev⟩ := exists_smooth_latticePhaseForm_eq_logDerivative_sub h hl hx
  have hev' : ∀ᶠ y in 𝓝 x, P.baseModulus / 2 < P.rampedModulus τ ∧ ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => E q.1 q.2) (P.rampedModulus τ, y) ∧
      E (P.rampedModulus τ) y ≠ 0 ∧ P.latticePhaseForm (P.rampedModulus τ) y =
        LengthIndependentData.logDerivative (E (P.rampedModulus τ)) y - (j : ℂ) • fderiv ℝ (P.twistedCoordinate (P.rampedModulus τ) 1) y :=
    ((continuous_const.prodMk continuous_id).tendsto x).eventually hev
  obtain ⟨-, hE, hE0, -⟩ := hev'.self_of_nhds
  have hcE : ∀ y, ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => E q.1 q.2) (P.rampedModulus τ, y) →
      ContDiffAt ℝ ∞ (E (P.rampedModulus τ)) y := fun y hy =>
    ContDiffAt.comp (g := fun q : ℝ × ℂ => E q.1 q.2) (f := fun y' : ℂ => (P.rampedModulus τ, y')) y hy
      (contDiffAt_const.prodMk contDiffAt_id)
  set Ex := E (P.rampedModulus τ) x
  have hslit : ∀ᶠ y in 𝓝 x, Ex⁻¹ * E (P.rampedModulus τ) y ∈ slitPlane := by
    have hc : ContinuousAt (fun y => Ex⁻¹ * E (P.rampedModulus τ) y) x :=
      continuousAt_const.mul (hcE x hE).continuousAt
    have h1 : Ex⁻¹ * E (P.rampedModulus τ) x = 1 := inv_mul_cancel₀ hE0
    exact hc.eventually (isOpen_slitPlane.mem_nhds (by show Ex⁻¹ * E (P.rampedModulus τ) x ∈ slitPlane; rw [h1]; exact one_mem_slitPlane))
  have hSf : ∀ᶠ y in 𝓝 x, y ∈ offPunctures P.baseModulus := (isOpen_offPunctures h).mem_nhds hx
  set g : ℂ → ℂ := fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ) with hg
  set ph : ℂ → ℂ := fun y => (1 - smoothStep τ) • (Complex.log (Ex⁻¹ * E (P.rampedModulus τ) y) -
    (j : ℂ) * P.twistedCoordinate (P.rampedModulus τ) 1 y) + smoothStep τ • g y with hph
  refine ⟨ph, ?_, ?_⟩
  · filter_upwards [hev', hslit, hSf] with y hy hs hy2
    have c1 : ContDiffAt ℝ ∞ (fun y => Complex.log (Ex⁻¹ * E (P.rampedModulus τ) y)) y :=
      ContDiffAt.comp (g := Complex.log) y ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
        (contDiffAt_const.mul (hcE y hy.2.1))
    have c2 : ContDiffAt ℝ ∞ (fun y => (j : ℂ) * P.twistedCoordinate (P.rampedModulus τ) 1 y) y :=
      contDiffAt_const.mul (contDiffAt_twistedCoordinate h hl10 y)
    exact ((c1.sub c2).const_smul (1 - smoothStep τ)).add ((contDiffAt_neg_cuspDepth_div_two h hy2).const_smul (smoothStep τ))
  · filter_upwards [hev', hslit, hSf] with y hy hs hy2
    obtain ⟨-, hEy, hE0y, hαA⟩ := hy
    have dE := (hcE y hEy).differentiableAt (by simp)
    have L1 : HasFDerivAt (fun y => Complex.log (Ex⁻¹ * E (P.rampedModulus τ) y))
        ((E (P.rampedModulus τ) y)⁻¹ • fderiv ℝ (E (P.rampedModulus τ)) y) y := by
      have h1 := dE.hasFDerivAt.const_mul Ex⁻¹
      have h2 := (Complex.hasStrictFDerivAt_log_real hs).hasFDerivAt
      have := h2.comp y h1
      have e : ((Ex⁻¹ * E (P.rampedModulus τ) y)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp (Ex⁻¹ • fderiv ℝ (E (P.rampedModulus τ)) y) =
          (E (P.rampedModulus τ) y)⁻¹ • fderiv ℝ (E (P.rampedModulus τ)) y := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.one_apply, smul_eq_mul]
        field_simp
      exact this.congr_fderiv e
    have L2 : HasFDerivAt (fun y => (j : ℂ) * P.twistedCoordinate (P.rampedModulus τ) 1 y)
        ((j : ℂ) • fderiv ℝ (P.twistedCoordinate (P.rampedModulus τ) 1) y) y :=
      ((contDiffAt_twistedCoordinate h hl10 y).differentiableAt (by simp)).hasFDerivAt.const_mul (j : ℂ)
    have L3 : HasFDerivAt g (fderiv ℝ g y) y := ((contDiffAt_neg_cuspDepth_div_two h hy2).differentiableAt (by simp)).hasFDerivAt
    have L : HasFDerivAt ph ((1 - smoothStep τ) • ((E (P.rampedModulus τ) y)⁻¹ • fderiv ℝ (E (P.rampedModulus τ)) y -
        (j : ℂ) • fderiv ℝ (P.twistedCoordinate (P.rampedModulus τ) 1) y) + smoothStep τ • fderiv ℝ g y) y :=
      ((L1.sub L2).const_smul (1 - smoothStep τ)).add (L3.const_smul (smoothStep τ))
    rw [L.fderiv]
    unfold LengthIndependentData.phaseForm
    rw [hαA]
    rfl

lemma carriesHolomorphicallyAt_add_latticePoint (h : AdmissibilityHypotheses P) (hU : P.DensityProperties) (t τ B : ℝ) (hB : P.baseBound - 1 < B) (x : ℂ) (j k : ℤ) :
    CarriesHolomorphicallyAt (P.fibreData t τ B) (P.fibreData t τ B) (fun y => y + rectangularLatticePoint P.baseModulus j k) x := by
  have hl : P.baseModulus / 2 < P.rampedModulus τ := by linarith [(h.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1, two_thousand_le_baseModulus h]
  have hl10 : 10 < P.rampedModulus τ := by linarith [two_thousand_le_baseModulus h]
  set c : ℂ := -(((1 - smoothStep τ) * j : ℝ) : ℂ) with hc
  have hZ : ∀ y, fderiv ℝ ((fun w => c * w) ∘ P.complexCoordinate τ B) y = c • fderiv ℝ (P.twistedCoordinate (P.rampedModulus τ) 1) y := by
    intro y
    by_cases hs : smoothStep τ = 1
    · have hc0 : c = 0 := by rw [hc, hs]; simp
      have : ((fun w => c * w) ∘ P.complexCoordinate τ B) = fun _ => (0 : ℂ) := by funext w; simp [hc0]
      rw [this, hc0, zero_smul]; simp
    · have hτ : τ < 1 := by
        by_contra hτ; push Not at hτ; exact hs (Real.smoothTransition.one_of_one_le hτ)
      have : P.complexCoordinate τ B = P.twistedCoordinate (P.rampedModulus τ) 1 := funext fun y => ((h.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB y).1 (by linarith))
      rw [this]
      exact (((contDiffAt_twistedCoordinate h hl10 y).differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
  have hg : ∀ y, fderiv ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) (y + rectangularLatticePoint P.baseModulus j k) =
      fderiv ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) y := by
    intro y
    rw [← fderiv_comp_add_right]
    congr 1; funext w; rw [h.cuspDepthProperties.cuspDepth_add_latticePoint w j k]
  refine ⟨fun w => w + P.periodLatticePoint τ B j k, fun w => c * w, analyticAt_id.add analyticAt_const, by simp,
    analyticAt_const.mul analyticAt_id,
    Eventually.of_forall fun y => (contDiff_id.add contDiff_const).contDiffAt,
    Eventually.of_forall fun y => ⟨?_, ?_, ?_⟩⟩
  · exact (h.coordinateFamilySpec.complexCoordinate_map_add_latticePoint τ B hB y j k).1
  · show P.density t τ B (y + rectangularLatticePoint P.baseModulus j k) + 2 * logNorm (deriv (fun w => w + P.periodLatticePoint τ B j k) (P.complexCoordinate τ B y)) =
      P.density t τ B y
    rw [hU.density_add_latticePoint t τ B hB y j k]; simp [logNorm]
  · show (P.phaseForm τ (y + rectangularLatticePoint P.baseModulus j k)).comp (fderiv ℝ (fun y => y + rectangularLatticePoint P.baseModulus j k) y) =
      P.phaseForm τ y + fderiv ℝ ((fun w => c * w) ∘ P.complexCoordinate τ B) y
    rw [fderiv_add_const, fderiv_id', ContinuousLinearMap.comp_id, hZ]
    unfold LengthIndependentData.phaseForm
    rw [latticePhaseForm_add_latticePoint h hl, hg]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul, hc, Complex.real_smul]
    push_cast; ring

end MonopoleEquations.LatticeFibreFactor
