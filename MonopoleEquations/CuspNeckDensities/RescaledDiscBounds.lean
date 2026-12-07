import MonopoleEquations.CuspNeckDensities.LogRatioDerivativeAndLatticeTranslates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

def RescaledDiscBounds (P : LengthIndependentData) (r C : ℝ) : Prop := 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧ ∀ σ ∈ Icc 0 (scaleOfModulus P.constants P.baseModulus), ∀ x₀ ∈ closedCothBoundRegion P.thickRadius,
      (∀ ξ ∈ closedBall (0 : ℂ) 1, x₀ + r * ξ ∈ openCothBoundRegion P.thickRadius ∧ P.fibreFactorHorizontalDeck P.baseModulus 0 (x₀ + r * ξ) / P.fibreFactorHorizontalDeck P.baseModulus 0 x₀ ∈ slitPlane ∧
        C⁻¹ ≤ traceSecondDeriv (fun ξ => logBasePotential P.constants σ (x₀ + r * ξ)) ξ) ∧
      JetBoundedOn 15 C ({(σ, x₀)} ×ˢ ball 0 1) (fun p : (ℝ × ℂ) × ℂ => logRatioChart P (p.1, x₀ + r * p.2))

def rescaledLogRatio (P : LengthIndependentData) (r : ℝ) (x₀ : ℂ) (p : ℝ × ℂ) : ℂ := Complex.log (P.fibreFactorHorizontalDeck P.baseModulus 0 (x₀ + r * p.2) / P.fibreFactorHorizontalDeck P.baseModulus 0 x₀)
def rescaledPotential (P : LengthIndependentData) (r : ℝ) (x₀ : ℂ) (p : ℝ × ℂ) : ℝ := logBasePotential P.constants p.1 (x₀ + r * p.2) + 2 * Real.log r
def boundaryDataAtScale (P : LengthIndependentData) (t σ : ℝ) : HolomorphicFibreData := P.fibreData t (expDecayReciprocalInv P.baseModulus P.constants.lengthOffset σ) P.baseBound

theorem jetBoundedOn_logRatioChart {r C : ℝ} (hF : RescaledDiscBounds P r C) {x₀ : ℂ} (hx : x₀ ∈ closedCothBoundRegion P.thickRadius) {S : Set ℝ} (hSs : S ⊆ Icc 0 (scaleOfModulus P.constants P.baseModulus)) :
    JetBoundedOn 15 C (S ×ˢ ball 0 1) (fun p : ℝ × ℂ => logRatioChart P ((p.1, x₀), x₀ + r * p.2)) :=
  jetBoundedOn_prod_of_forall_singleton (fun p : (ℝ × ℂ) × ℂ => logRatioChart P (p.1, x₀ + r * p.2)) x₀ S C
    fun σ hσ => (hF.2.2.2 σ (hSs hσ) x₀ hx).2

theorem jetBoundedOn_rescaledLogRatio {r C : ℝ} (hF : RescaledDiscBounds P r C) {x₀ : ℂ} (hx : x₀ ∈ closedCothBoundRegion P.thickRadius) {S : Set ℝ} (hSs : S ⊆ Icc 0 (scaleOfModulus P.constants P.baseModulus)) :
    JetBoundedOn 15 C (S ×ˢ ball 0 1) (rescaledLogRatio P r x₀) := by
  intro p hp
  obtain ⟨h1, h2⟩ := jetBoundedOn_logRatioChart hF hx hSs p hp
  exact ⟨isSmoothNear_comp (g := fun z : ℂ × ℝ => z.1) (isSmoothNear_of_contDiff contDiff_fst _) h1, fun j hj =>
    (norm_iteratedFDeriv_clm_comp_le (ContinuousLinearMap.fst ℝ ℂ ℝ) (ContinuousLinearMap.norm_fst_le _ _ _) h1 j).trans (h2 j hj)⟩

theorem jetBoundedOn_rescaledPotential {r C : ℝ} (hF : RescaledDiscBounds P r C) {x₀ : ℂ} (hx : x₀ ∈ closedCothBoundRegion P.thickRadius) {S : Set ℝ} (hSs : S ⊆ Icc 0 (scaleOfModulus P.constants P.baseModulus)) :
    JetBoundedOn 15 (C + 2 * |Real.log r|) (S ×ˢ ball 0 1) (rescaledPotential P r x₀) := by
  intro p hp
  obtain ⟨h1, h2⟩ := jetBoundedOn_logRatioChart hF hx hSs p hp
  have h3 : IsSmoothNear (fun p : ℝ × ℂ => logBasePotential P.constants p.1 (x₀ + r * p.2)) p :=
    isSmoothNear_comp (g := fun z : ℂ × ℝ => z.2) (isSmoothNear_of_contDiff contDiff_snd _) h1
  refine ⟨isSmoothNear_add h3 (isSmoothNear_of_contDiff contDiff_const _), fun j hj => ?_⟩
  refine (norm_iteratedFDeriv_add_const_le h3 (2 * Real.log r) j).trans ?_
  have h4 := (norm_iteratedFDeriv_clm_comp_le (ContinuousLinearMap.snd ℝ ℂ ℝ) (ContinuousLinearMap.norm_snd_le _ _ _) h1 j).trans (h2 j hj)
  have h5 : ‖2 * Real.log r‖ = 2 * |Real.log r| := by rw [norm_mul]; simp
  rw [h5]
  exact add_le_add h4 le_rfl

theorem jetBoundedOn_snd {S : Set ℝ} {T : ℝ} (hT : T ≤ 1) (hSs : S ⊆ Icc 0 T) :
    JetBoundedOn 15 1 (S ×ˢ ball 0 1) (fun p : ℝ × ℂ => p.2) := by
  intro p hp
  refine ⟨isSmoothNear_of_contDiff contDiff_snd _, fun j _ => ?_⟩
  refine (norm_iteratedFDeriv_clm_le (ContinuousLinearMap.snd ℝ ℝ ℂ) (ContinuousLinearMap.norm_snd_le _ _ _) p j).trans ?_
  apply max_le _ le_rfl
  rw [Prod.norm_def]
  apply max_le
  · have := hSs hp.1
    rw [Real.norm_of_nonneg this.1]; linarith [this.2]
  · exact (mem_ball_zero_iff.1 hp.2).le

theorem carriesHolomorphicallyAt_rescaledDisc [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {r C : ℝ} (hF : RescaledDiscBounds P r C) {x₀ : ℂ} (hx : x₀ ∈ closedCothBoundRegion P.thickRadius) (t : ℝ) {τ : ℝ}
    (hτ : τ ≤ -2) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    CarriesHolomorphicallyAt ⟨fun y => y, fun y => rescaledPotential P r x₀ (expDecayReciprocal P.baseModulus P.constants.lengthOffset τ, y),
      fderiv ℝ fun y => rescaledLogRatio P r x₀ (expDecayReciprocal P.baseModulus P.constants.lengthOffset τ, y) + ((0 : ℝ) : ℂ) * I⟩ (P.fibreData t τ P.baseBound) (fun ξ => x₀ + r * ξ) ξ := by
  obtain ⟨r0, r1, C1, h⟩ := hF
  have hder : ∀ y : ℂ, HasDerivAt (fun y : ℂ => x₀ + r * y) (r : ℂ) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul (r : ℂ)).const_add x₀
  refine ⟨fun y => x₀ + r * y, fun _ => 0, by fun_prop, ?_, analyticAt_const, isSmoothNear_of_contDiff (by fun_prop) _, ?_⟩
  · rw [(hder _).deriv]; exact_mod_cast r0.ne'
  filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
  obtain ⟨g1, g2, -⟩ := (h _ (expDecayReciprocal_mem_Icc hS hτ) x₀ hx).1 y (ball_subset_closedBall hy)
  obtain ⟨a1, a2, a3⟩ := phaseForm_eq_logDerivative_of_mem_openCothBoundRegion hS g1 hτ
  refine ⟨complexCoordinate_eq_self_of_mem_openCothBoundRegion hS g1 hτ, ?_, ?_⟩
  · show P.density t τ P.baseBound (x₀ + r * y) + 2 * logNorm (deriv (fun y : ℂ => x₀ + r * y) y) = rescaledPotential P r x₀ (expDecayReciprocal P.baseModulus P.constants.lengthOffset τ, y)
    rw [(hder _).deriv, density_eq_of_mem_openCothBoundRegion hS g1 hτ, expDecayReciprocal_eq_scaleOfModulus_rampedModulus hS hτ]
    unfold rescaledPotential logBasePotential logNorm
    rw [Complex.norm_real, Real.norm_of_nonneg r0.le]
  · show (P.phaseForm τ (x₀ + r * y)).comp (fderiv ℝ (fun ξ : ℂ => x₀ + r * ξ) y) = _
    rw [a3]
    have e1 : (fun y => rescaledLogRatio P r x₀ (expDecayReciprocal P.baseModulus P.constants.lengthOffset τ, y) + ((0 : ℝ) : ℂ) * I) =
        fun y : ℂ => Complex.log (P.fibreFactorHorizontalDeck P.baseModulus 0 (x₀ + r * y) / P.fibreFactorHorizontalDeck P.baseModulus 0 x₀) := by
      ext y; simp [rescaledLogRatio]
    have e2 : fderiv ℝ ((fun _ : ℂ => (0 : ℂ)) ∘ fun y : ℂ => y) y = 0 := by
      simp [Function.comp_def]
    rw [e1, e2, add_zero, fderiv_log_ratio_eq_logDerivative_comp a1 (phaseForm_eq_logDerivative_of_mem_openCothBoundRegion hS (closedCothBoundRegion_subset _ hx) hτ).2.1 a2 g2]

end MonopoleEquations.ThickCothRegionCharts
