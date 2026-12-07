import MonopoleEquations.CuspNeckDensities.LogBasePotentialSubharmonic
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

def openCothRegionPair (P : LengthIndependentData) : Set ((ℝ × ℂ) × ℂ) := {q | q.1.2 ∈ openCothBoundRegion P.thickRadius ∧ q.2 ∈ openCothBoundRegion P.thickRadius}
def fibreFactorRatio (P : LengthIndependentData) (q : (ℝ × ℂ) × ℂ) : ℂ := P.fibreFactorHorizontalDeck P.baseModulus 0 q.2 / P.fibreFactorHorizontalDeck P.baseModulus 0 q.1.2
def ratioSlitPlaneDomain (P : LengthIndependentData) : Set ((ℝ × ℂ) × ℂ) :=
  {q | |q.1.1| * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) < 1} ∩ (openCothRegionPair P ∩ fibreFactorRatio P ⁻¹' slitPlane)
def diagonalCompactSet (P : LengthIndependentData) : Set ((ℝ × ℂ) × ℂ) :=
  (fun p : ℝ × ℂ => ((p.1, p.2), p.2)) '' (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ closedCothBoundRegion P.thickRadius)
def logRatioChart (P : LengthIndependentData) (q : (ℝ × ℂ) × ℂ) : ℂ × ℝ := (Complex.log (fibreFactorRatio P q), logBasePotential P.constants q.1.1 q.2)

theorem isOpen_openCothRegionPair (P : LengthIndependentData) : IsOpen (openCothRegionPair P) :=
  ((isOpen_openCothBoundRegion P.thickRadius).preimage (continuous_snd.comp continuous_fst)).inter ((isOpen_openCothBoundRegion P.thickRadius).preimage continuous_snd)

theorem contDiffAt_fibreFactorRatio [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {q : (ℝ × ℂ) × ℂ} (hq : q ∈ openCothRegionPair P) : ContDiffAt ℝ ∞ (fibreFactorRatio P) q := by
  obtain ⟨a1, a2, -⟩ := phaseForm_eq_logDerivative_of_mem_openCothBoundRegion hS hq.1 (τ := -2) le_rfl
  obtain ⟨b1, -, -⟩ := phaseForm_eq_logDerivative_of_mem_openCothBoundRegion hS hq.2 (τ := -2) le_rfl
  have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℂ => P.fibreFactorHorizontalDeck P.baseModulus 0 q.2) q :=
    (contDiffAt_of_isSmoothNear b1).comp q contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℂ => P.fibreFactorHorizontalDeck P.baseModulus 0 q.1.2) q :=
    ContDiffAt.comp (g := P.fibreFactorHorizontalDeck P.baseModulus 0) (f := fun q : (ℝ × ℂ) × ℂ => q.1.2) q (contDiffAt_of_isSmoothNear a1)
      (contDiffAt_snd.comp q contDiffAt_fst)
  unfold fibreFactorRatio
  simp only [div_eq_mul_inv]
  exact h1.mul (h2.inv a2)

theorem isOpen_ratioSlitPlaneDomain [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) : IsOpen (ratioSlitPlaneDomain P) := by
  refine IsOpen.inter (isOpen_lt (by fun_prop) continuous_const) ?_
  exact ContinuousOn.isOpen_inter_preimage (fun q hq => (contDiffAt_fibreFactorRatio hS hq).continuousAt.continuousWithinAt)
    (isOpen_openCothRegionPair P) Complex.isOpen_slitPlane

theorem isCompact_diagonalCompactSet (P : LengthIndependentData) : IsCompact (diagonalCompactSet P) :=
  (isCompact_Icc.prod (isCompact_closedCothBoundRegion P.thickRadius)).image (by fun_prop)

theorem diagonalCompactSet_subset_ratioSlitPlaneDomain [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) : diagonalCompactSet P ⊆ ratioSlitPlaneDomain P := by
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have hx := closedCothBoundRegion_subset _ hp2
  obtain ⟨t0, t1⟩ := scaleOfModulus_pos_and_abs_mul_lt_half hS
  obtain ⟨-, n2, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  refine ⟨?_, ⟨hx, hx⟩, ?_⟩
  · show |p.1| * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) < 1
    rw [abs_of_pos t0] at t1
    rw [abs_of_nonneg hp1.1]
    have : p.1 * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) ≤ scaleOfModulus P.constants P.baseModulus * (P.constants.lengthOffset + 2 * (P.thickRadius + 1)) :=
      mul_le_mul_of_nonneg_right hp1.2 (by linarith)
    linarith
  · show fibreFactorRatio P ((p.1, p.2), p.2) ∈ slitPlane
    unfold fibreFactorRatio
    simp only
    rw [div_self (phaseForm_eq_logDerivative_of_mem_openCothBoundRegion hS hx (τ := -2) le_rfl).2.1]
    exact Complex.one_mem_slitPlane

theorem contDiffAt_logBasePotential_uncurry [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) {q : (ℝ × ℂ) × ℂ} (hq : q ∈ ratioSlitPlaneDomain P) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℂ => logBasePotential P.constants q.1.1 q.2) q :=
  ContDiffAt.comp (g := fun z : ℝ × ℂ => logBasePotential P.constants z.1 z.2) (f := fun q : (ℝ × ℂ) × ℂ => (q.1.1, q.2)) q
    (contDiffAt_of_isSmoothNear (isSmoothNear_logBasePotential_uncurry hS hq.2.1.2 hq.1)) ((contDiffAt_fst.comp q contDiffAt_fst).prodMk contDiffAt_snd)

theorem contDiffAt_logRatioChart [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses) {q : (ℝ × ℂ) × ℂ} (hq : q ∈ ratioSlitPlaneDomain P) :
    ContDiffAt ℝ ∞ (logRatioChart P) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q => Complex.log (fibreFactorRatio P q)) q :=
    ((Complex.contDiffAt_log hq.2.2).restrict_scalars ℝ).comp q (contDiffAt_fibreFactorRatio hS hq.2.1)
  exact h1.prodMk (contDiffAt_logBasePotential_uncurry hS hq)

theorem exists_radius_jetBoundedOn_logRatioChart [Fact UniformRescaledDiscBounds] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact ProfileFunctionProperties] (hS : P.StandardHypotheses)
    (hB : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => P.constants.basePotential 0 .horizontalDeck w) w) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧ ∀ σ ∈ Icc 0 (scaleOfModulus P.constants P.baseModulus), ∀ x₀ ∈ closedCothBoundRegion P.thickRadius,
      (∀ ξ ∈ closedBall (0 : ℂ) 1, x₀ + r * ξ ∈ openCothBoundRegion P.thickRadius ∧ P.fibreFactorHorizontalDeck P.baseModulus 0 (x₀ + r * ξ) / P.fibreFactorHorizontalDeck P.baseModulus 0 x₀ ∈ slitPlane ∧
        C⁻¹ ≤ traceSecondDeriv (fun ξ => logBasePotential P.constants σ (x₀ + r * ξ)) ξ) ∧
      JetBoundedOn 15 C ({(σ, x₀)} ×ˢ ball 0 1) (fun p : (ℝ × ℂ) × ℂ => logRatioChart P (p.1, x₀ + r * p.2)) := by
  have hF := @Fact.out UniformRescaledDiscBounds _
  unfold UniformRescaledDiscBounds at hF
  obtain ⟨r, C, r0, r1, C1, h⟩ := hF (ratioSlitPlaneDomain P) (diagonalCompactSet P) (logRatioChart P) (fun q => logBasePotential P.constants q.1.1 q.2) (fun _ => 0)
    1 1 (isOpen_ratioSlitPlaneDomain hS) (isCompact_diagonalCompactSet P) (diagonalCompactSet_subset_ratioSlitPlaneDomain hS) (fun q hq => (contDiffAt_logRatioChart hS hq).contDiffWithinAt)
    (fun q hq => (contDiffAt_logBasePotential_uncurry hS hq).contDiffWithinAt) contDiffOn_const
    (by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact traceSecondDeriv_logBasePotential_pos hS hB (closedCothBoundRegion_subset _ hp2) hp1.1 hp1.2) one_pos one_pos
  refine ⟨r, C, r0, r1, C1, fun σ hσ x₀ hx => ?_⟩
  obtain ⟨h1, h2⟩ := h ((σ, x₀), x₀) ⟨(σ, x₀), ⟨hσ, hx⟩, rfl⟩
  exact ⟨fun ξ hξ => ⟨(h1 ξ hξ).1.2.1.2, (h1 ξ hξ).1.2.2, (h1 ξ hξ).2.1⟩, h2⟩

theorem jetBoundedOn_prod_of_forall_singleton {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (g : (ℝ × ℂ) × ℂ → F') (x₀ : ℂ)
    (S : Set ℝ) (C : ℝ) (h : ∀ σ ∈ S, JetBoundedOn 15 C ({(σ, x₀)} ×ˢ ball 0 1) g) :
    JetBoundedOn 15 C (S ×ˢ ball 0 1) (fun p : ℝ × ℂ => g ((p.1, x₀), p.2)) := by
  intro p hp
  obtain ⟨h1, h2⟩ := h p.1 hp.1 ((p.1, x₀), p.2) ⟨rfl, hp.2⟩
  set L : ℝ × ℂ →L[ℝ] (ℝ × ℂ) × ℂ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (0 : ℝ × ℂ →L[ℝ] ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ) with hL
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    simp [hL, Prod.norm_def]
  have e : (fun p : ℝ × ℂ => g ((p.1, x₀), p.2)) = fun y => g (L y + ((0, x₀), 0)) := by
    ext y; simp [hL]
  have ep : L p + ((0, x₀), 0) = ((p.1, x₀), p.2) := by simp [hL]
  rw [e]
  refine ⟨isSmoothNear_comp (g := g) (f := fun y => L y + ((0, x₀), 0)) (by rw [ep]; exact h1)
    (isSmoothNear_of_contDiff (L.contDiff.add contDiff_const) p), fun j hj => ?_⟩
  refine (norm_iteratedFDeriv_comp_affine_le L ((0, x₀), 0) hLn (by rw [ep]; exact h1) j).trans ?_
  rw [ep]; exact h2 j hj

end MonopoleEquations.ThickCothRegionCharts
