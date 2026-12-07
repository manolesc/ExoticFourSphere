import MonopoleEquations.ExponentialDecay.IteratedFDerivNormBounds
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDecayBounds
open PlanarFieldEquations

def halfPlaneReLtNegOne : Set ℂ := {w : ℂ | w.re < -1}
theorem isOpen_halfPlaneReLtNegOne : IsOpen halfPlaneReLtNegOne := isOpen_lt Complex.continuous_re continuous_const
theorem isOpen_leftHalfPlane (s : ℝ) : IsOpen (leftHalfPlane s) := isOpen_lt Complex.continuous_re continuous_const
theorem halfPlaneReLtNegOne_subset_leftHalfPlane : halfPlaneReLtNegOne ⊆ leftHalfPlane (1 / 2) := fun z hz => by
  show z.re < 1 / 2
  have : z.re < -1 := hz
  linarith

def connectionComponent (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra i ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def gradingScaledQuadraticMomentMap (t : GaugeFactor 2 2 → ℝ) : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra :=
  (ContinuousLinearMap.compL ℝ MatterSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale t)).comp (bifundamentalDoubletFirstRep.polarizedMomentMap 1)

theorem nonneg_of_expBoundedOnLeftHalfPlane {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : ℝ) (C : ℕ → ℝ) (f : ℂ → A)
    (h : ExpBoundedOnLeftHalfPlane a 0 C f) (j : ℕ) : 0 ≤ C j := by
  have h1 := h j (-1 : ℂ) (by simp)
  have h2 : 0 ≤ iteratedFDerivNorm j f (-1 : ℂ) := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  have := mul_neg_of_neg_of_pos hc (Real.exp_pos (a * (-1 : ℂ).re))
  linarith

theorem iteratedFDerivNorm_le_exp_of_expBoundedOnLeftHalfPlane {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a b : ℝ) (C : ℕ → ℝ) (f : ℂ → A)
    (h : ExpBoundedOnLeftHalfPlane a 0 C f) (hb : b ≤ a) : ∀ j, ∀ w ∈ halfPlaneReLtNegOne, iteratedFDerivNorm j f w ≤ C j * Real.exp (b * w.re) := by
  intro j w hw
  have hw' : w.re < -1 := hw
  refine (h j w (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (nonneg_of_expBoundedOnLeftHalfPlane a C f h j))
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hb (by linarith))

theorem mul_exp_mul_re_le_of_le (K p q : ℝ) (hK : 0 ≤ K) (hq : q ≤ p) (w : ℂ) (hw : w ∈ halfPlaneReLtNegOne) :
    K * Real.exp (p * w.re) ≤ K * Real.exp (q * w.re) := by
  have hw' : w.re < -1 := hw
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hq (by linarith))) hK

section
variable (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace)

theorem contDiffOn_of_isHalfCylinderSolution (hu : IsHalfCylinderSolution t₀ t' τ y u) : ContDiffOn ℝ ∞ u halfPlaneReLtNegOne := hu.contDiffOn.mono halfPlaneReLtNegOne_subset_leftHalfPlane

theorem contDiffOn_spinorField (hu : IsHalfCylinderSolution t₀ t' τ y u) : ContDiffOn ℝ ∞ (spinorField u) halfPlaneReLtNegOne :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn (contDiffOn_of_isHalfCylinderSolution t₀ t' τ y u hu)

theorem contDiffOn_potentialComponent (hu : IsHalfCylinderSolution t₀ t' τ y u) (i : Fin 4) : ContDiffOn ℝ ∞ (fun z => (u z).fst i) halfPlaneReLtNegOne :=
  (connectionComponent i).contDiff.comp_contDiffOn (contDiffOn_of_isHalfCylinderSolution t₀ t' τ y u hu)

theorem contDiffOn_fiberPotentials (hu : IsHalfCylinderSolution t₀ t' τ y u) : ContDiffOn ℝ ∞ (fiberPotentials u) halfPlaneReLtNegOne :=
  (contDiffOn_potentialComponent t₀ t' τ y u hu 1).prodMk (contDiffOn_potentialComponent t₀ t' τ y u hu 3)

theorem contDiffOn_shiftedPotentialIm (hCy : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (shiftedPotentialIm τ y u) halfPlaneReLtNegOne := by
  have hσ : ContDiffOn ℝ ∞ (cylinderMetric τ).logConformalFactor halfPlaneReLtNegOne := ((hCy.1 τ hτ).1.isSmoothPositiveOn_source.contDiffOn_logConformalFactor).mono (Set.subset_univ _)
  have h1 : ContDiffOn ℝ ∞ (fun z => Real.exp ((cylinderMetric τ).logConformalFactor z)) halfPlaneReLtNegOne := Real.contDiff_exp.comp_contDiffOn hσ
  exact (h1.smul (contDiffOn_potentialComponent t₀ t' τ y u hu 2)).add contDiffOn_const

theorem derivAlongReal_shiftedPotentialIm_eq (hE : FieldEquationsCoordFormulas) (hCy : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hu : IsHalfCylinderSolution t₀ t' τ y u) (z : ℂ) (hz : z ∈ halfPlaneReLtNegOne) :
    derivAlongReal (shiftedPotentialIm τ y u) z = Real.exp (2 * coneExponent τ * z.re) •
      (gradingScaledQuadraticMomentMap (doubletCouplings t₀ t') (spinorField u z) (spinorField u z) - InfinitesimalGaugeAlgebra.bracket ((fiberPotentials u z).2) ((fiberPotentials u z).1)) := by
  have hz' : z ∈ leftHalfPlane (1 / 2) := halfPlaneReLtNegOne_subset_leftHalfPlane hz
  have hdiff : DifferentiableAt ℝ u z :=
    (hu.contDiffOn.contDiffAt ((isOpen_leftHalfPlane _).mem_nhds hz')).differentiableAt (by simp)
  have hEq := (hE (cylinderMetric τ) Set.univ (hCy.1 τ hτ).1.isSmoothPositiveOn_source (doubletCouplings t₀ t') u z (Set.mem_univ z) hdiff).2.2.1
  rw [hu.fieldEquations_eq_zero z hz'] at hEq
  have hAt : potentialRe (cylinderMetric τ) u =ᶠ[𝓝 z] fun _ => (0 : GaugeAlgebra) :=
    Filter.eventually_of_mem ((isOpen_leftHalfPlane _).mem_nhds hz') hu.potentialRe_eq_zero
  have hdh : derivAlongImag (potentialRe (cylinderMetric τ) u) z = 0 := by
    simp only [derivAlongImag]; rw [hAt.fderiv_eq]; simp
  have hσ : (cylinderMetric τ).logConformalFactor z = coneExponent τ * z.re := (hCy.1 τ hτ).2 z (le_of_lt hz)
  have hF : curvatureReIm (cylinderMetric τ) u z = derivAlongReal (potentialIm (cylinderMetric τ) u) z := by
    simp only [curvatureReIm, hdh, hu.potentialRe_eq_zero z hz', map_zero, zero_apply, sub_zero, add_zero]
  have hdA : derivAlongReal (shiftedPotentialIm τ y u) z = derivAlongReal (potentialIm (cylinderMetric τ) u) z := by
    show fderiv ℝ (fun w => potentialIm (cylinderMetric τ) u w + torusVector y) z 1 = fderiv ℝ (potentialIm (cylinderMetric τ) u) z 1
    rw [fderiv_add_const]
  rw [hdA]
  rw [hF, hσ] at hEq
  have e2 : 2 * (coneExponent τ * z.re) = 2 * coneExponent τ * z.re := by ring
  rw [e2] at hEq
  simp only [WithLp.zero_fst, PiLp.zero_apply, smul_zero] at hEq
  have h3 := eq_neg_of_add_eq_zero_left hEq.symm
  rw [h3]
  show _ = Real.exp (2 * coneExponent τ * z.re) • (scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField u z) (spinorField u z) 1 - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential u z) (firstFiberPotential u z))
  rw [smul_sub, smul_sub, neg_sub]

theorem derivAlongReal_shiftedPotentialIm_eventuallyEq (hE : FieldEquationsCoordFormulas) (hCy : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hu : IsHalfCylinderSolution t₀ t' τ y u) (w : ℂ) (hw : w ∈ halfPlaneReLtNegOne) :
    derivAlongReal (shiftedPotentialIm τ y u) =ᶠ[𝓝 w] fun x => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)
      (Real.exp (2 * coneExponent τ * x.re)) (gradingScaledQuadraticMomentMap (doubletCouplings t₀ t') (spinorField u x) (spinorField u x) -
        InfinitesimalGaugeAlgebra.bracket (ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x)) (ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra (fiberPotentials u x))) := by
  filter_upwards [isOpen_halfPlaneReLtNegOne.mem_nhds hw] with z hz
  rw [derivAlongReal_shiftedPotentialIm_eq t₀ t' τ y u hE hCy hτ hu z hz]
  rfl

end
end HalfCylinderDecayBounds
end MonopoleEquations
