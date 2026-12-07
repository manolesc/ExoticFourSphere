import MonopoleEquations.ThinTubeGluing.GaugeTransformDerivative
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeDeviationBounds

variable {r s : ℕ}

def GaugeDeviationBound (e : Frame) (A : GaugePotential r s) (K U : Set RealFourSpace) (k j : ℕ) (C : ℝ) : Prop :=
  ∀ (V : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (γ : GaugeAmbientAlgebra r s) (x₀ : RealFourSpace) (η : ℝ), IsOpen V → K ⊆ V → V ⊆ U →
    IsSmoothUnitaryOn g V → (∀ h, γ * h = h * γ) → x₀ ∈ K → ‖g x₀ - γ‖ ≤ η → η ≤ 1 →
    (∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => gaugeTransform e g A y - A y) x‖ ≤ η) →
    ∀ x ∈ K, ∀ m ≤ j, ‖iteratedFDeriv ℝ m (fun y => g y - γ) x‖ ≤ C * η

structure CoefficientBounds (e : Frame) (A : GaugePotential r s) (K : Set RealFourSpace) (k : ℕ) (M : ℝ) : Prop where
  bound_nonneg : 0 ≤ M
  norm_iteratedFDeriv_frameCoeff_le : ∀ i, ∀ x ∈ K, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (coframeComponentSmulRight (r := r) (s := s) e i) x‖ ≤ M
  norm_iteratedFDeriv_potentialComponent_le : ∀ i, ∀ x ∈ K, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (potentialComponent A i) x‖ ≤ M
  norm_componentToGaugeAlgebra_le : ∀ i, ‖(componentToGaugeAlgebra i : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] GaugeAmbientAlgebra r s)‖ ≤ M

theorem exists_coefficientBounds {e : Frame} {U K : Set RealFourSpace} {A : GaugePotential r s} (k : ℕ) (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ M, CoefficientBounds e A K k M := by
  have h1 := fun i => exists_norm_iteratedFDeriv_le_of_isCompact he.isOpen hK hKU (contDiffOn_coframeComponentSmulRight (r := r) (s := s) he i) k
  have h2 := fun i => exists_norm_iteratedFDeriv_le_of_isCompact he.isOpen hK hKU (contDiffOn_potentialComponent hA i) k
  choose M1 hM10 hM1 using h1
  choose B₂ hM20 hB₂ using h2
  have hnn : ∀ i, 0 ≤ M1 i + B₂ i + ‖(componentToGaugeAlgebra i : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] GaugeAmbientAlgebra r s)‖ :=
    fun i => add_nonneg (add_nonneg (hM10 i) (hM20 i)) (norm_nonneg _)
  have hle : ∀ i, M1 i + B₂ i + ‖(componentToGaugeAlgebra i : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] GaugeAmbientAlgebra r s)‖ ≤
      ∑ j, (M1 j + B₂ j + ‖(componentToGaugeAlgebra j : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] GaugeAmbientAlgebra r s)‖) :=
    fun i => Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  refine ⟨∑ j, (M1 j + B₂ j + ‖(componentToGaugeAlgebra j : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] GaugeAmbientAlgebra r s)‖), ⟨Finset.sum_nonneg fun j _ => hnn j, fun i x hx m hm => ?_, fun i x hx m hm => ?_,
    fun i => ?_⟩⟩
  · have := hM1 i x hx m hm
    have := hle i
    linarith [hM20 i, norm_nonneg (componentToGaugeAlgebra (r := r) (s := s) i)]
  · have := hB₂ i x hx m hm
    have := hle i
    linarith [hM10 i, norm_nonneg (componentToGaugeAlgebra (r := r) (s := s) i)]
  · have := hle i
    linarith [hM10 i, hM20 i]

theorem norm_le_one_of_isSmoothUnitaryOn (hN : FactorwiseNormalizeIsSmoothRetraction) {V : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g V) {y : RealFourSpace}
    (hy : y ∈ V) : ‖g y‖ ≤ 1 := ((hN r s).2.1 _ (hg.mem_unitary y hy)).1

theorem norm_shiftedFrameDeriv_le (hN : FactorwiseNormalizeIsSmoothRetraction) {e : Frame} {K V : Set RealFourSpace} {A : GaugePotential r s} {k : ℕ} {M : ℝ}
    (hM : CoefficientBounds e A K k M) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g V) (γ : GaugeAmbientAlgebra r s) {η : ℝ} {y : RealFourSpace}
    (hy : y ∈ K) (hyV : y ∈ V) (ha : ‖gaugeTransformSub e g A y‖ ≤ η) (i : Fin 4) :
    ‖shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i y‖ ≤ 2 * M * ‖g y - γ‖ + M * η := by
  have hq : ‖potentialComponent A i y‖ ≤ M := by
    have := hM.norm_iteratedFDeriv_potentialComponent_le i y hy 0 (Nat.zero_le _); rwa [norm_iteratedFDeriv_zero] at this
  have hR : ‖componentToGaugeAlgebra i (gaugeTransformSub e g A y)‖ ≤ M * η :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hM.norm_componentToGaugeAlgebra_le i) ha (norm_nonneg _) hM.bound_nonneg)
  have hgn := norm_le_one_of_isSmoothUnitaryOn hN hg hyV
  have h1 : ‖(g y - γ) * potentialComponent A i y‖ ≤ ‖g y - γ‖ * M :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  have h2 : ‖potentialComponent A i y * (g y - γ)‖ ≤ M * ‖g y - γ‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have h3 : ‖componentToGaugeAlgebra i (gaugeTransformSub e g A y) * g y‖ ≤ M * η :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (componentToGaugeAlgebra i (gaugeTransformSub e g A y)), norm_nonneg (g y)])
  unfold shiftedFrameDeriv
  refine (norm_sub_le _ _).trans ?_
  have := norm_sub_le ((g y - γ) * potentialComponent A i y) (potentialComponent A i y * (g y - γ))
  linarith

theorem norm_fderiv_sub_const_le (hGC : CurvatureGaugeCovariant) (hN : FactorwiseNormalizeIsSmoothRetraction) {e : Frame} {U K V : Set RealFourSpace} {A : GaugePotential r s} {k : ℕ}
    {M : ℝ} (hM : CoefficientBounds e A K k M) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hV : IsOpen V)
    (hVU : V ⊆ U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g V) {γ : GaugeAmbientAlgebra r s} (hγ : ∀ h, γ * h = h * γ)
    {η : ℝ} {y : RealFourSpace} (hy : y ∈ K) (hyV : y ∈ V) (ha : ‖gaugeTransformSub e g A y‖ ≤ η) :
    ‖fderiv ℝ (fun z => g z - γ) y‖ ≤ 4 * (M * (2 * M * ‖g y - γ‖ + M * η)) := by
  rw [fderiv_sub_const_eq_sum_shiftedFrameDeriv hGC he hA hV hVU hg hγ hyV]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ‖coframeComponentSmulRight e i y (shiftedFrameDeriv A (gaugeTransformSub e g A) g γ i y)‖ ≤
      M * (2 * M * ‖g y - γ‖ + M * η) := by
    intro i _
    have hP : ‖coframeComponentSmulRight (r := r) (s := s) e i y‖ ≤ M := by
      have := hM.norm_iteratedFDeriv_frameCoeff_le i y hy 0 (Nat.zero_le _); rwa [norm_iteratedFDeriv_zero] at this
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hP (norm_shiftedFrameDeriv_le hN hM hg γ hy hyV ha i) (norm_nonneg _) hM.bound_nonneg)
  refine (Finset.sum_le_sum this).trans ?_
  simp

end GaugeDeviationBounds
end MonopoleEquations
