import MonopoleEquations.BubblingCompactness.UnitAnnulusUniformBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

variable {r s : ℕ}

abbrev negInvPullbackPotential (A₁ : GaugePotential r s) : GaugePotential r s := pullbackPotential A₁ quaternionNegInv (fderiv ℝ quaternionNegInv)

def rescaledNegInvPullbackPotential (A₁ : GaugePotential r s) (p : ℝ × RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s)).symm
    (fun i => ∑ j, (p.1 * fderiv ℝ quaternionNegInv p.2 (EuclideanSpace.single i 1) j) • A₁ (p.1 • quaternionNegInv p.2) j)

def rescaledNegInvPullbackFieldStrength (A₁ : GaugePotential r s) (i j : Fin 4) (p : ℝ × RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  ∑ m, ∑ n, (matrixEntry (fderiv ℝ quaternionNegInv p.2) m i * matrixEntry (fderiv ℝ quaternionNegInv p.2) n j) •
    fieldStrength Frame.flat A₁ (p.1 • quaternionNegInv p.2) m n

section
variable (hq : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ) {A₁ : GaugePotential r s} (hA : ContDiff ℝ ∞ A₁)
include hq

theorem contDiffOn_fderiv_quaternionNegInv_snd : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => fderiv ℝ quaternionNegInv p.2) (univ ×ˢ {0}ᶜ) :=
  (hq.fderiv_of_isOpen isOpen_compl_singleton (by simp)).comp contDiffOn_snd (fun _ hp => hp.2)

theorem contDiffOn_matrixEntry_fderiv_quaternionNegInv (m i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => matrixEntry (fderiv ℝ quaternionNegInv p.2) m i) (univ ×ˢ {0}ᶜ) := by
  have h := (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((contDiffOn_fderiv_quaternionNegInv_snd hq).clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ))))
  exact h

theorem contDiffOn_smul_quaternionNegInv : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => p.1 • quaternionNegInv p.2) (univ ×ˢ {0}ᶜ) :=
  contDiffOn_fst.smul (hq.comp contDiffOn_snd (fun _ hp => hp.2))

include hA

theorem contDiffOn_rescaledNegInvPullbackPotential : ContDiffOn ℝ ∞ (rescaledNegInvPullbackPotential A₁) (univ ×ˢ {0}ᶜ) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun i => ?_)
  refine ContDiffOn.sum fun j _ => ?_
  have h1 := (contDiffOn_fst.mul (contDiffOn_matrixEntry_fderiv_quaternionNegInv hq j i)).smul
    ((piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn (hA.comp_contDiffOn (contDiffOn_smul_quaternionNegInv hq)))
  exact h1

theorem contDiffOn_rescaledNegInvPullbackFieldStrength (i j : Fin 4) : ContDiffOn ℝ ∞ (rescaledNegInvPullbackFieldStrength A₁ i j) (univ ×ˢ {0}ᶜ) := by
  refine ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ => ?_
  have h1 := ((contDiffOn_matrixEntry_fderiv_quaternionNegInv hq m i).mul (contDiffOn_matrixEntry_fderiv_quaternionNegInv hq n j)).smul
    ((contDiffOn_fieldStrength_flat isOpen_univ hA.contDiffOn m n).comp (contDiffOn_smul_quaternionNegInv hq) (mapsTo_univ _ _))
  exact h1
end

theorem smul_negInvPullbackPotential_smul_eq (A₁ : GaugePotential r s) {R : ℝ} (hR : R ≠ 0) (x : RealFourSpace) :
    R • negInvPullbackPotential A₁ (0 + R • x) = rescaledNegInvPullbackPotential A₁ (R⁻¹, x) := by
  refine PiLp.ext fun i => ?_
  simp [rescaledNegInvPullbackPotential, pullbackPotential, pullbackTensorMap, quaternionNegInv_smul, fderiv_quaternionNegInv_smul hR, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; field_simp

theorem pow_smul_fieldStrength_negInvPullbackPotential_eq [Fact FieldStrengthPullbackNaturality] (A₁ : GaugePotential r s) (hA : ContDiff ℝ ∞ A₁) (hq : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ)
    {R : ℝ} (hR : R ≠ 0) {x : RealFourSpace} (hx : x ≠ 0) (i j : Fin 4) :
    R ^ 4 • fieldStrength Frame.flat (negInvPullbackPotential A₁) (0 + R • x) i j = rescaledNegInvPullbackFieldStrength A₁ i j (R⁻¹, x) := by
  have h := ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat {0}ᶜ univ quaternionNegInv (fderiv ℝ quaternionNegInv) A₁
    (flat_isSmoothOn isOpen_compl_singleton) (flat_isSmoothOn isOpen_univ) hq (mapsTo_univ _ _)
    (fun _ _ => by simp [Frame.flat]) hA.contDiffOn).2.1 (R • x) (smul_ne_zero hR hx) i j
  rw [zero_add, h, fderiv_quaternionNegInv_smul hR, quaternionNegInv_smul]
  simp [rescaledNegInvPullbackFieldStrength, matrixEntry, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  congr 1; field_simp

end FieldStrengthDecayAtInfinity
end MonopoleEquations
