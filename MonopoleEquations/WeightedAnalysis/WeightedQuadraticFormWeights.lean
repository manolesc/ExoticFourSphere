import MonopoleEquations.WeightedAnalysis.WeightedQuadraticFormComponents
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations.WeightedQuadraticForm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  have := Real.one_le_cosh z.re; have := Real.one_le_cosh z.im
  unfold coshWeight; nlinarith
theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem isScaledDerivBoundedFamily_rpow_mul_inv_sqrt_coshWeight [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] (e : ℝ → ℝ) (he : ContDiff ℝ ∞ e)
    (he' : ∀ s, 1 / 10 ≤ e s) : IsScaledDerivBoundedFamily 0 (fun s z => doubledLengthScale z ^ e s * (√(coshWeight z))⁻¹) := by
  obtain ⟨-, hmul, hpow, hinv, -, -, -, -, -, -, -, hconst, hmulF, -, hellF, hTF⟩ := (Fact.out : WeightClassProperties)
  obtain ⟨hl1, hW1, -, -, -, hl1p, -⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hgeo, -, -, -, -, -, -, -, hpowb, -, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hsq : IsWeight (fun z => (√(coshWeight z))⁻¹) := by
    have h1 : IsWeight (fun z => coshWeight z ^ (1 / 2 : ℝ)) := hpow _ _ hW1
    have h2 : (fun z => coshWeight z ^ (1 / 2 : ℝ)) = fun z => √(coshWeight z) := funext fun z => (Real.sqrt_eq_rpow _).symm
    rw [h2] at h1; exact hinv _ h1
  have hF : IsWeightFamily (fun s z => doubledLengthScale z ^ e s * (√(coshWeight z))⁻¹) :=
    hmulF _ _ (hellF e he).2 (hconst _ hsq)
  have hl1le : ∀ z, 0 < doubledLengthScale z ∧ doubledLengthScale z ≤ 1 := fun z => ⟨(hl1p z).2.2.2.1, (hl1p z).2.2.2.2.1⟩
  have hsqle : ∀ z, 0 < (√(coshWeight z))⁻¹ ∧ (√(coshWeight z))⁻¹ ≤ 1 := fun z => by
    have h1 : 1 ≤ √(coshWeight z) := by rw [Real.one_le_sqrt]; exact one_le_coshWeight z
    exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ h1⟩
  refine hTF _ (fun z => doubledLengthScale z ^ (1 / 10 : ℝ) * (√(coshWeight z))⁻¹) 0 hF
    (fun z _ => mul_pos (Real.rpow_pos_of_pos (hl1le z).1 _) (hsqle z).1) ?_ ?_ ?_ ?_
  · intro T; refine ⟨1, fun t _ z _ => ?_⟩
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (hl1le z).1 (hl1le z).2 (he' t))
      (hsqle z).1.le
  · intro q
    obtain ⟨C, hC⟩ := hpowb (1 / 10) (by norm_num) q
    refine ⟨4 ^ (1 / 10 : ℝ) * C, fun z hz hz1 => ?_⟩
    have hl : doubledLengthScale z ≤ 4 * ‖z‖ := by
      have h2 : (2 : ℂ) * z ∈ originComplement := by simpa [originComplement] using hz
      have := (hgeo _ h2).1
      simp only [doubledLengthScale]; rw [norm_mul] at this; norm_num at this; linarith
    have hr : doubledLengthScale z ^ (1 / 10 : ℝ) ≤ 4 ^ (1 / 10 : ℝ) * ‖z‖ ^ (1 / 10 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
      exact Real.rpow_le_rpow (hl1le z).1.le hl (by norm_num)
    have h4 : 0 ≤ (4 : ℝ) ^ (1 / 10 : ℝ) := by positivity
    calc doubledLengthScale z ^ (1 / 10 : ℝ) * (√(coshWeight z))⁻¹ ≤ doubledLengthScale z ^ (1 / 10 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hsqle z).2 (Real.rpow_nonneg (hl1le z).1.le _)
      _ ≤ 4 ^ (1 / 10 : ℝ) * ‖z‖ ^ (1 / 10 : ℝ) := by rw [mul_one]; exact hr
      _ ≤ 4 ^ (1 / 10 : ℝ) * (C * slowWeight z ^ q) := mul_le_mul_of_nonneg_left (hC z hz hz1) h4
      _ = _ := by ring
  · refine ⟨1, fun z _ => ?_⟩
    rw [Real.rpow_zero, mul_one]
    calc doubledLengthScale z ^ (1 / 10 : ℝ) * (√(coshWeight z))⁻¹ ≤ 1 * 1 :=
          mul_le_mul (Real.rpow_le_one (hl1le z).1.le (hl1le z).2 (by norm_num)) (hsqle z).2 (hsqle z).1.le
            zero_le_one
      _ = 1 := one_mul 1
  · intro t t' z hz
    have : doubledLengthScale z = 1 := (hl1p z).2.2.2.2.2.1 (by linarith)
    simp [this]

def dualWeightExponent (D : CouplingPath) (k : Fin 3) (s : ℝ) : ℝ := ![-(1 / 10), 1 / 10 - D.coneExponentAt s, -(D.coneExponentAt s / 2)] k
def weightExponent (D : CouplingPath) (i : Fin 3) (s : ℝ) : ℝ := ![1 / 10, D.coneExponentAt s - 1 / 10, D.coneExponentAt s / 2] i
def dualWeightComponent (D : CouplingPath) (k : Fin 3) (s : ℝ) (z : ℂ) : ℝ := ![D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z, D.spinorDualWeight s z] k
def weightComponent (D : CouplingPath) (i : Fin 3) (s : ℝ) (z : ℂ) : ℝ := ![D.baseConnectionWeight s z, D.fiberConnectionWeight s z, D.spinorWeight s z] i
theorem dualWeightComponent_eq (D : CouplingPath) (k : Fin 3) (s : ℝ) (z : ℂ) : dualWeightComponent D k s z = D.commonDualWeight s z * doubledLengthScale z ^ dualWeightExponent D k s := by
  fin_cases k <;> rfl
theorem weightComponent_eq (D : CouplingPath) (i : Fin 3) (s : ℝ) (z : ℂ) : weightComponent D i s z = D.commonWeight s z * doubledLengthScale z ^ weightExponent D i s := by
  fin_cases i <;> rfl
theorem commonDualWeight_mul_commonWeight_mul_commonWeight [Fact ScaleFunctionsProperties] (D : CouplingPath) (s : ℝ) (z : ℂ) : D.commonDualWeight s z * D.commonWeight s z * D.commonWeight s z = (√(coshWeight z))⁻¹ := by
  obtain ⟨-, -, hg, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hr : 0 < slowWeight z := by linarith [(hg z).2.2.1]
  have hE : lengthScale z ^ (2 * D.coneExponentAt s) = lengthScale z ^ D.coneExponentAt s * lengthScale z ^ D.coneExponentAt s := by rw [two_mul, Real.rpow_add (lengthScale_pos z)]
  have hE0 : 0 < lengthScale z ^ D.coneExponentAt s := Real.rpow_pos_of_pos (lengthScale_pos z) _
  have hW : 0 < √(coshWeight z) := Real.sqrt_pos.2 (coshWeight_pos z)
  simp only [ModelDeformationComplex.CouplingPath.commonDualWeight, ModelDeformationComplex.CouplingPath.commonWeight, hE]
  field_simp
theorem dualWeightComponent_mul_weightComponent_mul_weightComponent [Fact ScaleFunctionsProperties] (D : CouplingPath) (k i j : Fin 3) (s : ℝ) (z : ℂ) :
    dualWeightComponent D k s z * weightComponent D i s z * weightComponent D j s z = doubledLengthScale z ^ (dualWeightExponent D k s + weightExponent D i s + weightExponent D j s) * (√(coshWeight z))⁻¹ := by
  have hl : 0 < doubledLengthScale z := Real.exp_pos _
  rw [dualWeightComponent_eq, weightComponent_eq, weightComponent_eq, Real.rpow_add hl, Real.rpow_add hl, ← commonDualWeight_mul_commonWeight_mul_commonWeight D s z]
  ring
def ExceptionalIndexTriple (k i j : Fin 3) : Prop :=
  (k = 1 ∧ i = 0 ∧ j = 0) ∨ (k = 1 ∧ i = 0 ∧ j = 2) ∨ (k = 1 ∧ i = 2 ∧ j = 0) ∨ (k = 2 ∧ i = 0 ∧ j = 0)
instance instDecidableExceptionalIndexTriple (k i j : Fin 3) : Decidable (ExceptionalIndexTriple k i j) := by unfold ExceptionalIndexTriple; infer_instance
theorem one_tenth_le_exponent_sum_of_not_exceptionalIndexTriple (D : CouplingPath) (s : ℝ) (h1 : 2 / 3 ≤ D.coneExponentAt s) (h2 : D.coneExponentAt s ≤ 1) (k i j : Fin 3) (hb : ¬ ExceptionalIndexTriple k i j) :
    1 / 10 ≤ dualWeightExponent D k s + weightExponent D i s + weightExponent D j s := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [ExceptionalIndexTriple, dualWeightExponent, weightExponent] at hb ⊢ <;> linarith
theorem one_tenth_le_exponent_sum_zero (D : CouplingPath) (s : ℝ) (h1 : 2 / 3 ≤ D.coneExponentAt s) (h2 : D.coneExponentAt s ≤ 1) (i j : Fin 3) :
    1 / 10 ≤ dualWeightExponent D 0 s + weightExponent D i s + weightExponent D j s := by
  fin_cases i <;> fin_cases j <;> simp [dualWeightExponent, weightExponent] <;> linarith
theorem contDiff_dualWeightExponent (D : CouplingPath) (hκ : ContDiff ℝ ∞ D.coneExponentAt) (k : Fin 3) : ContDiff ℝ ∞ (dualWeightExponent D k) := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const.sub hκ
  · exact (hκ.div_const 2).neg
theorem contDiff_weightExponent (D : CouplingPath) (hκ : ContDiff ℝ ∞ D.coneExponentAt) (i : Fin 3) : ContDiff ℝ ∞ (weightExponent D i) := by
  fin_cases i
  · exact contDiff_const
  · exact hκ.sub contDiff_const
  · exact hκ.div_const 2
theorem isScaledDerivBoundedFamily_weightComponent_product [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] (D : CouplingPath) (hD : D.IsAdmissible) (k i j : Fin 3)
    (h : ∀ s, 1 / 10 ≤ dualWeightExponent D k s + weightExponent D i s + weightExponent D j s) :
    IsScaledDerivBoundedFamily 0 (fun s z => dualWeightComponent D k s z * weightComponent D i s z * weightComponent D j s z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) ℝ ℝ ℝ
  obtain ⟨-, -, -, -, -, -, hMD⟩ := (Fact.out : WeightProperties)
  obtain ⟨hκ, -⟩ := hMD D hD
  have ht := isScaledDerivBoundedFamily_rpow_mul_inv_sqrt_coshWeight (fun s => dualWeightExponent D k s + weightExponent D i s + weightExponent D j s)
    (((contDiff_dualWeightExponent D hκ k).add (contDiff_weightExponent D hκ i)).add (contDiff_weightExponent D hκ j)) h
  exact (hF 0 _ ht).2.2.2.2.2.1 _ fun s z _ => (dualWeightComponent_mul_weightComponent_mul_weightComponent D k i j s z).symm
end MonopoleEquations.WeightedQuadraticForm
