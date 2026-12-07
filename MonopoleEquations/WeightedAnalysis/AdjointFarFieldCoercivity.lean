import MonopoleEquations.WeightedAnalysis.SmallAtInfinity
open scoped Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace FarFieldCoercivity
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem norm_coordDirection (i : Fin 2) : ‖coordDirection i‖ = 1 := by
  fin_cases i <;> simp [coordDirection]

theorem slowWeight_pos [Fact ScaleFunctionsProperties] (z : ℂ) : 0 < slowWeight z :=
  lt_of_lt_of_le one_pos ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1

theorem fderiv_lengthScale_outsideUnitDisk [Fact ScaleFunctionsProperties] {z : ℂ} (hz : z ∈ outsideUnitDisk) : fderiv ℝ lengthScale z = 0 := by
  have hO : IsOpen outsideUnitDisk := isOpen_lt continuous_const continuous_norm
  have h : lengthScale =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds hz] with w hw
    exact (((Fact.out : ScaleFunctionsProperties).2.2.1 w).2.2.2.2.2.2 (le_of_lt hw)).1
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

def adjointCoefficient (i : Fin 2) (z : ℂ) : ℝ := fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z

theorem isScaledDerivBounded_adjointCoefficient [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (i : Fin 2) : IsScaledDerivBounded 0 (adjointCoefficient i) := by
  have h8 : IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.1
  have h9 : IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.1
  have a1 := isScaledDerivBounded_clm_apply (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)) h8
  have a2 := isScaledDerivBounded_slowWeight_rpow_smul (isScaledDerivBounded_clm_apply (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)) h9) (-1)
  rw [add_zero] at a2
  have a3 := a1.add ((isScaledDerivBounded_mono (by norm_num) a2).smul (-1))
  refine isScaledDerivBounded_congr a3 fun z _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul, adjointCoefficient, Real.rpow_neg_one]
  ring

theorem smallAtInfinityOn_adjointCoefficient [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (i : Fin 2) : SmallAtInfinityOn outsideUnitDisk (adjointCoefficient i) := by
  have h9 : IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.1
  have a2 := isScaledDerivBounded_slowWeight_rpow_smul h9 (-1)
  rw [add_zero] at a2
  refine smallAtInfinityOn_of_norm_le (smallAtInfinityOn_of_isScaledDerivBounded outsideUnitDisk a2) fun z _ hF => ?_
  have hρ := slowWeight_pos z
  have hX : |lengthScale z * fderiv ℝ slowWeight z (coordDirection i)| ≤ ‖lengthScale z • fderiv ℝ slowWeight z‖ := by
    have := (lengthScale z • fderiv ℝ slowWeight z).le_opNorm (coordDirection i)
    rw [norm_coordDirection, mul_one, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this
    exact this
  simp only [adjointCoefficient, fderiv_lengthScale_outsideUnitDisk hF, ContinuousLinearMap.zero_apply]
  calc ‖(0 : ℝ) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z‖ = |lengthScale z * fderiv ℝ slowWeight z (coordDirection i)| / slowWeight z := by
        rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hρ]
    _ ≤ ‖lengthScale z • fderiv ℝ slowWeight z‖ / slowWeight z := div_le_div_of_nonneg_right hX hρ.le
    _ = ‖slowWeight z ^ (-1 : ℝ) • (lengthScale z • fderiv ℝ slowWeight z)‖ := by
        rw [Real.rpow_neg_one, norm_smul ((slowWeight z)⁻¹), Real.norm_eq_abs ((slowWeight z)⁻¹), abs_inv, abs_of_pos hρ,
          div_eq_inv_mul]

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem adjointZerothOrderTerm_eq (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W) (z : ℂ) :
    adjointZerothOrderTerm γs Bs z = Bs z + (adjointCoefficient 0 z • γs 0 + adjointCoefficient 1 z • γs 1) := by
  simp [adjointZerothOrderTerm, adjointCoefficient, Fin.sum_univ_two]

theorem isScaledDerivBounded_adjointZerothOrderTerm [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (γs : Fin 2 → W' →L[ℝ] W) {Bs : ℂ → W' →L[ℝ] W}
    (h : IsScaledDerivBounded 0 Bs) : IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) := by
  have t : ∀ i, IsScaledDerivBounded 0 (fun z => adjointCoefficient i z • γs i) := fun i =>
    isScaledDerivBounded_clm_apply ((ContinuousLinearMap.id ℝ ℝ).smulRight (γs i)) (isScaledDerivBounded_adjointCoefficient i)
  refine isScaledDerivBounded_congr (h.add ((t 0).add (t 1))) fun z _ => ?_
  rw [adjointZerothOrderTerm_eq]; rfl

theorem smallAtInfinityOn_adjointCoefficient_smul_add [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (γs : Fin 2 → W' →L[ℝ] W) :
    SmallAtInfinityOn outsideUnitDisk (fun z => adjointCoefficient 0 z • γs 0 + adjointCoefficient 1 z • γs 1) :=
  smallAtInfinityOn_add (smallAtInfinityOn_smul_const (smallAtInfinityOn_adjointCoefficient 0) _) (smallAtInfinityOn_smul_const (smallAtInfinityOn_adjointCoefficient 1) _)
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem adjoint_isCoerciveOn_outsideUnitDisk [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CoerciveOutsideUnitDisk] [Fact CoerciveGluingPerturbation] (σ' : W' →L[ℝ] W')
    (γs : Fin 2 → W' →L[ℝ] W) (M : W →L[ℝ] W') (P B : ℂ → W →L[ℝ] W') (θ : ℝ) (hB : IsScaledDerivBounded 0 B)
    (hP : IsScaledDerivBounded 0 P) (hinj : Function.Injective (ContinuousLinearMap.adjoint (𝕜 := ℝ) M))
    (hsym : ∀ i v w, ⟪γs i v, ContinuousLinearMap.adjoint (𝕜 := ℝ) M w⟫
      = ⟪γs i w, ContinuousLinearMap.adjoint (𝕜 := ℝ) M v⟫)
    (hfa : ∀ z ∈ outsideUnitDisk, ∀ w, ⟪ContinuousLinearMap.adjoint (𝕜 := ℝ) (P z) w,
      ContinuousLinearMap.adjoint (𝕜 := ℝ) M w⟫ = 0)
    (hf : SmallAtInfinityOn outsideUnitDisk (fun z => B z - (M + θ • P z))) :
    IsCoerciveOn outsideUnitDisk σ' (fun i => -γs i) (adjointZerothOrderTerm γs fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (B z)) := by
  have tmA : IsScaledDerivBounded 0 (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) M
      + θ • ContinuousLinearMap.adjoint (𝕜 := ℝ) (P z)) :=
    (isScaledDerivBounded_const (ContinuousLinearMap.adjoint (𝕜 := ℝ) M)).add ((isScaledDerivBounded_adjoint hP).smul θ)
  have c0 := (Fact.out : CoerciveOutsideUnitDisk) W' W σ' (fun i => -γs i)
    (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) M + θ • ContinuousLinearMap.adjoint (𝕜 := ℝ) (P z))
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) M) tmA hinj
    (fun i v w => by
      simp only [ContinuousLinearMap.neg_apply, inner_neg_left]
      rw [hsym i v w])
    (fun z hz v => by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        add_sub_cancel_left, real_inner_smul_left, hfa z hz v, mul_zero])
  refine ((Fact.out : CoerciveGluingPerturbation) W' W σ' _ _ tmA).2 outsideUnitDisk _ (isScaledDerivBounded_adjointZerothOrderTerm γs (isScaledDerivBounded_adjoint hB)) ?_ c0
  have hs : SmallAtInfinityOn outsideUnitDisk (fun z => adjointCLM (B z - (M + θ • P z)) + (adjointCoefficient 0 z • γs 0 + adjointCoefficient 1 z • γs 1)) :=
    smallAtInfinityOn_add (smallAtInfinityOn_of_norm_le hf fun z _ _ => by rw [adjointCLM_apply, norm_adjoint]) (smallAtInfinityOn_adjointCoefficient_smul_add γs)
  refine smallAtInfinityOn_of_norm_le hs fun z _ _ => le_of_eq ?_
  rw [norm_sub_rev, adjointZerothOrderTerm_eq]
  exact congrArg norm (adjoint_add_sub_eq_adjointCLM_sub _ _ _ _ _)
end

end FarFieldCoercivity
end MonopoleEquations
