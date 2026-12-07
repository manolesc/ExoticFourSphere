import MonopoleEquations.WeightedAnalysis.FirstOrderOperatorBounds
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderOperator
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem differentiableAt_slowWeight [Fact ScaleFunctionsProperties] {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ slowWeight z := differentiableAt_of_contDiffOn_puncturedPlane isWeight_slowWeight.contDiffOn hz
theorem differentiableAt_lengthScale [Fact ScaleFunctionsProperties] {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ lengthScale z := differentiableAt_of_contDiffOn_puncturedPlane isWeight_lengthScale.contDiffOn hz

theorem fderiv_slowWeight_mul_inner_div_lengthScale [Fact ScaleFunctionsProperties] (Γ : W →L[ℝ] W') {u : ℂ → W} {v : ℂ → W'} {z : ℂ} (hz : z ∈ originComplement)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (e : ℂ) :
    fderiv ℝ (fun w => slowWeight w * ⟪Γ (u w), v w⟫ / lengthScale w) z e =
      fderiv ℝ slowWeight z e * ⟪Γ (u z), v z⟫ / lengthScale z +
      slowWeight z * (⟪Γ (u z), fderiv ℝ v z e⟫ + ⟪Γ (fderiv ℝ u z e), v z⟫) / lengthScale z -
      slowWeight z * ⟪Γ (u z), v z⟫ * fderiv ℝ lengthScale z e / lengthScale z ^ 2 := by
  have hΓu : HasFDerivAt (fun w => Γ (u w)) (Γ.comp (fderiv ℝ u z)) z :=
    Γ.hasFDerivAt.comp z hu.hasFDerivAt
  have hh : DifferentiableAt ℝ (fun w => ⟪Γ (u w), v w⟫) z := hΓu.differentiableAt.inner ℝ hv
  have hne : lengthScale z ≠ 0 := (lengthScale_pos z).ne'
  have H2 : HasFDerivAt (fun w => (lengthScale w)⁻¹) ((fderiv ℝ (fun x : ℝ => x⁻¹) (lengthScale z)).comp (fderiv ℝ lengthScale z)) z :=
    (hasFDerivAt_inv hne).differentiableAt.hasFDerivAt.comp z (differentiableAt_lengthScale hz).hasFDerivAt
  have hfun : (fun w => slowWeight w * ⟪Γ (u w), v w⟫ / lengthScale w) =
      (slowWeight * fun w => ⟪Γ (u w), v w⟫) * fun w => (lengthScale w)⁻¹ := by
    funext w; simp [div_eq_mul_inv]
  rw [hfun, (((differentiableAt_slowWeight hz).hasFDerivAt.mul hh.hasFDerivAt).mul H2).fderiv]
  have hi := fderiv_inner_apply ℝ hΓu.differentiableAt hv e
  rw [hΓu.fderiv] at hi
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    Pi.mul_apply, smul_eq_mul, hi, fderiv_inv, ContinuousLinearMap.toSpanSingleton_apply]
  field_simp
  ring

theorem isRapidlyDecaying_slowWeight_smul [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => slowWeight z • f z := fun r => by
  have := isScaledDerivBounded_slowWeight_rpow_smul (hf (r - 1)) 1
  rw [show (1 : ℝ) + (r - 1) = r by ring] at this
  exact isScaledDerivBounded_of_eqOn this fun z _ => by simp

theorem isScaledDerivBounded_adjointZerothOrderTerm [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] (γs : Fin 2 → W' →L[ℝ] W)
    (Bs : ℂ → W' →L[ℝ] W) (hBs : IsScaledDerivBounded 0 Bs) : IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) := by
  have hc : ∀ i, IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) :=
    fun i => by
      have t1 := isScaledDerivBounded_clm_apply (ContinuousLinearMap.apply ℝ ℝ (coordDirection i)) isScaledDerivBounded_fderiv_lengthScale
      have t2 := (Fact.out : WeightClassProperties).2.2.2.2.2.1 slowWeight isWeight_slowWeight i
      exact isScaledDerivBounded_of_eqOn (t1.add (t2.smul (-1))) fun z _ => by
        simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]; ring
  have ht : ∀ i, IsScaledDerivBounded 0 (fun z => (fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i) :=
    fun i => isScaledDerivBounded_of_eqOn (isScaledDerivBounded_clm_apply (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (γs i)) (hc i))
      fun z _ => by simp
  exact isScaledDerivBounded_of_eqOn ((hBs.add (ht 0)).add (ht 1)) fun z _ => by
    simp [adjointZerothOrderTerm, Fin.sum_univ_two, add_assoc]

theorem inner_firstOrderOperator_sub_inner_adjoint_eq_sum_fderiv [Fact ScaleFunctionsProperties] (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W) (B : ℂ → W →L[ℝ] W')
    (Bs : ℂ → W' →L[ℝ] W) (hγ : ∀ i, IsAdjointPair (γ i) (γs i)) {z : ℂ} (hz : z ∈ originComplement) (hB : IsAdjointPair (B z) (Bs z))
    {u : ℂ → W} {v : ℂ → W'} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    ⟪slowWeight z • firstOrderOperator γ B u z, v z⟫ / lengthScale z ^ 2 - ⟪u z, slowWeight z • firstOrderOperator (fun i => -γs i) (adjointZerothOrderTerm γs Bs) v z⟫ / lengthScale z ^ 2 =
      ∑ i, fderiv ℝ (fun w => slowWeight w * ⟪γ i (u w), v w⟫ / lengthScale w) z (coordDirection i) := by
  have a : ∀ i x y, ⟪x, γs i y⟫ = ⟪γ i x, y⟫ := fun i x y => (hγ i x y).symm
  have b : ∀ x y, ⟪x, Bs z y⟫ = ⟪B z x, y⟫ := fun x y => (hB x y).symm
  have hne : lengthScale z ≠ 0 := (lengthScale_pos z).ne'
  have hrne : slowWeight z ≠ 0 := (slowWeight_pos z).ne'
  simp only [fderiv_slowWeight_mul_inner_div_lengthScale (γ _) hz hu hv, firstOrderOperator, adjointZerothOrderTerm, Fin.sum_univ_two, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, inner_neg_right,
    a, b, Fin.sum_univ_two, RCLike.conj_to_real]
  field_simp
  ring

theorem inner_zero_apply_eq_inner_adjoint_of_representsFirstOrderOperator [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] {σ : W →L[ℝ] W}
    {σ' : W' →L[ℝ] W'} {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} (hs : IsStandardScale s) (hs' : IsStandardScale s')
    (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (Ps : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ) (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (B : ℂ → W →L[ℝ] W') (Bs : ℂ → W' →L[ℝ] W) (hBs : IsScaledDerivBounded 0 Bs) (hγ : ∀ i, IsAdjointPair (γ i) (γs i))
    (hA : ∀ z ∈ originComplement, IsAdjointPair (B z) (Bs z)) (hP : RepresentsFirstOrderOperator P γ B) (hPs : RepresentsFirstOrderOperator Ps (fun i => -γs i) (adjointZerothOrderTerm γs Bs)) :
    IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) ∧ ∀ u v, s'.innerForm 0 (P u) v = s.innerForm 0 u (Ps v) := by
  refine ⟨isScaledDerivBounded_adjointZerothOrderTerm γs Bs hBs, fun u v => ?_⟩
  rw [hs'.inner_zero_eq_integral, hs.inner_zero_eq_integral]
  have hI1 := integrable_inner_div_lengthScale_sq (rapidEquivariantSubmodule_isRapidlyDecaying (P u)) (rapidEquivariantSubmodule_isRapidlyDecaying v)
  have hI2 := integrable_inner_div_lengthScale_sq (rapidEquivariantSubmodule_isRapidlyDecaying u) (rapidEquivariantSubmodule_isRapidlyDecaying (Ps v))
  set g : Fin 2 → ℂ → ℝ := fun i w => slowWeight w * ⟪γ i (u.1 w), v.1 w⟫ / lengthScale w with hgdef
  have hg : ∀ i, IsRapidlyDecaying (fun z => lengthScale z * g i z) := fun i => by
    have := isRapidlyDecaying_slowWeight_smul (isRapidlyDecaying_bilinear_of_isScaledDerivBounded ((innerSL ℝ).comp (γ i)) (rapidEquivariantSubmodule_isRapidlyDecaying u 0) (rapidEquivariantSubmodule_isRapidlyDecaying v))
    refine fun r => isScaledDerivBounded_of_eqOn (this r) fun z _ => ?_
    have := (lengthScale_pos z).ne'
    simp only [hgdef, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
  have hD := (Fact.out : IntegralDerivVanishes).1
  rw [← sub_eq_zero, ← integral_sub hI1 hI2]
  rw [integral_congr_ae (g := fun z => ∑ i, fderiv ℝ (g i) z (coordDirection i)) ?_]
  · rw [integral_finset_sum _ (fun i _ => (hD (g i) (coordDirection i) (hg i)).1)]
    exact Finset.sum_eq_zero fun i _ => (hD (g i) (coordDirection i) (hg i)).2
  · filter_upwards [ae_ne_zero] with z hz
    rw [hP u z hz, hPs v z hz]
    exact inner_firstOrderOperator_sub_inner_adjoint_eq_sum_fderiv γ γs B Bs hγ hz (hA z hz) (differentiableAt_of_contDiffOn_puncturedPlane (rapidEquivariantSubmodule_contDiffOn u) hz) (differentiableAt_of_contDiffOn_puncturedPlane (rapidEquivariantSubmodule_contDiffOn v) hz)

end WeightedFirstOrderOperator
end MonopoleEquations
