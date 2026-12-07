import MonopoleEquations.WeightedAnalysis.InnerDiskAdjointModel
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InnerDiskCoercivity
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem adjoint_one_eq_comp_adjoint_zero {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (γ : Fin 2 → W →L[ℝ] W')
    (γs : Fin 2 → W' →L[ℝ] W) (hadj : ∀ i, IsAdjointPair (γ i) (γs i)) (hγ1 : γ 1 = -γ 0 ∘L J) :
    γs 1 = J ∘L γs 0 := by
  ext w
  apply ext_inner_left ℝ
  intro v
  rw [← hadj 1 v w, hγ1]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, inner_neg_left]
  rw [hadj 0, inner_apply_left_eq_neg_of_skew hJ, neg_neg]

theorem isOrthonormalAnticommuting_of_eq_neg_comp {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) (γ : Fin 2 → W →L[ℝ] W')
    (gs : W' →L[ℝ] W) (hadj : IsAdjointPair (γ 0) gs) (h00 : gs ∘L γ 0 = 1) (hγ1 : γ 1 = -γ 0 ∘L J) :
    IsOrthonormalAnticommuting γ := by
  intro i j v w
  have e00 := inner_apply_apply_of_adjoint_comp_eq_one hadj h00
  fin_cases i <;> fin_cases j <;>
    simp [hγ1, e00, apply_apply_eq_neg_of_comp_self_eq_neg_one hsq, inner_apply_left_eq_neg_of_skew hJ, inner_neg_left, inner_neg_right] <;> ring

theorem isOrthonormalAnticommuting_neg_adjoint {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) (g : W →L[ℝ] W')
    (γs : Fin 2 → W' →L[ℝ] W) (hadj : IsAdjointPair g (γs 0)) (h00 : g ∘L γs 0 = 1)
    (hs1 : γs 1 = J ∘L γs 0) : IsOrthonormalAnticommuting (fun i => -γs i) := by
  intro i j v w
  have e00 := inner_adjoint_apply_of_comp_adjoint_eq_one hadj h00
  fin_cases i <;> fin_cases j <;>
    simp [hs1, e00, apply_apply_eq_neg_of_comp_self_eq_neg_one hsq, inner_apply_left_eq_neg_of_skew hJ, inner_neg_left, inner_neg_right] <;> ring

theorem apply_inverse_eq_neg_inverse_apply {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {g : W →L[ℝ] W'} {gs : W' →L[ℝ] W}
    (hγσ : g ∘L σ = -σ' ∘L g) (h00 : gs ∘L g = 1) (h00' : g ∘L gs = 1) (w : W') :
    σ (gs w) = -gs (σ' w) := by
  have a := congrArg (fun T => T (gs w)) hγσ
  have b := congrArg (fun T => T (σ (gs w))) h00
  have c := congrArg (fun T => T w) h00'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.one_apply] at a b c
  rw [c] at a
  rw [← b, a, map_neg]

end

theorem isScaledDerivBounded_cosArg_sinArg (hW : ScaleFunctionsProperties) : IsScaledDerivBounded 0 cosArg ∧ IsScaledDerivBounded 0 sinArg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, h14⟩ := hW
  exact ⟨h13, h14⟩

theorem isScaledDerivBounded_fderiv_lengthScale (hW : ScaleFunctionsProperties) : IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) ∧
    IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) ∧ ∀ z, 1 ≤ slowWeight z := by
  obtain ⟨-, -, h3, -, -, -, -, h8, h9, -⟩ := hW
  exact ⟨h8, h9, fun z => (h3 z).2.2.1⟩

theorem isScaledDerivBounded_smul_const (hT : ScaledDerivBoundedCalculus) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : ℂ → ℝ} (hg : IsScaledDerivBounded 0 g) (K : A) : IsScaledDerivBounded 0 (fun z => g z • K) := by
  have := (hT ℝ A ℝ).2.2.2.2.1 ((ContinuousLinearMap.id ℝ ℝ).smulRight K) 0 g hg
  simpa using this

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem isScaledDerivBounded_comp_angularRotation_comp (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (γ0 : W →L[ℝ] W') (J Λ : W →L[ℝ] W) :
    IsScaledDerivBounded 0 (fun z => γ0 ∘L angularRotation J z ∘L Λ) := by
  obtain ⟨hc, hs⟩ := isScaledDerivBounded_cosArg_sinArg hW
  have := (isScaledDerivBounded_smul_const hT hc (γ0 ∘L Λ)).add (isScaledDerivBounded_smul_const hT hs (-(γ0 ∘L J ∘L Λ)))
  convert this using 1
  funext z; ext w
  simp [angularRotation, cosArg, sinArg, sub_eq_add_neg]

theorem isScaledDerivBounded_adjointZeroOrderModel (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (J Λ : W →L[ℝ] W) (γs : Fin 2 → W' →L[ℝ] W) :
    IsScaledDerivBounded 0 (adjointZeroOrderModel J Λ γs) := by
  obtain ⟨hc, hs⟩ := isScaledDerivBounded_cosArg_sinArg hW
  obtain ⟨h8, -, -⟩ := isScaledDerivBounded_fderiv_lengthScale hW
  have lin := (hT (ℂ →L[ℝ] ℝ) (W' →L[ℝ] W) ℝ).2.2.2.2.1
  have t0 := lin ((ContinuousLinearMap.apply ℝ ℝ (coordDirection 0)).smulRight (γs 0)) 0 _ h8
  have t1 := lin ((ContinuousLinearMap.apply ℝ ℝ (coordDirection 1)).smulRight (γs 1)) 0 _ h8
  have := ((isScaledDerivBounded_smul_const hT hc (Λ ∘L γs 0)).add (isScaledDerivBounded_smul_const hT hs (Λ ∘L J ∘L γs 0))).add (t0.add t1)
  convert this using 1
  funext z; ext w
  simp [adjointZeroOrderModel, Fin.sum_univ_two]

theorem isScaledDerivBounded_adjointZerothOrderTerm (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W)
    (hBs : IsScaledDerivBounded 0 Bs) : IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) := by
  obtain ⟨h8, h9, -⟩ := isScaledDerivBounded_fderiv_lengthScale hW
  have h4 := ((hT (ℂ →L[ℝ] ℝ) ℝ ℝ).2.2.2.1 0 _ h9).2.2.2.1 (-1)
  have h4' : IsScaledDerivBounded 0 (fun z => slowWeight z ^ (-1 : ℝ) • (lengthScale z • fderiv ℝ slowWeight z)) :=
    (hT (ℂ →L[ℝ] ℝ) ℝ ℝ).2.1 _ _ _ (by norm_num) h4
  have lin := (hT (ℂ →L[ℝ] ℝ) (W' →L[ℝ] W) ℝ).2.2.2.2.1
  have t0 := lin ((ContinuousLinearMap.apply ℝ ℝ (coordDirection 0)).smulRight (γs 0)) 0 _ h8
  have t1 := lin ((ContinuousLinearMap.apply ℝ ℝ (coordDirection 1)).smulRight (γs 1)) 0 _ h8
  have u0 := lin ((ContinuousLinearMap.apply ℝ ℝ (coordDirection 0)).smulRight (γs 0)) 0 _ h4'
  have u1 := lin ((ContinuousLinearMap.apply ℝ ℝ (coordDirection 1)).smulRight (γs 1)) 0 _ h4'
  have := (hBs.add (t0.add t1)).add ((u0.add u1).smul (-1))
  convert this using 1
  funext z
  simp only [adjointZerothOrderTerm, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Real.rpow_neg_one]
  module

theorem rotatedSection_mem_rapidEquivariantSubmodule (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) {σ J : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (gs : W' →L[ℝ] W)
    (hσJ : σ ∘L J = J ∘L σ) (hσγ : ∀ w, σ (gs w) = -gs (σ' w)) :
    ∀ f ∈ rapidEquivariantSubmodule σ', rotatedSection J gs f ∈ rapidEquivariantSubmodule σ := by
  intro f hf
  obtain ⟨hr, h0, he⟩ := hf
  obtain ⟨hc, hs⟩ := isScaledDerivBounded_cosArg_sinArg hW
  have hσJ' : ∀ x, σ (J x) = J (σ x) := fun x => by
    simpa using congrArg (fun T => T x) hσJ
  refine ⟨fun p => ?_, ?_, fun z => ?_⟩
  · have bil := (hT ℝ W' W).2.2.2.2.2.1
    have t1 := bil ((ContinuousLinearMap.id ℝ ℝ).smulRight gs) 0 p cosArg f hc (hr p)
    have t2 := bil ((ContinuousLinearMap.id ℝ ℝ).smulRight (J ∘L gs)) 0 p sinArg f hs (hr p)
    rw [zero_add] at t1 t2
    convert t1.add t2 using 1
    funext z
    simp [rotatedSection]
  · simp [rotatedSection, h0]
  · unfold rotatedSection
    rw [cosArg_neg, sinArg_neg, he z]
    simp only [map_add, map_smul, neg_smul, map_neg, hσJ', hσγ, smul_neg, neg_neg]

end
end InnerDiskCoercivity
end MonopoleEquations
