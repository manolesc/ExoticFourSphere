import MonopoleEquations.WeightedAnalysis.InnerDiskRotatedModel
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InnerDiskCoercivity
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def rotatedSection (J : W →L[ℝ] W) (gs : W' →L[ℝ] W) (f : ℂ → W') (z : ℂ) : W :=
  cosArg z • gs (f z) + sinArg z • J (gs (f z))

def adjointZeroOrderModel (J Λ : W →L[ℝ] W) (γs : Fin 2 → W' →L[ℝ] W) (z : ℂ) : W' →L[ℝ] W :=
  Λ ∘L (cosArg z • (1 : W →L[ℝ] W) + sinArg z • J) ∘L γs 0 + ∑ i, fderiv ℝ lengthScale z (coordDirection i) • γs i

theorem fderiv_rotatedSection_apply (J : W →L[ℝ] W) (gs : W' →L[ℝ] W) {f : ℂ → W'} {z : ℂ} (hz : z ≠ 0)
    (hf : DifferentiableAt ℝ f z) (y : ℂ) :
    fderiv ℝ (rotatedSection J gs f) z y = fderiv ℝ cosArg z y • gs (f z) + cosArg z • gs (fderiv ℝ f z y) +
      (fderiv ℝ sinArg z y • J (gs (f z)) + sinArg z • J (gs (fderiv ℝ f z y))) := by
  have hu : HasFDerivAt (fun w => gs (f w)) (gs.comp (fderiv ℝ f z)) z :=
    gs.hasFDerivAt.comp z hf.hasFDerivAt
  have hJu : HasFDerivAt (fun w => J (gs (f w))) (J.comp (gs.comp (fderiv ℝ f z))) z :=
    J.hasFDerivAt.comp z hu
  have h := ((hasFDerivAt_cosArg z hz).differentiableAt.hasFDerivAt.smul hu).add
    ((hasFDerivAt_sinArg z hz).differentiableAt.hasFDerivAt.smul hJu)
  have e : rotatedSection J gs f = (cosArg • fun w => gs (f w)) + sinArg • fun w => J (gs (f w)) := rfl
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  abel

theorem adjoint_apply_eq_expansion (gs : W' →L[ℝ] W) (J Λ : W →L[ℝ] W) (hsq : J ∘L J = -1) (D : ℂ →L[ℝ] W') (x : W')
    {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ • (-gs (D (coordDirection 0)) + -(J ∘L gs) (D (coordDirection 1))) +
      (Λ ∘L (cosArg z • (1 : W →L[ℝ] W) + sinArg z • J) ∘L gs + (cosArg z • gs + sinArg z • (J ∘L gs))) x =
    (-1 : ℝ) • (cosArg z • gs (D z) + sinArg z • J (gs (D z))) -
      J ((-sinArg z) • gs x + cosArg z • gs (D (Complex.I * z)) + (cosArg z • J (gs x) +
        sinArg z • J (gs (D (Complex.I * z))))) + Λ (cosArg z • gs x + sinArg z • J (gs x)) := by
  obtain ⟨e1, e2⟩ := clm_apply_eq_re_smul_add_im_smul D z
  obtain ⟨h1, h2⟩ := cosArg_mul_re_add_sinArg_mul_im hz
  rw [e1, e2]
  simp only [coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    map_add, map_smul, apply_apply_eq_neg_of_comp_self_eq_neg_one hsq]
  linear_combination (norm := module) h1 • gs (D 1) + h2 • gs (D Complex.I) -
    h2 • J (gs (D 1)) + h1 • J (gs (D Complex.I))

theorem firstOrderOperator_neg_adjoint_eq_rotatedSection (hW : ScaleFunctionsProperties) {J Λ : W →L[ℝ] W} (hsq : J ∘L J = -1) (γs : Fin 2 → W' →L[ℝ] W)
    (hs1 : γs 1 = J ∘L γs 0) {f : ℂ → W'} {z : ℂ} (hz : z ≠ 0) (h2 : ‖z‖ < 1 / 2)
    (hf : DifferentiableAt ℝ f z) :
    firstOrderOperator (fun i => -γs i) (adjointZeroOrderModel J Λ γs) f z = (-1 : ℝ) • fderiv ℝ (rotatedSection J (γs 0) f) z z -
      J (fderiv ℝ (rotatedSection J (γs 0) f) z (Complex.I * z)) + Λ (rotatedSection J (γs 0) f z) := by
  obtain ⟨d0, d1⟩ := fderiv_lengthScale_coordDirection hW hz h2
  obtain ⟨c0, c1⟩ := fderiv_cosArg_apply_self_and_I_mul z hz
  obtain ⟨s0, s1⟩ := fderiv_sinArg_apply_self_and_I_mul z hz
  rw [fderiv_rotatedSection_apply J (γs 0) hz hf, fderiv_rotatedSection_apply J (γs 0) hz hf, c0, c1, s0, s1]
  unfold firstOrderOperator adjointZeroOrderModel
  simp only [Fin.sum_univ_two, ContinuousLinearMap.neg_apply]
  rw [lengthScale_eq_norm hW z hz h2.le, d0, d1, hs1]
  simp only [zero_smul, zero_add]
  have := adjoint_apply_eq_expansion (γs 0) J Λ hsq (fderiv ℝ f z) (f z) hz
  rw [this]
  rfl

theorem norm_rotatedSection {J : W →L[ℝ] W} (hJ : IsAdjointPair J (-J)) (hsq : J ∘L J = -1) {g : W →L[ℝ] W'}
    {gs : W' →L[ℝ] W} (hadj : IsAdjointPair g gs) (h : g ∘L gs = 1) (f : ℂ → W') {z : ℂ} (hz : z ≠ 0) :
    ‖rotatedSection J gs f z‖ = ‖f z‖ := by
  unfold rotatedSection
  rw [norm_smul_add_smul_apply_eq_of_sq_add_sq hJ hsq _ _ (cosArg_sq_add_sinArg_sq z hz), norm_eq_of_inner_self_eq (inner_adjoint_apply_of_comp_adjoint_eq_one hadj h _ _)]

theorem isCoerciveOn_innerDisk_adjointZeroOrderModel (hW : ScaleFunctionsProperties) (hC : CylinderModelCoercive) [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (σ J Λ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
    (hT : IsNondegenerateCylinderModel σ J Λ) (hadj : IsAdjointPair (γ 0) (γs 0)) (h00' : γ 0 ∘L γs 0 = 1)
    (hs1 : γs 1 = J ∘L γs 0) (hsec : ∀ f ∈ rapidEquivariantSubmodule σ', rotatedSection J (γs 0) f ∈ rapidEquivariantSubmodule σ) :
    IsCoerciveOn innerDisk σ' (fun i => -γs i) (adjointZeroOrderModel J Λ γs) := by
  obtain ⟨c, hc, H⟩ := hC W σ J Λ hT
  refine ⟨0, c, hc, fun f hf hs => ?_⟩
  have hsT : ∀ z, f z ≠ 0 → z ∈ innerDisk := fun z h => (hs z h).2
  have hvT : ∀ z, rotatedSection J (γs 0) f z ≠ 0 → z ∈ innerDisk := fun z h =>
    hsT z (fun h0 => h (by simp [rotatedSection, h0]))
  have hv : ∀ z, 1 / 2 ≤ ‖z‖ → rotatedSection J (γs 0) f z = 0 := fun z h => by
    by_contra h'
    have := hvT z h'
    simp only [innerDisk, Set.mem_setOf_eq] at this
    linarith
  have := H (-1) (rotatedSection J (γs 0) f) (hsec f hf) hv
  rw [weightedNormSq_zero_zero_congr_norm (rotatedSection J (γs 0) f) f (fun z hz => norm_rotatedSection hT.isAdjointPair_neg hT.comp_self_eq_neg_one hadj h00' f hz)] at this
  rwa [weightedNormSq_zero_zero_congr_norm (firstOrderOperator _ _ f) (fun z => (-1 : ℝ) • fderiv ℝ (rotatedSection J (γs 0) f) z z -
    J (fderiv ℝ (rotatedSection J (γs 0) f) z (Complex.I * z)) + Λ (rotatedSection J (γs 0) f z)) ?_]
  intro z hz
  by_cases h2 : ‖z‖ < 1 / 2
  · have hdf : DifferentiableAt ℝ f z :=
      (((hf.1 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds (show z ∈ originComplement from hz))).differentiableAt
        (by simp))
    rw [firstOrderOperator_neg_adjoint_eq_rotatedSection hW hT.comp_self_eq_neg_one γs hs1 hz h2 hdf]
  · obtain ⟨h0, hd⟩ := eq_zero_and_fderiv_eq_zero_of_support_subset_innerDisk hsT (show 1 / 4 < ‖z‖ by linarith)
    obtain ⟨hv0, hvd⟩ := eq_zero_and_fderiv_eq_zero_of_support_subset_innerDisk hvT (show 1 / 4 < ‖z‖ by linarith)
    simp [firstOrderOperator, h0, hd, hv0, hvd]

end
end InnerDiskCoercivity
end MonopoleEquations
