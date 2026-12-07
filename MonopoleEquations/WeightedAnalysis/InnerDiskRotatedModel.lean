import MonopoleEquations.WeightedAnalysis.InnerDiskPolarCoordinates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InnerDiskCoercivity
open WeightedPuncturedPlane

theorem clm_apply_eq_re_smul_add_im_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (D : ℂ →L[ℝ] A) (z : ℂ) :
    D z = z.re • D 1 + z.im • D Complex.I ∧
      D (Complex.I * z) = (-z.im) • D 1 + z.re • D Complex.I := by
  constructor
  · rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp
  · rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp

theorem cosArg_mul_re_add_sinArg_mul_im {z : ℂ} (hz : z ≠ 0) :
    cosArg z * z.re + sinArg z * z.im = ‖z‖ ∧ cosArg z * z.im - sinArg z * z.re = 0 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  unfold cosArg sinArg
  constructor
  · field_simp; nlinarith
  · field_simp; ring

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem norm_smul_add_comp_angularRotation_eq (γ0 : W →L[ℝ] W') (J Λ : W →L[ℝ] W) (hsq : J ∘L J = -1) (D : ℂ →L[ℝ] W) (x : W)
    {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ • (γ0 (D (coordDirection 0)) + (-γ0 ∘L J) (D (coordDirection 1))) + (γ0 ∘L angularRotation J z ∘L Λ) x =
      γ0 (angularRotation J z ((1 : ℝ) • D z - J (D (Complex.I * z)) + Λ x)) := by
  obtain ⟨e1, e2⟩ := clm_apply_eq_re_smul_add_im_smul D z
  obtain ⟨h1, h2⟩ := cosArg_mul_re_add_sinArg_mul_im hz
  rw [e1, e2]
  simp only [coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, angularRotation_apply, map_add, map_sub, map_smul, map_neg, apply_apply_eq_neg_of_comp_self_eq_neg_one hsq, one_smul]
  linear_combination (norm := module) h1 • γ0 (J (D Complex.I)) - h1 • γ0 (D 1) -
    h2 • γ0 (D Complex.I) - h2 • γ0 (J (D 1))

theorem firstOrderOperator_rotatedModel_eq (hW : ScaleFunctionsProperties) {J Λ : W →L[ℝ] W} (hsq : J ∘L J = -1) (γ : Fin 2 → W →L[ℝ] W')
    (hγ1 : γ 1 = -γ 0 ∘L J) (f : ℂ → W) {z : ℂ} (hz : z ≠ 0) (h2 : ‖z‖ ≤ 1 / 2) :
    firstOrderOperator γ (fun z => γ 0 ∘L angularRotation J z ∘L Λ) f z =
      γ 0 (angularRotation J z ((1 : ℝ) • fderiv ℝ f z z - J (fderiv ℝ f z (Complex.I * z)) + Λ (f z))) := by
  unfold firstOrderOperator
  rw [lengthScale_eq_norm hW z hz h2, Fin.sum_univ_two, hγ1]
  exact norm_smul_add_comp_angularRotation_eq (γ 0) J Λ hsq (fderiv ℝ f z) (f z) hz

theorem isCoerciveOn_innerDisk_rotatedModel (hW : ScaleFunctionsProperties) (hC : CylinderModelCoercive) [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (σ J Λ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (gs : W' →L[ℝ] W) (hT : IsNondegenerateCylinderModel σ J Λ)
    (hadj : IsAdjointPair (γ 0) gs) (h00 : gs ∘L γ 0 = 1) (hγ1 : γ 1 = -γ 0 ∘L J) :
    IsCoerciveOn innerDisk σ γ (fun z => γ 0 ∘L angularRotation J z ∘L Λ) := by
  obtain ⟨c, hc, H⟩ := hC W σ J Λ hT
  refine ⟨0, c, hc, fun f hf hs => ?_⟩
  have hsT : ∀ z, f z ≠ 0 → z ∈ innerDisk := fun z h => (hs z h).2
  have hv : ∀ z, 1 / 2 ≤ ‖z‖ → f z = 0 := fun z h => by
    by_contra h'
    have := hsT z h'
    simp only [innerDisk, Set.mem_setOf_eq] at this
    linarith
  have := H 1 f hf hv
  rwa [weightedNormSq_zero_zero_congr_norm (firstOrderOperator γ _ f)
    (fun z => (1 : ℝ) • fderiv ℝ f z z - J (fderiv ℝ f z (Complex.I * z)) + Λ (f z)) ?_]
  intro z hz
  by_cases h2 : ‖z‖ ≤ 1 / 2
  · rw [firstOrderOperator_rotatedModel_eq hW hT.comp_self_eq_neg_one γ hγ1 f hz h2, norm_eq_of_inner_self_eq (inner_apply_apply_of_adjoint_comp_eq_one hadj h00 _ _), norm_angularRotation_apply hT.isAdjointPair_neg hT.comp_self_eq_neg_one hz]
  · obtain ⟨h0, hd⟩ := eq_zero_and_fderiv_eq_zero_of_support_subset_innerDisk hsT (show 1 / 4 < ‖z‖ by linarith)
    simp [firstOrderOperator, h0, hd]

end
end InnerDiskCoercivity
end MonopoleEquations
