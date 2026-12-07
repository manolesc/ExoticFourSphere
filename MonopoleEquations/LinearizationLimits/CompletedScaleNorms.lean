import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace CompletedScaleNorms
open InnerProductScale
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem scaleInner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u :=
  (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem levelNorm_sq (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k u ^ 2 = σ.innerForm k u u :=
  Real.sq_sqrt (scaleInner_self_nonneg σ k u)

theorem norm_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 u

theorem inner_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.1 u v

theorem levelNorm_mono [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

theorem levelNorm_smul [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (c : ℝ) (u : S) :
    σ.levelNorm k (c • u) = |c| * σ.levelNorm k u := by
  rw [← norm_toCompletedLevel, ← norm_toCompletedLevel, map_smul, norm_smul, Real.norm_eq_abs]

theorem inner_le_levelNorm_mul_levelNorm [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (u v : S) : σ.innerForm 0 u v ≤ σ.levelNorm 0 u * σ.levelNorm 0 v := by
  rw [← inner_toCompletedLevel, ← norm_toCompletedLevel, ← norm_toCompletedLevel]; exact real_inner_le_norm _ _

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem exists_nonneg_bound_of_isBoundedLinear (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) : ∃ C, 0 ≤ C ∧ ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u := by
  obtain ⟨C, hC⟩ := h
  exact ⟨max C 0, le_max_right _ _, fun u =>
    (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg σ j u))⟩

theorem isBoundedLinear_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) : σ.IsBoundedLinear σ' j k 0 :=
  ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩

theorem isBoundedLinear_smul_id [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (m : ℝ) (k : ℕ) :
    σ.IsBoundedLinear σ (k + 1) k (m • LinearMap.id) :=
  ⟨|m|, fun u => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, levelNorm_smul]
    exact mul_le_mul_of_nonneg_left (levelNorm_mono σ (Nat.le_succ k) u) (abs_nonneg m)⟩

theorem hasEllipticRegularity_adjoint_comp_and_index_eq_zero [Fact OperatorTimesAdjointHypoelliptic] (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S')
    (Ps : S' →ₗ[ℝ] S) (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (ell : InnerProductScale.IsElliptic σ σ' P Ps) :
    InnerProductScale.HasEllipticRegularity σ σ 2 (Ps ∘ₗ P) ∧ algebraicIndex (Ps ∘ₗ P) = 0 := by
  have ord : InnerProductScale.IsOrderZeroWithAdjoint σ σ LinearMap.id LinearMap.id :=
    ⟨fun u v => rfl, fun k => ⟨1, fun u => by simp⟩, fun k => ⟨1, fun u => by simp⟩⟩
  have h := (Fact.out : OperatorTimesAdjointHypoelliptic) S' σ' S σ S σ Ps P LinearMap.id LinearMap.id hσ' hσ hσ
    ⟨ell.adjoint_overdetermined_elliptic, ell.overdetermined_elliptic⟩ ord (fun _ => rfl)
    (fun k => by simp only [LinearMap.comp_id, LinearMap.id_comp, sub_self]; exact isBoundedLinear_zero σ σ _ _)
    (fun k => by simp only [LinearMap.comp_id, LinearMap.id_comp, sub_self]; exact isBoundedLinear_zero σ σ _ _)
  simp only [LinearMap.comp_id, LinearMap.id_comp] at h
  exact ⟨h.1, h.2.1⟩

theorem inner_smul_add_adjoint_comp_self (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S)
    (hadj : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v)) (m : ℝ) (u : S) :
    σ.innerForm 0 (m • u + Ps (P u)) u = m * σ.innerForm 0 u u + σ'.innerForm 0 (P u) (P u) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith [hadj u (P u), σ.inner_symm 0 (Ps (P u)) u]

theorem inner_smul_add_adjoint_comp_symm (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S)
    (hadj : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v)) (m : ℝ) (u v : S) :
    σ.innerForm 0 (m • u + Ps (P u)) v = σ.innerForm 0 u (m • v + Ps (P v)) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith [hadj v (P u), hadj u (P v), σ.inner_symm 0 (Ps (P u)) v, σ'.inner_symm 0 (P v) (P u)]

end CompletedScaleNorms
end MonopoleEquations
