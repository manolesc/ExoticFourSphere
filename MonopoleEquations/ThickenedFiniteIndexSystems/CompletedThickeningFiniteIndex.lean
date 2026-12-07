import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedThickeningOperators
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedThickeningFiniteIndex

section
variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

lemma isFiniteIndex_zero_and_index_eq_finrank : IsFiniteIndex (0 : V →L[ℝ] RealCoordinateSpace 0) ∧ index (0 : V →L[ℝ] RealCoordinateSpace 0) = Module.finrank ℝ V := by
  refine ⟨⟨inferInstance, Submodule.closed_of_finiteDimensional _, inferInstance⟩, ?_⟩
  unfold index
  have h1 : Module.finrank ℝ (LinearMap.ker ((0 : V →L[ℝ] RealCoordinateSpace 0) : V →ₗ[ℝ] RealCoordinateSpace 0)) =
      Module.finrank ℝ V := by
    rw [ContinuousLinearMap.coe_zero, LinearMap.ker_zero, finrank_top]
  have h2 : Module.finrank ℝ (RealCoordinateSpace 0 ⧸ LinearMap.range ((0 : V →L[ℝ] RealCoordinateSpace 0) : V →ₗ[ℝ] RealCoordinateSpace 0)) = 0 := by
    have := Submodule.finrank_quotient_le (LinearMap.range ((0 : V →L[ℝ] RealCoordinateSpace 0) : V →ₗ[ℝ] RealCoordinateSpace 0))
    rw [finrank_euclideanSpace_fin] at this
    omega
  simp only [h1, h2] at *
  push_cast
  ring

lemma isInvertible_fst_realCoordinateSpace_zero : (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0)).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0))
    (ContinuousLinearMap.inl ℝ F (RealCoordinateSpace 0)) (fun x => ?_) (fun y => rfl), rfl⟩
  refine Prod.ext rfl ?_
  ext i; exact Fin.elim0 i

variable [Fact IndexCalculus]

lemma isFiniteIndex_comp_fst_and_index_eq (A : E →L[ℝ] F) (hA : IsFiniteIndex A) : IsFiniteIndex (A ∘L ContinuousLinearMap.fst ℝ E V) ∧
    index (A ∘L ContinuousLinearMap.fst ℝ E V) = index A + Module.finrank ℝ V := by
  have h0 := isFiniteIndex_zero_and_index_eq_finrank (V := V)
  have hp := ((Fact.out : IndexCalculus) E F A).2.2.2.2.2 V (RealCoordinateSpace 0) 0 hA h0.1
  have hfi := ((Fact.out : IndexCalculus) (F × RealCoordinateSpace 0) F (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0))).1 isInvertible_fst_realCoordinateSpace_zero
  have hc := ((Fact.out : IndexCalculus) (E × V) (F × RealCoordinateSpace 0) (A.prodMap 0)).2.2.2.2.1 F
    (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0)) hp.1 hfi.1
  have e : ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0) ∘L A.prodMap 0 = A ∘L ContinuousLinearMap.fst ℝ E V := by
    refine ContinuousLinearMap.ext fun x => ?_; rfl
  rw [e] at hc
  refine ⟨hc.1, ?_⟩
  rw [hc.2, hfi.2, hp.2, h0.2]; ring
end

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ)
  [Fact SmoothLiftCalculus] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexStability] [Fact IndexCalculus]

theorem isFiniteRankLimit_finiteRankOperatorPart (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (finiteRankOperatorPart Θ 𝒮 k t x) :=
  isFiniteRankLimit_sum _ _ fun _ => isFiniteRankLimit_smulRight _ _

theorem isFiniteRankLimit_finiteRankEvaluationPart (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (finiteRankEvaluationPart Θ 𝒮 k t x) :=
  isFiniteRankLimit_sum _ _ fun _ => isFiniteRankLimit_smulRight _ _

theorem isBoundedBilinear_coupling_succ_left (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale (k + 1) k k Θ.operator.coupling :=
  (hΘ.operator_isValid.2 (k + 1) k (by omega) (by omega)).1
theorem isBoundedBilinear_coupling_succ_right (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale k (k + 1) k Θ.operator.coupling :=
  (hΘ.operator_isValid.2 (k + 1) k (by omega) (by omega)).2
theorem isBoundedBilinear_coupling_succ_succ (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling :=
  isBoundedBilinear_mono _ _ _ _ (isBoundedBilinear_coupling_succ_left Θ 𝒮 k hΘ hk) le_rfl (Nat.le_succ k) le_rfl

theorem isFiniteIndex_completedOperator_and_index_eq (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    IsFiniteIndex (Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x) ∧
    index (Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x) = InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) := by
  have hh := (hΘ.hasEllipticRegularity t).isFiniteIndex_and_index_eq k
  have hK : IsFiniteRankLimit (𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling x) :=
    isFiniteRankLimit_bilinearExtension_succ_right 𝒮.configScale Θ.sectionScale Θ.targetScale Θ.operator.coupling hΘ.domainScale_isAdmissible.hasCompactEmbedding (isBoundedBilinear_coupling_succ_succ Θ 𝒮 k hΘ hk) (isBoundedBilinear_coupling_succ_left Θ 𝒮 k hΘ hk) x
  have := ((Fact.out : IndexStability) _ _ _ hh.1).2.1 _ (isCompactOperator_of_isFiniteRankLimit hK)
  exact ⟨this.1, this.2.trans hh.2⟩

theorem isFiniteIndex_completedKernelOperator_and_index_eq (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    IsFiniteIndex (completedKernelOperator Θ 𝒮 k t x) ∧ index (completedKernelOperator Θ 𝒮 k t x) = InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) + 2 * N := by
  obtain ⟨hA, hiA⟩ := isFiniteIndex_completedOperator_and_index_eq Θ 𝒮 k hΘ hk t x
  have h1 := isFiniteIndex_comp_fst_and_index_eq (V := RealCoordinateSpace N × RealCoordinateSpace N) _ hA
  have hK : IsFiniteRankLimit ((-1 : ℝ) • finiteRankOperatorPart Θ 𝒮 k t x) := isFiniteRankLimit_smul _ (isFiniteRankLimit_finiteRankOperatorPart Θ 𝒮 k t x)
  have h2 := ((Fact.out : IndexStability) _ _ _ h1.1).2.1 _ (isCompactOperator_of_isFiniteRankLimit hK)
  have e : completedKernelOperator Θ 𝒮 k t x = Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x ∘L ContinuousLinearMap.fst ℝ _ _ +
      (-1 : ℝ) • finiteRankOperatorPart Θ 𝒮 k t x := by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [e]
  refine ⟨h2.1, ?_⟩
  rw [h2.2, h1.2, hiA, Module.finrank_prod, finrank_euclideanSpace_fin]
  push_cast; ring

theorem isFiniteRankLimit_completedEvaluation (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (completedEvaluation Θ 𝒮 k t x) :=
  isFiniteRankLimit_add (isFiniteRankLimit_comp_right _ (isFiniteRankLimit_continuousExtension_succ Θ.sectionScale 𝒮.equationScale hΘ.domainScale_isAdmissible.hasCompactEmbedding Θ.sectionInclusion (hΘ.isBoundedLinear_embedding k)))
    (isFiniteRankLimit_finiteRankEvaluationPart Θ 𝒮 k t x)

theorem isFiniteRankLimit_fderiv_completedEvaluation (hV : 𝒮.IsAdmissible) (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1))
    (ξ : Θ.ExtendedLevel k) : IsFiniteRankLimit (fderiv ℝ (fun y => completedEvaluation Θ 𝒮 k t y ξ) x) := by
  set g : 𝒮.configScale.CompletedLevel (k + 1) → 𝒮.equationScale.CompletedLevel (k + 1) :=
    fun y => ∑ i, ξ.2.2 i • 𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t y with hgdef
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun i _ => ContDiff.const_smul _
    ((isSmoothExtension_smoothExtension 𝒮.configScale 𝒮.equationScale (Θ.thickeningEquationSection i) (hΘ.correction_lifts i).2 (k + 1) (by omega)).1.comp
      (contDiff_const.prodMk contDiff_id))
  have e : (fun y => completedEvaluation Θ 𝒮 k t y ξ) =
      fun y => Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ξ.1 + 𝒮.equationScale.inclusion (k + 1) k (g y) := by
    funext y; rw [completedEvaluation_apply, hgdef]; simp [map_sum, map_smul]
  have hd : HasFDerivAt (fun y => completedEvaluation Θ 𝒮 k t y ξ) (𝒮.equationScale.inclusion (k + 1) k ∘L fderiv ℝ g x) x := by
    rw [e]
    exact (((𝒮.equationScale.inclusion (k + 1) k).hasFDerivAt.comp x
      ((hg.differentiable (by simp)) x).hasFDerivAt)).const_add _
  rw [hd.fderiv]
  exact isFiniteRankLimit_comp_right _ (isFiniteRankLimit_inclusion_succ 𝒮.equationScale hV.equation_isAdmissible.hasCompactEmbedding k)

theorem isFiniteRankLimit_fderiv_completedKernelOperator (hV : 𝒮.IsAdmissible) (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1))
    (ξ : Θ.ExtendedLevel k) : IsFiniteRankLimit (fderiv ℝ (fun y => completedKernelOperator Θ 𝒮 k t y ξ) x) := by
  set g : 𝒮.configScale.CompletedLevel (k + 1) → Θ.targetScale.CompletedLevel (k + 1) :=
    fun y => ∑ i, ξ.2.1 i • 𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t y with hgdef
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun i _ => ContDiff.const_smul _
    ((isSmoothExtension_smoothExtension 𝒮.configScale Θ.targetScale (Θ.thickeningSection i) (hΘ.correction_lifts i).1 (k + 1) (by omega)).1.comp
      (contDiff_const.prodMk contDiff_id))
  set L := (𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling).flip ξ.1 with hL
  have e : (fun y => completedKernelOperator Θ 𝒮 k t y ξ) =
      fun y => Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.baseOperator t) ξ.1 + L y - Θ.targetScale.inclusion (k + 1) k (g y) := by
    funext y; rw [completedKernelOperator_apply, hgdef, hL]; simp [AffineFirstOrderOperator.completedOperator, map_sum, map_smul]
  have hd : HasFDerivAt (fun y => completedKernelOperator Θ 𝒮 k t y ξ) (L - Θ.targetScale.inclusion (k + 1) k ∘L fderiv ℝ g x) x := by
    rw [e]
    exact (L.hasFDerivAt.const_add _).sub ((Θ.targetScale.inclusion (k + 1) k).hasFDerivAt.comp x
      ((hg.differentiable (by simp)) x).hasFDerivAt)
  rw [hd.fderiv]
  exact isFiniteRankLimit_sub (isFiniteRankLimit_bilinearExtension_flip_succ_left 𝒮.configScale Θ.sectionScale Θ.targetScale Θ.operator.coupling hV.config_isAdmissible.hasCompactEmbedding (isBoundedBilinear_coupling_succ_succ Θ 𝒮 k hΘ hk)
    (isBoundedBilinear_coupling_succ_right Θ 𝒮 k hΘ hk) ξ.1) (isFiniteRankLimit_comp_right _ (isFiniteRankLimit_inclusion_succ Θ.targetScale hΘ.targetScale_isAdmissible.hasCompactEmbedding k))
end
end CompletedThickeningFiniteIndex
end MonopoleEquations
