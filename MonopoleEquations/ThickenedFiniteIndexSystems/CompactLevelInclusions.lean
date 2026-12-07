import MonopoleEquations.ThickenedFiniteIndexSystems.ScaledGaugeSystem
open scoped Topology
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace DeformationOperatorFiniteIndexGaugeAlgebraTarget

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_add_gaugeParameterTarget {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'
lemma isFiniteRankLimit_clm_comp {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h
lemma isFiniteRankLimit_comp_clm {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h
lemma isFiniteRankLimit_prod_gaugeParameterTarget {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'
lemma isCompactOperator_of_isFiniteRankLimit_gaugeParameterTarget {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K h
end

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

lemma levelNorm_nonneg_symmetryValuedGauge (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

section
variable [hE : Fact ContinuousExtensionProperties]
include hE

lemma denseRange_toCompletedLevel_symmetryValuedGauge (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma levelNorm_mono_symmetryValuedGauge (σ : InnerProductScale S) {k j : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

lemma inclusion_toCompletedLevel_symmetryValuedGauge (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

lemma bilinearExtension_toCompletedLevel_symmetryValuedGauge (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

lemma continuousExtension_comp_symmetryValuedGauge (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ} (P : S →ₗ[ℝ] S')
    (R : S' →ₗ[ℝ] S'') (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  ((((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).2

lemma isBoundedBilinear_mono_gaugeParameterTarget (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l i' j' l' : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (hi : i ≤ i') (hj : j ≤ j')
    (hl : l' ≤ l) : σ.IsBoundedBilinear σ' σ'' i' j' l' Q := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u v => ?_⟩
  calc σ''.levelNorm l' (Q u v) ≤ σ''.levelNorm l (Q u v) := levelNorm_mono_symmetryValuedGauge σ'' hl _
    _ ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (levelNorm_nonneg_symmetryValuedGauge _ _ _) (levelNorm_nonneg_symmetryValuedGauge _ _ _))
    _ ≤ max C 0 * σ.levelNorm i' u * σ'.levelNorm j' v := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (levelNorm_mono_symmetryValuedGauge σ hi u) (levelNorm_mono_symmetryValuedGauge σ' hj v)
          (levelNorm_nonneg_symmetryValuedGauge _ _ _) (levelNorm_nonneg_symmetryValuedGauge _ _ _)) (le_max_right _ _)

lemma bilinearExtension_eq_inclusion_left (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i i' j l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (h' : σ.IsBoundedBilinear σ' σ'' i' j l Q)
    (hi : i' ≤ i) (a : σ.CompletedLevel i) (b : σ'.CompletedLevel j) :
    σ.bilinearExtension σ' σ'' i j l Q a b = σ.bilinearExtension σ' σ'' i' j l Q (σ.inclusion i i' a) b := by
  refine (denseRange_toCompletedLevel_symmetryValuedGauge σ i).induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine (denseRange_toCompletedLevel_symmetryValuedGauge σ' j).induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [inclusion_toCompletedLevel_symmetryValuedGauge σ hi, bilinearExtension_toCompletedLevel_symmetryValuedGauge σ σ' σ'' Q h, bilinearExtension_toCompletedLevel_symmetryValuedGauge σ σ' σ'' Q h']

lemma bilinearExtension_eq_inclusion_right (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j j' l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (h' : σ.IsBoundedBilinear σ' σ'' i j' l Q)
    (hj : j' ≤ j) (a : σ.CompletedLevel i) (b : σ'.CompletedLevel j) :
    σ.bilinearExtension σ' σ'' i j l Q a b = σ.bilinearExtension σ' σ'' i j' l Q a (σ'.inclusion j j' b) := by
  refine (denseRange_toCompletedLevel_symmetryValuedGauge σ i).induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine (denseRange_toCompletedLevel_symmetryValuedGauge σ' j).induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [inclusion_toCompletedLevel_symmetryValuedGauge σ' hj, bilinearExtension_toCompletedLevel_symmetryValuedGauge σ σ' σ'' Q h, bilinearExtension_toCompletedLevel_symmetryValuedGauge σ σ' σ'' Q h']

end

section
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_inclusion_succ_gaugeParameterTarget (σ : InnerProductScale S) (hσ : σ.HasCompactEmbedding) (j : ℕ) : IsFiniteRankLimit (σ.inclusion (j + 1) j) :=
  ((Fact.out : InclusionProperties) S σ).2.1 hσ (j + 1) j (Nat.lt_succ_self j)

lemma isFiniteRankLimit_bilinearExtension_right_gaugeParameterTarget (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hσ' : σ'.HasCompactEmbedding) (h : σ.IsBoundedBilinear σ' σ'' i (j + 1) l Q)
    (h' : σ.IsBoundedBilinear σ' σ'' i j l Q) (a : σ.CompletedLevel i) : IsFiniteRankLimit (σ.bilinearExtension σ' σ'' i (j + 1) l Q a) := by
  have e : σ.bilinearExtension σ' σ'' i (j + 1) l Q a = σ.bilinearExtension σ' σ'' i j l Q a ∘L σ'.inclusion (j + 1) j := by
    ext b; exact bilinearExtension_eq_inclusion_right σ σ' σ'' Q h h' (Nat.le_succ j) a b
  rw [e]; exact isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_inclusion_succ_gaugeParameterTarget σ' hσ' j)

lemma isFiniteRankLimit_bilinearExtension_left_gaugeParameterTarget (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hσ : σ.HasCompactEmbedding) (h : σ.IsBoundedBilinear σ' σ'' (i + 1) j l Q)
    (h' : σ.IsBoundedBilinear σ' σ'' i j l Q) (b : σ'.CompletedLevel j) : IsFiniteRankLimit ((σ.bilinearExtension σ' σ'' (i + 1) j l Q).flip b) := by
  have e : (σ.bilinearExtension σ' σ'' (i + 1) j l Q).flip b =
      (σ.bilinearExtension σ' σ'' i j l Q).flip b ∘L σ.inclusion (i + 1) i := by
    ext a
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
    exact bilinearExtension_eq_inclusion_left σ σ' σ'' Q h h' (Nat.le_succ i) a b
  rw [e]; exact isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_inclusion_succ_gaugeParameterTarget σ hσ i)

end
end DeformationOperatorFiniteIndexGaugeAlgebraTarget
end MonopoleEquations
