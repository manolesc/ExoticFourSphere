import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
open scoped Topology
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedThickeningFiniteIndex

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'
lemma isFiniteRankLimit_smul {K : E →L[ℝ] F} (c : ℝ) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h
lemma isFiniteRankLimit_comp_left {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h
lemma isFiniteRankLimit_comp_right {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h
lemma isCompactOperator_of_isFiniteRankLimit {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K h
lemma isFiniteRankLimit_of_finiteDimensional {K : E →L[ℝ] F} (h : FiniteDimensional ℝ E) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inl h))
lemma isFiniteRankLimit_sub {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have : K - K' = K + (-1 : ℝ) • K' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this]; exact isFiniteRankLimit_add h (isFiniteRankLimit_smul _ h')
lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  have := isFiniteRankLimit_smul (0 : ℝ) (isFiniteRankLimit_of_finiteDimensional (K := (0 : ℝ →L[ℝ] F)) inferInstance)
  have h0 : ((0 : ℝ) • (0 : ℝ →L[ℝ] F)) ∘L (0 : E →L[ℝ] ℝ) = 0 := by ext; simp
  rw [← h0]; exact isFiniteRankLimit_comp_right _ this
lemma isFiniteRankLimit_sum {ι : Type} (s : Finset ι) (K : ι → E →L[ℝ] F) (h : ∀ i, IsFiniteRankLimit (K i)) :
    IsFiniteRankLimit (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F))
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact isFiniteRankLimit_add (h a) ih
lemma isFiniteRankLimit_smulRight (L : E →L[ℝ] ℝ) (c : F) : IsFiniteRankLimit (L.smulRight c) := by
  have e : L.smulRight c = ((ContinuousLinearMap.id ℝ ℝ).smulRight c) ∘L L := by ext; simp
  rw [e]; exact isFiniteRankLimit_comp_right _ (isFiniteRankLimit_of_finiteDimensional inferInstance)
end

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

lemma levelNorm_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

section
variable [hE : Fact ContinuousExtensionProperties]
include hE

lemma denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma levelNorm_mono (σ : InnerProductScale S) {k j : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.1 u h

lemma inner_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    inner ℝ (σ.toCompletedLevel k u) (σ.toCompletedLevel k v) = σ.innerForm k u v :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.1 u v

lemma inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

lemma continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

lemma bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

lemma continuousExtension_comp (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {j k l : ℕ} (P : S →ₗ[ℝ] S')
    (R : S' →ₗ[ℝ] S'') (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  ((((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).2

lemma isBoundedLinear_mono (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (hj : j ≤ j') (hk : k' ≤ k) : σ.IsBoundedLinear σ' j' k' P := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u => ?_⟩
  calc σ'.levelNorm k' (P u) ≤ σ'.levelNorm k (P u) := levelNorm_mono σ' hk _
    _ ≤ C * σ.levelNorm j u := hC u
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_nonneg _ _ _)
    _ ≤ max C 0 * σ.levelNorm j' u := mul_le_mul_of_nonneg_left (levelNorm_mono σ hj u) (le_max_right _ _)

lemma isBoundedLinear_id (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) : σ.IsBoundedLinear σ j k LinearMap.id :=
  ⟨1, fun u => by simpa using levelNorm_mono σ h u⟩

lemma continuousExtension_eq_comp_inclusion (σ : InnerProductScale S) (σ' : InnerProductScale S') {j j' k : ℕ} (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j' k P)
    (hj : j' ≤ j) : σ.continuousExtension σ' j k P = σ.continuousExtension σ' j' k P ∘L σ.inclusion j j' := by
  have := continuousExtension_comp σ σ σ' LinearMap.id P (isBoundedLinear_id σ hj) h
  rw [LinearMap.comp_id] at this
  exact this

lemma isBoundedBilinear_mono (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l i' j' l' : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (hi : i ≤ i') (hj : j ≤ j')
    (hl : l' ≤ l) : σ.IsBoundedBilinear σ' σ'' i' j' l' Q := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun u v => ?_⟩
  calc σ''.levelNorm l' (Q u v) ≤ σ''.levelNorm l (Q u v) := levelNorm_mono σ'' hl _
    _ ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _))
    _ ≤ max C 0 * σ.levelNorm i' u * σ'.levelNorm j' v := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (levelNorm_mono σ hi u) (levelNorm_mono σ' hj v)
          (levelNorm_nonneg _ _ _) (levelNorm_nonneg _ _ _)) (le_max_right _ _)

lemma bilinearExtension_eq_inclusion_left (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i i' j l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (h' : σ.IsBoundedBilinear σ' σ'' i' j l Q)
    (hi : i' ≤ i) (a : σ.CompletedLevel i) (b : σ'.CompletedLevel j) :
    σ.bilinearExtension σ' σ'' i j l Q a b = σ.bilinearExtension σ' σ'' i' j l Q (σ.inclusion i i' a) b := by
  refine (denseRange_toCompletedLevel σ i).induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine (denseRange_toCompletedLevel σ' j).induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [inclusion_toCompletedLevel σ hi, bilinearExtension_toCompletedLevel σ σ' σ'' Q h, bilinearExtension_toCompletedLevel σ σ' σ'' Q h']

lemma bilinearExtension_eq_inclusion_right (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j j' l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (h' : σ.IsBoundedBilinear σ' σ'' i j' l Q)
    (hj : j' ≤ j) (a : σ.CompletedLevel i) (b : σ'.CompletedLevel j) :
    σ.bilinearExtension σ' σ'' i j l Q a b = σ.bilinearExtension σ' σ'' i j' l Q a (σ'.inclusion j j' b) := by
  refine (denseRange_toCompletedLevel σ i).induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  refine (denseRange_toCompletedLevel σ' j).induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [inclusion_toCompletedLevel σ' hj, bilinearExtension_toCompletedLevel σ σ' σ'' Q h, bilinearExtension_toCompletedLevel σ σ' σ'' Q h']
end

section
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_inclusion_succ (σ : InnerProductScale S) (hσ : σ.HasCompactEmbedding) (j : ℕ) : IsFiniteRankLimit (σ.inclusion (j + 1) j) :=
  ((Fact.out : InclusionProperties) S σ).2.1 hσ (j + 1) j (Nat.lt_succ_self j)

lemma isFiniteRankLimit_continuousExtension_succ (σ : InnerProductScale S) (σ' : InnerProductScale S') (hσ : σ.HasCompactEmbedding) {k : ℕ} (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' k k P) : IsFiniteRankLimit (σ.continuousExtension σ' (k + 1) k P) := by
  rw [continuousExtension_eq_comp_inclusion σ σ' P h (Nat.le_succ k)]
  exact isFiniteRankLimit_comp_left _ (isFiniteRankLimit_inclusion_succ σ hσ k)

lemma isFiniteRankLimit_bilinearExtension_succ_right (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hσ' : σ'.HasCompactEmbedding) (h : σ.IsBoundedBilinear σ' σ'' i (j + 1) l Q)
    (h' : σ.IsBoundedBilinear σ' σ'' i j l Q) (a : σ.CompletedLevel i) : IsFiniteRankLimit (σ.bilinearExtension σ' σ'' i (j + 1) l Q a) := by
  have e : σ.bilinearExtension σ' σ'' i (j + 1) l Q a = σ.bilinearExtension σ' σ'' i j l Q a ∘L σ'.inclusion (j + 1) j := by
    ext b; exact bilinearExtension_eq_inclusion_right σ σ' σ'' Q h h' (Nat.le_succ j) a b
  rw [e]; exact isFiniteRankLimit_comp_left _ (isFiniteRankLimit_inclusion_succ σ' hσ' j)

lemma isFiniteRankLimit_bilinearExtension_flip_succ_left (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hσ : σ.HasCompactEmbedding) (h : σ.IsBoundedBilinear σ' σ'' (i + 1) j l Q)
    (h' : σ.IsBoundedBilinear σ' σ'' i j l Q) (b : σ'.CompletedLevel j) : IsFiniteRankLimit ((σ.bilinearExtension σ' σ'' (i + 1) j l Q).flip b) := by
  have e : (σ.bilinearExtension σ' σ'' (i + 1) j l Q).flip b =
      (σ.bilinearExtension σ' σ'' i j l Q).flip b ∘L σ.inclusion (i + 1) i := by
    ext a
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
    exact bilinearExtension_eq_inclusion_left σ σ' σ'' Q h h' (Nat.le_succ i) a b
  rw [e]; exact isFiniteRankLimit_comp_left _ (isFiniteRankLimit_inclusion_succ σ hσ i)
end
end CompletedThickeningFiniteIndex
end MonopoleEquations
