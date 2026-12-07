import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace CompactPerturbationInvertibility
open ContinuousLinearMap

variable {E F G E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

section
variable [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_of_isFiniteRank {K : E →L[ℝ] F} (h : IsFiniteRank K) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K h

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

lemma isFiniteRankLimit_smul (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h

lemma isFiniteRankLimit_neg {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  simpa using isFiniteRankLimit_smul (-1) h

lemma isFiniteRankLimit_comp_left (S : F →L[ℝ] G) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h

lemma isFiniteRankLimit_comp_right {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

lemma isFiniteRankLimit_prod {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'

lemma isFiniteRankLimit_of_finiteDimensional [FiniteDimensional ℝ F] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  isFiniteRankLimit_of_isFiniteRank (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inr inferInstance))

lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  have h := isFiniteRankLimit_of_finiteDimensional (0 : E →L[ℝ] RealCoordinateSpace 0)
  simpa using isFiniteRankLimit_comp_left (0 : RealCoordinateSpace 0 →L[ℝ] F) h

lemma isFiniteRankLimit_prodMap {K : E →L[ℝ] F} {K' : E' →L[ℝ] F'} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prodMap K') := by
  have e : K.prodMap K' = (K ∘L ContinuousLinearMap.fst ℝ E E').prod
      (K' ∘L ContinuousLinearMap.snd ℝ E E') := rfl
  rw [e]; exact isFiniteRankLimit_prod (isFiniteRankLimit_comp_right _ h) (isFiniteRankLimit_comp_right _ h')

lemma isFiniteRankLimit_of_eq {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (e : K' = K) : IsFiniteRankLimit K' := e ▸ h

end

lemma compactPerturbationSign_eq_one_or_neg_one (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

lemma one_mem_invertibleCompactPerturbations [Fact ApproximableIsClosedIdeal] : (1 : E →L[ℝ] E) ∈ invertibleCompactPerturbations E :=
  ⟨⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩, by rw [sub_self]; exact isFiniteRankLimit_zero⟩

lemma compactPerturbationSign_one [Fact ApproximableIsClosedIdeal] : compactPerturbationSign (1 : E →L[ℝ] E) = 1 := by
  unfold compactPerturbationSign; rw [if_pos (JoinedIn.refl one_mem_invertibleCompactPerturbations)]

lemma det_restrict_top {r : ℕ} (B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)
    (h : ∀ x ∈ (⊤ : Submodule ℝ (RealCoordinateSpace r)), (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) x ∈ (⊤ : Submodule ℝ (RealCoordinateSpace r))) :
    LinearMap.det ((B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r).restrict h) = B.det := by
  set e := (LinearEquiv.ofTop (⊤ : Submodule ℝ (RealCoordinateSpace r)) rfl).symm
  have : (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r).restrict h =
      (e : RealCoordinateSpace r →ₗ[ℝ] _) ∘ₗ (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) ∘ₗ (e.symm : _ →ₗ[ℝ] RealCoordinateSpace r) := by
    ext x; simp [e]
  rw [this, LinearMap.det_conj]

lemma mem_invertibleCompactPerturbations_of_det_ne_zero [Fact ApproximableIsClosedIdeal] {r : ℕ} (B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (hB : B.det ≠ 0) :
    B ∈ invertibleCompactPerturbations (RealCoordinateSpace r) :=
  ⟨⟨B.toContinuousLinearEquivOfDetNeZero hB, by ext x; simp⟩, isFiniteRankLimit_of_finiteDimensional _⟩

lemma compactPerturbationSign_eq_ite_det_pos [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] {r : ℕ} (B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (hB : B.det ≠ 0) :
    compactPerturbationSign B = if 0 < B.det then 1 else -1 := by
  have hV : ∀ x ∈ (⊤ : Submodule ℝ (RealCoordinateSpace r)), (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) x ∈
      (⊤ : Submodule ℝ (RealCoordinateSpace r)) := fun _ _ => trivial
  have h := (Fact.out : SignFiniteRankEqDetSign) (RealCoordinateSpace r) B ⊤ hV (mem_invertibleCompactPerturbations_of_det_ne_zero B hB).1 (fun _ => trivial)
  rw [det_restrict_top] at h
  split_ifs with hp
  · exact h.2 hp
  · rcases compactPerturbationSign_eq_one_or_neg_one B with h1 | h1
    · exact absurd (h.1 h1) hp
    · exact h1

lemma one_prodMap_mem_and_compactPerturbationSign_eq [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] {r : ℕ} (B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)
    (hB : B.det ≠ 0) : (1 : F →L[ℝ] F).prodMap B ∈ invertibleCompactPerturbations (F × RealCoordinateSpace r) ∧
      compactPerturbationSign ((1 : F →L[ℝ] F).prodMap B) = if 0 < B.det then 1 else -1 := by
  obtain ⟨h1, h2⟩ := ((Fact.out : SignIsLocallyConstantHom) F).2.2.2.2 (RealCoordinateSpace r) 1 one_mem_invertibleCompactPerturbations B (mem_invertibleCompactPerturbations_of_det_ne_zero B hB)
  exact ⟨h1, by rw [h2, compactPerturbationSign_one, one_mul, compactPerturbationSign_eq_ite_det_pos B hB]⟩

lemma relativeSign_comp_left [Fact SignIsLocallyConstantHom] (e : E ≃L[ℝ] F) {f : F →L[ℝ] F} (hf : f ∈ invertibleCompactPerturbations F) :
    relativeSign (e : E →L[ℝ] F) (f ∘L (e : E →L[ℝ] F)) = compactPerturbationSign f := by
  have h := ((Fact.out : SignIsLocallyConstantHom) F).2.2.2.1 E e.symm f hf
  unfold relativeSign
  rw [inverse_equiv, ← h.2]
  congr 1

lemma det_ne_zero_of_mem_unitary {r : ℕ} {k : StandardInnerSpaceEnd r} (hk : k ∈ unitary (StandardInnerSpaceEnd r)) : k.det ≠ 0 := by
  have h := congrArg ContinuousLinearMap.det (Unitary.mul_star_self_of_mem hk)
  have e : ContinuousLinearMap.det (k * star k) = k.det * (star k).det := by
    unfold ContinuousLinearMap.det; rw [← LinearMap.det_comp]; rfl
  intro h0; rw [e, h0, zero_mul] at h
  have : ContinuousLinearMap.det (1 : StandardInnerSpaceEnd r) = 1 := by
    unfold ContinuousLinearMap.det; exact LinearMap.det_id
  rw [this] at h; exact zero_ne_one h

end CompactPerturbationInvertibility
end MonopoleEquations
