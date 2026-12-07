import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ReflectionDegreeFlip

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def reflection (φ : E →L[ℝ] ℝ) (y : E) : E →L[ℝ] E := 1 - (2 : ℝ) • φ.smulRight y

theorem reflection_apply (φ : E →L[ℝ] ℝ) (y x : E) : reflection φ y x = x - (2 * φ x) • y := by
  simp [reflection, mul_smul]

theorem reflection_comp_self_of_apply_eq_one {φ : E →L[ℝ] ℝ} {y : E} (h : φ y = 1) : reflection φ y ∘L reflection φ y = 1 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, reflection_apply, map_sub, map_smul, h,
    ContinuousLinearMap.one_apply]
  module

theorem reflection_sub_one_apply (φ : E →L[ℝ] ℝ) (y x : E) : (reflection φ y - 1) x = (-(2 * φ x)) • y := by
  simp [reflection_apply, neg_smul]

theorem isFiniteRank_reflection_sub_one (φ : E →L[ℝ] ℝ) (y : E) : IsFiniteRank (reflection φ y - 1) := by
  have hle : LinearMap.range ((reflection φ y - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) ≤ ℝ ∙ y := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨_, (reflection_sub_one_apply φ y x).symm⟩
  exact Submodule.finiteDimensional_of_le hle

theorem compactPerturbationSign_eq_one_or_eq_neg_one (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

theorem isInvertible_reflection [CompleteSpace E] {φ : E →L[ℝ] ℝ} {y : E} (h : φ y = 1) : (reflection φ y).IsInvertible := by
  have h1 : ∀ x, reflection φ y (reflection φ y x) = x := fun x => by
    simpa using congrArg (fun T : E →L[ℝ] E => T x) (reflection_comp_self_of_apply_eq_one h)
  exact ⟨ContinuousLinearEquiv.equivOfInverse (reflection φ y) (reflection φ y) h1 h1, rfl⟩

theorem compactPerturbationSign_reflection [CompleteSpace E] (hS : SignFiniteRankEqDetSign) {φ : E →L[ℝ] ℝ} {y : E} (h : φ y = 1) :
    compactPerturbationSign (reflection φ y) = -1 := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hinv : ∀ x ∈ (ℝ ∙ y), ((reflection φ y : E →L[ℝ] E) : E →ₗ[ℝ] E) x ∈ (ℝ ∙ y) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    show reflection φ y (c • y) ∈ _
    rw [reflection_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  have hsub : ∀ x, reflection φ y x - x ∈ (ℝ ∙ y) := fun x => by
    rw [reflection_apply, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  have hres : ((reflection φ y : E →L[ℝ] E) : E →ₗ[ℝ] E).restrict hinv = (-1 : ℝ) • LinearMap.id := by
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp only [LinearMap.coe_restrict_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    show reflection φ y (c • y) = _
    rw [reflection_apply]
    simp [h]
    module
  rcases compactPerturbationSign_eq_one_or_eq_neg_one (reflection φ y) with h1 | h1
  · exfalso
    have := (hS E (reflection φ y) (ℝ ∙ y) hinv (isInvertible_reflection h) hsub).1 h1
    rw [hres, LinearMap.det_smul, LinearMap.det_id, finrank_span_singleton hy] at this
    norm_num at this
  · exact h1
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem relativeSign_eq_one_or_eq_neg_one (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := compactPerturbationSign_eq_one_or_eq_neg_one _

theorem comp_inverse_comp_sub_one {S : E →L[ℝ] F} (hS : S.IsInvertible) (T : E →L[ℝ] F) :
    S ∘L (S.inverse ∘L T - 1) = T - S := by
  obtain ⟨e, rfl⟩ := hS
  ext v; simp

theorem isFiniteRankLimit_sub_of_relativeSign_eq_one (hC : ApproximableIsClosedIdeal) {S T : E →L[ℝ] F} (hS : S.IsInvertible) (h : relativeSign S T = 1) :
    IsFiniteRankLimit (T - S) := by
  have hj : JoinedIn (invertibleCompactPerturbations E) 1 (S.inverse ∘L T) := by
    by_contra hn
    simp [relativeSign, compactPerturbationSign, hn] at h
  have hm := hj.mem.2
  rw [← comp_inverse_comp_sub_one hS T]
  exact (hC E E F).2.2.2.2.1 _ _ hm.2

theorem isInvertible_conjugate {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') {S : E →L[ℝ] F} (hS : S.IsInvertible) :
    (conjugate a b S).IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  exact ⟨(a.symm.trans e).trans b, by ext v; simp [conjugate]⟩

theorem conjugate_sub_conjugate {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (S T : E →L[ℝ] F) :
    conjugate a b T - conjugate a b S = (b : F →L[ℝ] F') ∘L (T - S) ∘L (a.symm : E' →L[ℝ] E) := by
  ext v; simp [conjugate]

theorem isFiniteRankLimit_conjugate_sub_conjugate (hC : ApproximableIsClosedIdeal) {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') {S T : E →L[ℝ] F} (h : IsFiniteRankLimit (T - S)) :
    IsFiniteRankLimit (conjugate a b T - conjugate a b S) := by
  rw [conjugate_sub_conjugate]
  exact (hC E' F F').2.2.2.2.1 _ _ ((hC E' E F).2.2.2.2.2.1 _ _ h)

theorem isFiniteRankLimit_comp_sub_of_isFiniteRank (hC : ApproximableIsClosedIdeal) {ρ : F →L[ℝ] F} (hfin : IsFiniteRank (ρ - 1)) (S : E →L[ℝ] F) :
    IsFiniteRankLimit (ρ ∘L S - S) := by
  have : ρ ∘L S - S = (ρ - 1) ∘L S := by ext v; simp
  rw [this]
  exact (hC E F F).2.2.2.2.2.1 _ _ ((hC F F F).1 _ hfin)

theorem isFiniteRankLimit_neg (hC : ApproximableIsClosedIdeal) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := (hC E F F).2.2.1 (-1) K h
  simpa using this

theorem isFiniteRankLimit_sub_comm (hC : ApproximableIsClosedIdeal) {S T : E →L[ℝ] F} (h : IsFiniteRankLimit (T - S)) : IsFiniteRankLimit (S - T) := by
  have := isFiniteRankLimit_neg hC h
  simpa using this

theorem isFiniteRankLimit_sub_trans (hC : ApproximableIsClosedIdeal) {S T U : E →L[ℝ] F} (h1 : IsFiniteRankLimit (T - S)) (h2 : IsFiniteRankLimit (U - T)) :
    IsFiniteRankLimit (U - S) := by
  have := (hC E F F).2.1 _ _ h2 h1
  simpa using this
end
end ReflectionDegreeFlip
end MonopoleEquations
