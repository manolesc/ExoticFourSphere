import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationSignConjugate
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InvertibleCompactPerturbationPaths

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem det_restrict_prodMap_one {A : E →L[ℝ] E} (W : Submodule ℝ E) (hA : ∀ x, A x - x ∈ W)
    (hP : ∀ p, (A.prodMap (1 : F →L[ℝ] F)) p - p ∈ W.map (LinearMap.inl ℝ E F)) :
    LinearMap.det (LinearMap.restrict ((A.prodMap (1 : F →L[ℝ] F) : E × F →L[ℝ] E × F) :
      E × F →ₗ[ℝ] E × F) (mapsTo_of_sub_mem hP)) =
      LinearMap.det (LinearMap.restrict (A : E →ₗ[ℝ] E) (mapsTo_of_sub_mem hA)) := by
  set e := Submodule.equivMapOfInjective (LinearMap.inl ℝ E F) LinearMap.inl_injective W
  have key : ∀ x : W, LinearMap.restrict ((A.prodMap (1 : F →L[ℝ] F) : E × F →L[ℝ] E × F) :
      E × F →ₗ[ℝ] E × F) (mapsTo_of_sub_mem hP) (e x) =
      e (LinearMap.restrict (A : E →ₗ[ℝ] E) (mapsTo_of_sub_mem hA) x) := by
    intro x; apply Subtype.ext; simp [e]
  have : LinearMap.restrict ((A.prodMap (1 : F →L[ℝ] F) : E × F →L[ℝ] E × F) :
      E × F →ₗ[ℝ] E × F) (mapsTo_of_sub_mem hP) = (e : W →ₗ[ℝ] _) ∘ₗ
      LinearMap.restrict (A : E →ₗ[ℝ] E) (mapsTo_of_sub_mem hA) ∘ₗ (e.symm : _ →ₗ[ℝ] W) := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← key, LinearEquiv.apply_symm_apply]
  rw [this, LinearMap.det_conj]

theorem continuous_prodMap_one : Continuous fun X : E →L[ℝ] E => X.prodMap (1 : F →L[ℝ] F) :=
  (ContinuousLinearMap.prodMapL ℝ E E F F).continuous.comp
    (continuous_id.prodMk continuous_const)

theorem compactPerturbationSign_prodMap_one (hC : ApproximableIsClosedIdeal) (hF : SignFiniteRankEqDetSign) {T : E →L[ℝ] E} (hT : T ∈ invertibleCompactPerturbations E) :
    compactPerturbationSign (T.prodMap (1 : F →L[ℝ] F)) = compactPerturbationSign T := by
  obtain ⟨K, hK, hTK⟩ := exists_isFiniteRank_joinedIn_one_add hC hT
  have hmap := joinedIn_map (F := E × F) (f := fun X => X.prodMap (1 : F →L[ℝ] F))
    continuous_prodMap_one (fun X hX => prodMap_mem_invertibleCompactPerturbations hC hX one_mem_invertibleCompactPerturbations) hTK
  rw [compactPerturbationSign_eq_of_joinedIn hmap, compactPerturbationSign_eq_of_joinedIn hTK]
  have : FiniteDimensional ℝ K.range := hK
  have hA : ∀ x, (1 + K) x - x ∈ K.range := fun x => by
    simpa using LinearMap.mem_range_self (K : E →ₗ[ℝ] E) x
  have hP : ∀ p, ((1 + K).prodMap (1 : F →L[ℝ] F)) p - p ∈
      (K.range).map (LinearMap.inl ℝ E F) := fun p => by
    refine ⟨K p.1, LinearMap.mem_range_self (K : E →ₗ[ℝ] E) p.1, ?_⟩
    ext <;> simp
  have hiA := hTK.target_mem.1
  have hiP := hmap.target_mem.1
  apply int_eq_of_eq_one_iff (compactPerturbationSign_eq_one_or_eq_neg_one _) (compactPerturbationSign_eq_one_or_eq_neg_one _)
  rw [compactPerturbationSign_eq_one_iff_det_pos hF _ hP hiP, compactPerturbationSign_eq_one_iff_det_pos hF _ hA hiA, det_restrict_prodMap_one _ hA hP]

theorem compactPerturbationSign_prodMap (hC : ApproximableIsClosedIdeal) (hF : SignFiniteRankEqDetSign) {T : E →L[ℝ] E} {S : F →L[ℝ] F}
    (hT : T ∈ invertibleCompactPerturbations E) (hS : S ∈ invertibleCompactPerturbations F) : compactPerturbationSign (T.prodMap S) = compactPerturbationSign T * compactPerturbationSign S := by
  have h1 : T.prodMap S = (T.prodMap (1 : F →L[ℝ] F)) ∘L ((1 : E →L[ℝ] E).prodMap S) := by
    ext p <;> simp
  have hS1 : S.prodMap (1 : E →L[ℝ] E) ∈ invertibleCompactPerturbations (F × E) := prodMap_mem_invertibleCompactPerturbations hC hS one_mem_invertibleCompactPerturbations
  have h2 : (1 : E →L[ℝ] E).prodMap S =
      conjugate (ContinuousLinearEquiv.prodComm ℝ F E) (ContinuousLinearEquiv.prodComm ℝ F E)
        (S.prodMap (1 : E →L[ℝ] E)) := by
    ext p <;> simp [conjugate]
  rw [h1, compactPerturbationSign_comp hC hF (prodMap_mem_invertibleCompactPerturbations hC hT one_mem_invertibleCompactPerturbations) (prodMap_mem_invertibleCompactPerturbations hC one_mem_invertibleCompactPerturbations hS), compactPerturbationSign_prodMap_one hC hF hT,
    h2, compactPerturbationSign_conjugate hC _ hS1, compactPerturbationSign_prodMap_one hC hF hS]

end InvertibleCompactPerturbationPaths
end MonopoleEquations
