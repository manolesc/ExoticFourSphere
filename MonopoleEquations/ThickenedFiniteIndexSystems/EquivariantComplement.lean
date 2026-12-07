import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignComplex

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_invariant_isCompl (R : Submodule ℝ F) (J' : F →ₗ[ℝ] F) (hJ : ∀ y, J' (J' y) = -y)
    (hR : ∀ y ∈ R, J' y ∈ R) : ∃ C : Submodule ℝ F, IsCompl R C ∧ ∀ y ∈ C, J' y ∈ C := by
  obtain ⟨C0, h0⟩ := Submodule.exists_isCompl R
  set q : F →ₗ[ℝ] R := R.linearProjOfIsCompl C0 h0 with hq
  have hqR : ∀ y ∈ R, (q y : F) = y := fun y hy => by
    rw [hq]; exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left h0 ⟨y, hy⟩)
  set f : F →ₗ[ℝ] F := (1/2 : ℝ) • (R.subtype ∘ₗ q - J' ∘ₗ R.subtype ∘ₗ q ∘ₗ J') with hf
  have hfR : ∀ y, f y ∈ R := fun y => by
    simp only [hf, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Submodule.subtype_apply]
    exact R.smul_mem _ (R.sub_mem (q y).2 (hR _ (q (J' y)).2))
  have hfJ : ∀ y, f (J' y) = J' (f y) := fun y => by
    simp only [hf, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, map_smul, map_sub, hJ, map_neg, sub_neg_eq_add]
    rw [add_comm]
  set g : F →ₗ[ℝ] R := LinearMap.codRestrict R f hfR with hg
  have hgid : ∀ x : R, g x = x := fun x => by
    apply Subtype.ext
    simp only [hg, LinearMap.codRestrict_apply, hf, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, hqR _ x.2, hqR _ (hR _ x.2), hJ]
    rw [sub_neg_eq_add, ← two_smul ℝ (x : F), smul_smul]
    norm_num
  refine ⟨LinearMap.ker g, LinearMap.isCompl_of_proj hgid, fun y hy => ?_⟩
  rw [LinearMap.mem_ker] at hy ⊢
  have h1 : f y = 0 := by
    have := congrArg Subtype.val hy
    simpa [hg] using this
  apply Subtype.ext
  simp [hg, hfJ, h1]

theorem exists_equivariant_projection (N : Submodule ℝ E) [FiniteDimensional ℝ N] (J : E →L[ℝ] E)
    (hJ : ∀ x, J (J x) = -x) (hN : ∀ x ∈ N, J x ∈ N) :
    ∃ p : E →L[ℝ] N, (∀ x : N, p x = x) ∧ ∀ x, (p (J x) : E) = J (p x) := by
  obtain ⟨p0, hp0⟩ := Submodule.ClosedComplemented.of_finiteDimensional N
  set JN : N →L[ℝ] N := (J ∘L N.subtypeL).codRestrict N (fun x => hN _ x.2) with hJN
  have hJN' : ∀ x : N, (JN x : E) = J x := fun x => rfl
  set p : E →L[ℝ] N := (1/2 : ℝ) • (p0 - JN ∘L p0 ∘L J) with hp
  have hpv : ∀ x, (p x : E) = (1/2 : ℝ) • ((p0 x : E) - J (p0 (J x))) := fun x => by
    simp [hp, hJN']
  refine ⟨p, fun x => ?_, fun x => ?_⟩
  · apply Subtype.ext
    rw [hpv]
    have e1 : p0 (J x) = ⟨J x, hN _ x.2⟩ := hp0 ⟨J x, hN _ x.2⟩
    rw [hp0 x, e1]
    simp only [hJ, sub_neg_eq_add]
    rw [← two_smul ℝ (x : E), smul_smul]
    norm_num
  · rw [hpv, hpv]
    simp only [hJ, map_smul, map_sub, map_neg, Submodule.coe_neg, sub_neg_eq_add]
    module

end OrientationActionSignComplex
end MonopoleEquations
