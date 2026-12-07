import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RegularPerturbationExistence

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def finiteRankSubmodule : Submodule ℝ (E →L[ℝ] F) where
  carrier := {S | IsFiniteRank S}
  add_mem' := by
    intro S S' hS hS'
    have : FiniteDimensional ℝ S.range := hS
    have : FiniteDimensional ℝ S'.range := hS'
    have hle : (S + S').range ≤ S.range ⊔ S'.range := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  zero_mem' := by
    show FiniteDimensional ℝ (0 : E →L[ℝ] F).range
    have hle : (0 : E →L[ℝ] F).range ≤ ⊥ := by
      rintro _ ⟨x, rfl⟩; simp
    exact Submodule.finiteDimensional_of_le hle
  smul_mem' := by
    intro c S hS
    have : FiniteDimensional ℝ S.range := hS
    have hle : (c • S).range ≤ S.range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨c • x, by simp⟩
    exact Submodule.finiteDimensional_of_le hle

theorem isFiniteRankLimit_iff_mem_closure_finiteRankSubmodule (K : E →L[ℝ] F) : IsFiniteRankLimit K ↔ K ∈ (finiteRankSubmodule (E := E) (F := F)).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]; rfl

theorem isFiniteRankLimit_neg_sum_smul {n : ℕ} (c : Fin n → ℝ) (K : Fin n → E →L[ℝ] F) (h : ∀ i, IsFiniteRankLimit (K i)) :
    IsFiniteRankLimit (-∑ i, c i • K i) := by
  rw [isFiniteRankLimit_iff_mem_closure_finiteRankSubmodule]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  exact (isFiniteRankLimit_iff_mem_closure_finiteRankSubmodule _).1 (h i)
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem surjective_comp_inl_of_det_ne_zero {N : ℕ} (D : E × RealCoordinateSpace N →L[ℝ] F) (v : RealCoordinateSpace N →L[ℝ] E × RealCoordinateSpace N)
    (hD : Function.Surjective D) (hv : ∀ c, D (v c) = 0)
    (hdet : (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L v).det ≠ 0) :
    Function.Surjective (D ∘L ContinuousLinearMap.inl ℝ E (RealCoordinateSpace N)) := by
  intro y
  obtain ⟨⟨a, μ⟩, ha⟩ := hD y
  set e := (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L v).toContinuousLinearEquivOfDetNeZero hdet
  obtain ⟨c, hc⟩ := e.surjective μ
  have hc' : (v c).2 = μ := by
    have := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero
      (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L v) hdet
    rw [← hc, ← ContinuousLinearEquiv.coe_coe, this]; rfl
  refine ⟨a - (v c).1, ?_⟩
  have : ((a - (v c).1, (0 : RealCoordinateSpace N)) : E × RealCoordinateSpace N) = (a, μ) - v c := by
    ext <;> simp [hc']
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply]
  rw [this, map_sub, hv, ha, sub_zero]
end

end RegularPerturbationExistence
end MonopoleEquations
