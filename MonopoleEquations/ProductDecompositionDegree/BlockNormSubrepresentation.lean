import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlockNormExtension

section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem clm_congr_apply {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {L L' : A →L[ℝ] B} (h : L = L') (v : A) : L v = L' v := by rw [h]

theorem isSubrepresentation_norm_apply {P' : QuaternionicRepresentation r s₁ V₁} {P : QuaternionicRepresentation r s V} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} (h : IsSubrepresentation P' P σ ι ρ) (v : V₁) : ‖ι v‖ = ‖v‖ := by
  have e : ⟪ι v, ι v⟫ = ⟪v, v⟫ := by rw [h.inner_incl_eq_inner_proj, h.proj_incl]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e

theorem proj_proj_eq_zero_of_ne {n : ℕ} {P : QuaternionicRepresentation r s V} {π : Fin n → V →L[ℝ] V} (hB : P.IrreducibleDecomposition n π) {β β' : Fin n}
    (h : β ≠ β') (w : V) : π β (π β' w) = 0 := by
  have hsym : ∀ β v w, ⟪π β v, w⟫ = ⟪v, π β w⟫ := fun β => (hB.isEquivariantProjection β).2.1
  have hid : ∀ β (v : V), π β (π β v) = π β v := fun β v => clm_congr_apply (hB.isEquivariantProjection β).1 v
  have hs : ∀ v : V, ∑ γ, π γ v = v := fun v => by
    have := clm_congr_apply hB.sum_eq_one v
    simpa [ContinuousLinearMap.sum_apply] using this
  have key : ∀ v : V, ‖v‖ ^ 2 = ∑ γ, ‖π γ v‖ ^ 2 := fun v => by
    have h1 : ∀ γ, ‖π γ v‖ ^ 2 = ⟪π γ v, v⟫ := fun γ => by
      rw [← real_inner_self_eq_norm_sq, hsym γ v (π γ v), hid]
      exact real_inner_comm _ _
    simp_rw [h1]
    rw [← sum_inner, hs, real_inner_self_eq_norm_sq]
  have hle : ∑ γ ∈ ({β, β'} : Finset (Fin n)), ‖π γ (π β' w)‖ ^ 2 ≤ ∑ γ, ‖π γ (π β' w)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair h, hid, ← key] at hle
  have h0 : ‖π β (π β' w)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h0)

theorem norm_subrepresentation_proj_one_eq {P₁ : QuaternionicRepresentation r s₁ V₁} {P : QuaternionicRepresentation r s V} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
    {ρ : V →L[ℝ] V₁} {π : Fin 3 → V →L[ℝ] V} (h : IsSubrepresentation P₁ P σ ι ρ) (hB : P.IrreducibleDecomposition 3 π)
    (hr : ι ∘L ρ = π 0 + π 1) (v : V) : ‖(ρ ∘L π 1 ∘L ι) (ρ v)‖ = ‖π 1 v‖ := by
  have e1 : ∀ y, ι (ρ y) = π 0 y + π 1 y := fun y => clm_congr_apply hr y
  have hid : π 1 (π 1 v) = π 1 v := clm_congr_apply (hB.isEquivariantProjection 1).1 v
  have e2 : (ρ ∘L π 1 ∘L ι) (ρ v) = ρ (π 1 v) := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [e1, map_add, proj_proj_eq_zero_of_ne hB (by decide : (1 : Fin 3) ≠ 0), hid, zero_add]
  rw [e2, ← isSubrepresentation_norm_apply h, e1, proj_proj_eq_zero_of_ne hB (by decide : (0 : Fin 3) ≠ 1), hid, zero_add]

theorem norm_retract_eq_norm_proj_two {Q : QuaternionicRepresentation r s W} {P : QuaternionicRepresentation r s V} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W}
    {π : Fin 3 → V →L[ℝ] V} (h : IsSubrepresentation Q P id ι' ρ') (hr : ι' ∘L ρ' = π 2) (v : V) :
    ‖ρ' v‖ = ‖π 2 v‖ := by
  rw [← isSubrepresentation_norm_apply h, ← clm_congr_apply hr v]
  rfl

theorem inner_self_sumMap_eq_norm_sq_add {A A' C C' : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup A'] [InnerProductSpace ℝ A'] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup C'] [InnerProductSpace ℝ C'] (f : A →L[ℝ] A') (g : C →L[ℝ] C') (w : OrthogonalSum A C) :
    ⟪orthogonalSumMap f g w, orthogonalSumMap f g w⟫ = ‖f w.fst‖ ^ 2 + ‖g w.snd‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
  simp [orthogonalSumMap, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]
end

theorem eq_of_denseRange_of_continuous {A H : Type} [TopologicalSpace H] {f : A → H} (hd : DenseRange f) {g h : H → ℝ}
    (hg : Continuous g) (hh : Continuous h) (e : ∀ u, g (f u) = h (f u)) (z : H) : g z = h z :=
  congrFun (hd.equalizer hg hh (funext e)) z
end BlockNormExtension
end MonopoleEquations
