import MonopoleEquations.ConnectionsAndCurvature.MomentMapNonvanishingHypotheses
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorProjectionParallel
variable {r s : ℕ}

def factorIndicator (f : Fin r) : GaugeFactor r s → ℝ := fun g => if g = .inl f then 1 else 0

def factorProjection (f : Fin r) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := InfinitesimalGaugeAlgebra.couplingScale (factorIndicator f)

def endTrace (T : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) : ℝ := LinearMap.trace ℝ (InfinitesimalGaugeAlgebra r s) (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s)

theorem factorProjection_apply (f : Fin r) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) :
    factorProjection f ξ α = (if α.factor = .inl f then 1 else 0) * ξ α := rfl

theorem factorProjection_mul_self (f : Fin r) : factorProjection (s := s) f * factorProjection f = factorProjection f := by
  ext1 ξ; ext α
  show factorProjection f (factorProjection f ξ) α = factorProjection f ξ α
  simp only [factorProjection_apply]; split_ifs <;> ring

theorem factorProjection_basisVector_inl (f : Fin r) (m : Fin 3) : factorProjection (s := s) f (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = InfinitesimalGaugeAlgebra.basisVector (.inl (f, m)) := by
  ext α; rw [factorProjection_apply]
  by_cases h : α = .inl (f, m)
  · subst h; simp [GaugeAlgebraBasisIndex.factor]
  · simp [InfinitesimalGaugeAlgebra.basisVector, h]

theorem factorProjection_comm_adjointAction (f : Fin r) (g : GaugeAmbientAlgebra r s) : factorProjection f * InfinitesimalGaugeAlgebra.adjointAction g = InfinitesimalGaugeAlgebra.adjointAction g * factorProjection f := by
  ext1 ξ; exact InfinitesimalGaugeAlgebra.couplingScale_adjointAction _ g ξ

theorem factorProjection_comp_bracket (f : Fin r) (η : InfinitesimalGaugeAlgebra r s) : factorProjection f ∘L InfinitesimalGaugeAlgebra.bracket η = InfinitesimalGaugeAlgebra.bracket η ∘L factorProjection f := by
  ext1 ξ; exact InfinitesimalGaugeAlgebra.couplingScale_bracket _ η ξ

theorem inner_factorProjection_left (f : Fin r) (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪factorProjection f ξ, η⟫ = ⟪ξ, factorProjection f η⟫ := InfinitesimalGaugeAlgebra.inner_couplingScale _ ξ η

theorem factorProjection_eq_zero (f : Fin r) (ξ : InfinitesimalGaugeAlgebra r s) (h : ∀ m, ξ (.inl (f, m)) = 0) : factorProjection f ξ = 0 := by
  ext α; rw [factorProjection_apply]
  rcases α with ⟨g, m⟩ | b
  · by_cases hg : g = f
    · subst hg; simp [h]
    · simp [GaugeAlgebraBasisIndex.factor, hg]
  · simp [GaugeAlgebraBasisIndex.factor]

theorem endTrace_factorProjection (f : Fin r) : endTrace (factorProjection (s := s) f) = 3 := by
  unfold endTrace
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (GaugeAlgebraBasisIndex r s) ℝ).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, factorProjection_apply, Fintype.sum_sum_type, GaugeAlgebraBasisIndex.factor]
  rw [show (Finset.univ.filter fun x : Fin r × Fin 3 => x.1 = f) = {f} ×ˢ Finset.univ from
    (by ext ⟨a, b⟩; simp [eq_comm])]
  simp

theorem endTrace_eq_finrank_range_of_idempotent {T : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} (hT : T * T = T) :
    endTrace T = (Module.finrank ℝ (LinearMap.range (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s)) : ℝ) := by
  have hi : IsIdempotentElem (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s) := by
    show (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s) * T = T
    rw [← ContinuousLinearMap.toLinearMap_mul, hT]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hi).trace

theorem eq_zero_of_idempotent_of_endTrace_eq_zero {T : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} (hT : T * T = T) (h0 : endTrace T = 0) : T = 0 := by
  rw [endTrace_eq_finrank_range_of_idempotent hT] at h0
  have h' : Module.finrank ℝ (LinearMap.range (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s)) = 0 := by exact_mod_cast h0
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h'
  ext1 ξ
  simpa using LinearMap.congr_fun h' ξ

theorem exists_unit_apply_eq_inner_smul_of_endTrace_eq_one {T : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} (hT : T * T = T) (hs : ∀ ξ η, ⟪T ξ, η⟫ = ⟪ξ, T η⟫)
    (h1 : endTrace T = 1) : ∃ v : InfinitesimalGaugeAlgebra r s, ‖v‖ = 1 ∧ ∀ w, T w = ⟪v, w⟫ • v := by
  rw [endTrace_eq_finrank_range_of_idempotent hT] at h1
  have h1' : Module.finrank ℝ (LinearMap.range (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s)) = 1 := by
    exact_mod_cast h1
  obtain ⟨w₀, hv0, hall⟩ := finrank_eq_one_iff'.1 h1'
  set u : InfinitesimalGaugeAlgebra r s := (w₀ : InfinitesimalGaugeAlgebra r s) with hu
  have hu0 : u ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hTu : T u = u := by
    obtain ⟨y, hy⟩ := w₀.2
    have : T u = T (T y) := by rw [hu, ← hy]; rfl
    rw [this, ← ContinuousLinearMap.mul_apply, hT]; exact hy
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  refine ⟨‖u‖⁻¹ • u, ?_, fun w => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · obtain ⟨c, hc⟩ := hall ⟨T w, LinearMap.mem_range_self (T : InfinitesimalGaugeAlgebra r s →ₗ[ℝ] InfinitesimalGaugeAlgebra r s) w⟩
    have hTw : T w = c • u := by
      have := congrArg Subtype.val hc; simpa [hu] using this.symm
    have hin : ⟪u, w⟫ = c * ‖u‖ ^ 2 := by
      have e1 : ⟪u, w⟫ = ⟪T u, w⟫ := by rw [hTu]
      rw [e1, hs, hTw, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hTw, inner_smul_left, smul_smul, hin]
    congr 1
    simp only [conj_trivial]
    field_simp

theorem endTrace_eq_of_conj {T T' K K' : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} (h1 : K * K' = 1) (h2 : K' * K = 1)
    (h : T * K = K * T') : endTrace T = endTrace T' := by
  have hT : T = K * (T' * K') := by rw [← mul_assoc, ← h, mul_assoc, h1, mul_one]
  unfold endTrace
  rw [hT, ContinuousLinearMap.toLinearMap_mul, LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul,
    mul_assoc, h2, mul_one]

theorem endTrace_sub (T T' : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) : endTrace (T - T') = endTrace T - endTrace T' := by
  simp [endTrace]

end FactorProjectionParallel
end MonopoleEquations
