import MonopoleEquations.ConnectionsAndCurvature.ConformalCurvatureTensor
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalCurvature

variable {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}

theorem curvature_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : curvature e (0 : Connection ℝ) x i j = 0 := by
  simp [curvature]

theorem secondCovariantDeriv_zero_symm [Fact CurvatureIdentities] (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) {x : RealFourSpace} (hx : x ∈ U)
    (a b : Fin 4) : iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x a b = iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x b a := by
  have := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature (Γ := (0 : Connection ℝ)) h
    (contDiffOn_const (c := (0 : Fin 4 → ℝ →L[ℝ] ℝ))) hφ x hx a b
  rw [curvature_zero] at this
  simpa [sub_eq_zero] using this

theorem scalarCurvature_conformalRescale [Fact CurvatureOfInducedConnections] (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ x ∈ U, 0 < φ x) (x : RealFourSpace) (hx : x ∈ U) : (e.conformalRescale φ).scalarCurvature x = φ x ^ 2 * e.scalarCurvature x +
      6 * φ x * divCovariantDeriv e (0 : Connection ℝ) φ x - 12 * ‖covariantDeriv e (0 : Connection ℝ) φ x‖ ^ 2 := by
  simp only [Frame.scalarCurvature, Frame.contractedCurvature, curvatureTensor_conformalRescale h hφ hpos x hx, traceSecondCovariantDeriv_eq_sum, Fin.sum_univ_four]
  simp
  ring

theorem curvatureSelfDualBlock_conformalRescale [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ x ∈ U, 0 < φ x) (x : RealFourSpace) (hx : x ∈ U) (a b : Fin 3) :
    (e.conformalRescale φ).curvatureSelfDualBlock x a b + (if a = b then (e.conformalRescale φ).scalarCurvature x / 6 else 0) =
      φ x ^ 2 * (e.curvatureSelfDualBlock x a b + if a = b then e.scalarCurvature x / 6 else 0) := by
  rw [scalarCurvature_conformalRescale h hφ hpos x hx]
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Fin 4 → ℝ, ∀ a b, iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x a b = S a b + S b a :=
    ⟨fun a b => iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x a b / 2, fun a b => by
      have := secondCovariantDeriv_zero_symm h hφ hx a b; simp only; linarith⟩
  fin_cases a <;> fin_cases b <;>
    simp [Frame.curvatureSelfDualBlock, selfDualComponents, Frame.curvatureAsTensor, Frame.scalarCurvature, Frame.contractedCurvature, Fin.sum_univ_four,
      curvatureTensor_conformalRescale h hφ hpos x hx, traceSecondCovariantDeriv_eq_sum, hS] <;> ring

theorem curvatureAntiSelfDualBlock_conformalRescale [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ x ∈ U, 0 < φ x) (x : RealFourSpace) (hx : x ∈ U) (a b : Fin 3) :
    (e.conformalRescale φ).curvatureAntiSelfDualBlock x a b + (if a = b then (e.conformalRescale φ).scalarCurvature x / 6 else 0) =
      φ x ^ 2 * (e.curvatureAntiSelfDualBlock x a b + if a = b then e.scalarCurvature x / 6 else 0) := by
  rw [scalarCurvature_conformalRescale h hφ hpos x hx]
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Fin 4 → ℝ, ∀ a b, iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x a b = S a b + S b a :=
    ⟨fun a b => iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x a b / 2, fun a b => by
      have := secondCovariantDeriv_zero_symm h hφ hx a b; simp only; linarith⟩
  fin_cases a <;> fin_cases b <;>
    simp [Frame.curvatureAntiSelfDualBlock, antiSelfDualComponents, Frame.curvatureAsTensor, Frame.scalarCurvature, Frame.contractedCurvature, Fin.sum_univ_four,
      curvatureTensor_conformalRescale h hφ hpos x hx, traceSecondCovariantDeriv_eq_sum, hS] <;> ring

end ConformalCurvature
end MonopoleEquations
