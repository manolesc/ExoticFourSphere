import MonopoleEquations.APrioriEstimates.LocalDerivBounds
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem eventually_jet_of_small_antiSelfDualEnergy {τ : GaugeFactor r s → ℝ} {ε₀ : ℝ}
    (hS : ∀ K₃ ρ₀ : ℝ, 0 < ρ₀ → ∃ r₀ > 0, r₀ ≤ ρ₀ ∧ ∀ (k : ℕ) (K : ℝ), ∃ t : ℝ,
      ∀ (D : LocalConfiguration r s V) NF ND (x : RealFourSpace), D.domain = ball x ρ₀ →
      D.IsPerturbedSolution P τ NF ND 8 K₃ → D.IsPerturbedSolution P τ NF ND (k + 3) K → K₃ ≤ K → (∀ y ∈ D.domain, 2 * ‖D.spinor y‖ ≤ K₃) →
      (∀ ρ < ρ₀, (∫ y in ball x ρ, ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 * D.frame.volumeDensity y) ≤ ε₀) → ∀ y ∈ ball x r₀, D.FieldJetBound P k y t)
    (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hM : CompatibleMetric.IsSmoothFamily M)
    (hN : IsEquivariantPointwisePerturbation B N) (z : ℕ → ℝ × Configuration 𝒜 r s V) (t₀ K : ℝ) (l : Filter ℕ)
    (hz : Tendsto (fun k => (z k).1) l (𝓝 t₀))
    (hsol : ∀ k, (M (z k).1).IsPerturbedSolution τ 0 (N (z k).1) (z k).2 ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(z k).2.matterField a x‖ ≤ K)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hE : ∃ ρ > 0, closedBall x ρ ⊆ 𝒜.chartTarget a ∧ ∀ᶠ k in l,
      (∫ y in ball x ρ, ‖antiSelfDualFieldStrength ((M (z k).1).frame a) ((z k).2.potential a) y‖ ^ 2 * ((M (z k).1).frame a).volumeDensity y) ≤ ε₀) :
    ∃ ρ > 0, ∀ d, ∃ t, ∀ᶠ n in l, ∀ y ∈ ball x ρ, ((M (z n).1).localConfiguration (z n).2 a).FieldJetBound P d y t := by
  obtain ⟨ρ, hρ, hcb, hEv⟩ := hE
  have hT : ∀ᶠ n in l, (z n).1 ∈ Icc (t₀ - 1) (t₀ + 1) := hz (Icc_mem_nhds (by linarith) (by linarith))
  have hGd := fun d => exists_hasLocalDerivBounds hM hN |K| a x ρ hcb t₀ d
  choose Cg hCg using hGd
  obtain ⟨r₀, hr₀, -, H⟩ := hS (max (Cg 8) (2 * |K|)) ρ hρ
  refine ⟨r₀, hr₀, fun d => ?_⟩
  obtain ⟨t, ht⟩ := H d (max (Cg (d + 3)) (max (Cg 8) (2 * |K|)))
  refine ⟨t, ?_⟩
  filter_upwards [hT, hEv] with n hn hen
  have habs : |K| ≤ max (Cg 8) (2 * |K|) := le_trans (by linarith [abs_nonneg K]) (le_max_right _ _)
  have P8 := isPerturbedSolution_ball_of_isPerturbedSolution hP hN (hsol n).1 (hsol n).2 hcb ((hCg 8 _ hn).mono (le_max_left _ _)) habs
  have Pd := isPerturbedSolution_ball_of_isPerturbedSolution hP hN (hsol n).1 (hsol n).2 hcb ((hCg (d + 3) _ hn).mono (le_max_left _ _))
    (habs.trans (le_max_right _ _))
  have h2 : ∀ y ∈ ball x ρ, 2 * ‖(z n).2.matterField a y‖ ≤ max (Cg 8) (2 * |K|) := fun y hy => by
    have := (hsol n).2 a y (ball_subset_closedBall.trans hcb hy)
    have := le_abs_self K
    exact le_trans (by linarith) (le_max_right _ _)
  have hJ := ht _ _ _ x rfl P8 Pd (le_max_right _ _) h2
    (fun ρ' hρ' => (integral_antiSelfDualFieldStrength_sq_ball_mono ((M (z n).1).frame_isSmoothOn a) ((hsol n).1.1.isConnection.smooth a) hcb hρ'.le).trans hen)
  intro y hy
  exact ⟨(hJ y hy).fieldStrength_jetLe, (hJ y hy).spinor_jetLe⟩

end FibreCutoffPerturbation
end MonopoleEquations
