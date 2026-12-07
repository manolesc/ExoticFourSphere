import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
import MonopoleEquations.BubblingCompactness.ParallelTransportExistence
import MonopoleEquations.BubblingCompactness.GaugeAlgebraBracket
open scoped Topology
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportEquation
variable {r s : ℕ}

theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := ParallelTransportIntegralEquation.star_toGaugeAlgebra ξ

theorem norm_unitary_mul {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (a : GaugeAmbientAlgebra r s) : ‖u * a‖ = ‖a‖ :=
  CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ a

theorem norm_mul_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (a : GaugeAmbientAlgebra r s) : ‖a * u‖ = ‖a‖ :=
  CStarRing.norm_mul_coe_unitary a ⟨u, hu⟩

theorem hasDerivWithinAt_star {S : ℝ → GaugeAmbientAlgebra r s} {S' : GaugeAmbientAlgebra r s} {σ : ℝ} {u : Set ℝ}
    (hS : HasDerivWithinAt S S' u σ) : HasDerivWithinAt (fun τ => star (S τ)) (star S') u σ :=
  ParallelTransportIntegralEquation.starL.hasFDerivAt.comp_hasDerivWithinAt σ hS

theorem hasDerivWithinAt_star_mul {S T : ℝ → GaugeAmbientAlgebra r s} {S' T' : GaugeAmbientAlgebra r s} {σ : ℝ} {u : Set ℝ}
    (hS : HasDerivWithinAt S S' u σ) (hT : HasDerivWithinAt T T' u σ) :
    HasDerivWithinAt (fun τ => star (S τ) * T τ) (star S' * T σ + star (S σ) * T') u σ :=
  (hasDerivWithinAt_star hS).mul hT

theorem eq_apply_zero_of_hasDerivWithinAt_zero {f : ℝ → GaugeAmbientAlgebra r s}
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) σ) :
    ∀ σ ∈ Icc (0 : ℝ) 1, f σ = f 0 := by
  have hc : ContinuousOn f (Icc 0 1) := fun σ hσ => (h σ hσ).continuousWithinAt
  refine constant_of_has_deriv_right_zero hc fun σ hσ => ?_
  exact (h σ (Ico_subset_Icc_self hσ)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE hσ.2) (Icc_subset_Icc hσ.1 le_rfl))

theorem star_mul_eq_one_of_isParallelTransportSolution {b : ℝ → InfinitesimalGaugeAlgebra r s} {S T : ℝ → GaugeAmbientAlgebra r s} (hS : IsParallelTransportSolution b S) (hT : IsParallelTransportSolution b T) :
    ∀ σ ∈ Icc (0 : ℝ) 1, star (S σ) * T σ = 1 := by
  have h := eq_apply_zero_of_hasDerivWithinAt_zero (f := fun τ => star (S τ) * T τ) fun σ hσ => by
    have h := hasDerivWithinAt_star_mul (hS.2 σ hσ) (hT.2 σ hσ)
    convert h using 1
    rw [star_mul, star_neg, star_toGaugeAlgebra]; noncomm_ring
  intro σ hσ
  rw [h σ hσ]; simp [hS.1, hT.1]

theorem mem_unitary_of_isParallelTransportSolution {b : ℝ → InfinitesimalGaugeAlgebra r s} {T : ℝ → GaugeAmbientAlgebra r s} (hT : IsParallelTransportSolution b T) :
    ∀ σ ∈ Icc (0 : ℝ) 1, T σ ∈ unitary (GaugeAmbientAlgebra r s) := fun σ hσ =>
  have h := star_mul_eq_one_of_isParallelTransportSolution hT hT σ hσ
  Unitary.mem_iff.mpr ⟨h, ParallelTransportIntegralEquation.mul_eq_one_comm_of_mul_eq_one h⟩

theorem eqOn_of_isParallelTransportSolution {b : ℝ → InfinitesimalGaugeAlgebra r s} {S T : ℝ → GaugeAmbientAlgebra r s} (hS : IsParallelTransportSolution b S) (hT : IsParallelTransportSolution b T) :
    EqOn S T (Icc 0 1) := fun σ hσ => by
  have h1 := star_mul_eq_one_of_isParallelTransportSolution hT hS σ hσ
  have h2 := (Unitary.mem_iff.mp (mem_unitary_of_isParallelTransportSolution hT σ hσ)).2
  calc S σ = (T σ * star (T σ)) * S σ := by rw [h2, one_mul]
    _ = T σ := by rw [mul_assoc, h1, mul_one]

theorem parallelTransport_eq_of_isParallelTransportSolution {b : ℝ → InfinitesimalGaugeAlgebra r s} {T : ℝ → GaugeAmbientAlgebra r s} (hT : IsParallelTransportSolution b T) : parallelTransport b = T 1 := by
  unfold parallelTransport
  exact eqOn_of_isParallelTransportSolution (Classical.epsilon_spec (p := IsParallelTransportSolution b) ⟨T, hT⟩) hT ⟨zero_le_one, le_rfl⟩

open ParallelTransportIntegralEquation in
theorem exists_isParallelTransportSolution {b : ℝ → InfinitesimalGaugeAlgebra r s} (hb : ContinuousOn b (Icc 0 1)) : ∃ T, IsParallelTransportSolution b T := by
  let β : UnitIntervalPathSpace r s := ⟨fun σ => InfinitesimalGaugeAlgebra.toGaugeAlgebra (b σ.1), (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.comp_continuousOn hb).domRestrict⟩
  set ψ := integralEquationSolution β
  have hψ : ψ = 1 + mulPrimitiveOperator β ψ := integralEquationSolution_eq β
  have hF : Continuous fun u => extendToReal ψ u * extendToReal β u := (continuous_extendToReal _).mul (continuous_extendToReal _)
  have heq : ∀ σ ∈ Icc (0 : ℝ) 1, extendToReal ψ σ = 1 + ∫ u in (0 : ℝ)..σ, extendToReal ψ u * extendToReal β u := by
    intro σ hσ
    rw [extendToReal_of_mem_Icc _ hσ]
    conv_lhs => rw [hψ]
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply, mulPrimitiveOperator_apply]
  refine ⟨fun σ => star (extendToReal ψ σ), ?_, fun σ hσ => ?_⟩
  · show star (extendToReal ψ 0) = 1
    rw [heq 0 ⟨le_rfl, zero_le_one⟩]; simp
  · have h1 : HasDerivWithinAt (extendToReal ψ) (extendToReal ψ σ * extendToReal β σ) (Icc 0 1) σ :=
      ((hF.integral_hasStrictDerivAt 0 σ).hasDerivAt.const_add 1).hasDerivWithinAt.congr
        (fun τ hτ => heq τ hτ) (heq σ hσ)
    have h2 := hasDerivWithinAt_star h1
    convert h2 using 1
    rw [star_mul, extendToReal_of_mem_Icc β hσ]
    show _ = star (InfinitesimalGaugeAlgebra.toGaugeAlgebra (b σ)) * star (extendToReal ψ σ)
    rw [star_toGaugeAlgebra, neg_mul]

end ParallelTransportEquation
end MonopoleEquations
