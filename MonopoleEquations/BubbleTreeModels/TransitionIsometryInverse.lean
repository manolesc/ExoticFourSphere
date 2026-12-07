import MonopoleEquations.BubbleTreeModels.RootDensityAtomDecomposition
import MonopoleEquations.BubbleTreeModels.SectionPairingBound
open scoped ContDiff Topology RealInnerProductSpace NNReal Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k d n : ℕ} {D : Set (StandardInnerSpace d)}
  {B₀ : B.EquivalentOffFinite} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
  {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace}
  {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
  {x₀ : StandardInnerSpace d} {U : Set (StandardInnerSpace d)} {Θ : Type} {G : StandardInnerSpace d → Θ → Prop}

theorem mem_chart_source_of_chartExtendByZero_ne_zero {a : Fin 𝒜.numCharts} {f : RealFourSpace → ℝ} {q : X} (h : chartExtendByZero 𝒜 a f q ≠ 0) : q ∈ (𝒜.chart a).source := by
  by_contra h'
  exact h (by simp [chartExtendByZero, h'])

theorem norm_leftRightMulCLM_liftedTransition_and_det_eq_one [hA : Fact LeftRightMulIsDoubleCover] {a b : Fin 𝒜.numCharts} {w : RealFourSpace} (hw : w ∈ 𝒜.overlap b a) :
    (∀ u, ‖leftRightMulCLM (1 * (B₀.1.liftedTransition b a w).1) (1 * (B₀.1.liftedTransition b a w).2.1) u‖ = ‖u‖) ∧
      (leftRightMulCLM (1 * (B₀.1.liftedTransition b a w).1) (1 * (B₀.1.liftedTransition b a w).2.1)).det = 1 := by
  have hu := SampleFunctionalBounds.norm_eq_one_of_mem_unitary_spinGaugeMonoid (B₀.1.liftedTransition_mem_unitary b a w hw)
  have := hA.out.2.2.1 (1 * (B₀.1.liftedTransition b a w).1) (1 * (B₀.1.liftedTransition b a w).2.1) (by rw [one_mul]; exact hu.1)
    (by rw [one_mul]; exact hu.2.1)
  exact ⟨this.1, this.2.1⟩

theorem contDiffOn_inverse_leftRightMulCLM_liftedTransition [Fact LeftRightMulIsDoubleCover] (a b : Fin 𝒜.numCharts) (h𝒜 : 𝒜.IsAdmissible) :
    ContDiffOn ℝ ∞ (fun w => (leftRightMulCLM (1 * (B₀.1.liftedTransition b a w).1) (1 * (B₀.1.liftedTransition b a w).2.1)).inverse) (𝒜.overlap b a) := by
  have hk := B₀.1.contDiffOn_liftedTransition b a
  have hpair : ContDiffOn ℝ ∞ (fun w => ((1 : ℍ) * (B₀.1.liftedTransition b a w).1, (1 : ℍ) * (B₀.1.liftedTransition b a w).2.1))
      (𝒜.overlap b a) := (contDiffOn_const.mul (contDiff_fst.comp_contDiffOn hk)).prodMk
      (contDiffOn_const.mul (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)))
  have h1 : ContDiffOn ℝ ∞ ((fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) ∘
      (fun w => ((1 : ℍ) * (B₀.1.liftedTransition b a w).1, (1 : ℍ) * (B₀.1.liftedTransition b a w).2.1))) (𝒜.overlap b a) :=
    contDiff_leftRightMulCLM.comp_contDiffOn hpair
  intro w hw
  obtain ⟨M, hM⟩ := BubbleTreeContinuity.isInvertible_of_norm_map_eq (norm_leftRightMulCLM_liftedTransition_and_det_eq_one (B₀ := B₀) hw).1
  have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      (leftRightMulCLM (1 * (B₀.1.liftedTransition b a w).1) (1 * (B₀.1.liftedTransition b a w).2.1)) := hM ▸ contDiffAt_map_inverse M
  exact h2.comp_contDiffWithinAt w (h1 w hw)

theorem norm_inverse_apply_of_isometry {L : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ u, ‖L u‖ = ‖u‖) (w : RealFourSpace) : ‖L.inverse w‖ = ‖w‖ := by
  obtain ⟨M, rfl⟩ := BubbleTreeContinuity.isInvertible_of_norm_map_eq h
  rw [ContinuousLinearMap.inverse_equiv, ← h]
  simp

end MonopoleEquations.WeightDistControl
