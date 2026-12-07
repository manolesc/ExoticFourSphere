import MonopoleEquations.RadialAndCylinderGauges.DeformationFirstOrderComponents
import MonopoleEquations.ConnectionsAndCurvature.DeformationExpansion
import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthIdentities
import MonopoleEquations.ConnectionsAndCurvature.GaugeConnectionIdentities
import MonopoleEquations.ConnectionsAndCurvature.BilinearProductRule
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCommutator
import MonopoleEquations.ConnectionsAndCurvature.InducedConnectionCurvature
import MonopoleEquations.ConnectionsAndCurvature.CurvatureTensorSymmetries
import MonopoleEquations.ConnectionsAndCurvature.ParallelMapProperties
import MonopoleEquations.ConnectionsAndCurvature.TwoFormDecomposition
import MonopoleEquations.ConnectionsAndCurvature.CotangentTensorPowerRebracketing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LinearizedEquationsComplexCoords
open PlanarFieldEquations

theorem orthogonalSum_ext {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  apply WithLp.ofLp_injective; exact Prod.ext h1 h2

theorem half_smul_selfDualPart_antisymmetrize_bracket (u : Fin 4 → GaugeAlgebra) :
    (1 / 2 : ℝ) • selfDualComponents GaugeAlgebra (antisymmetrize GaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (u i) (u j))) =
    selfDualComponents GaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (u i) (u j)) := by
  have h : antisymmetrize GaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (u i) (u j)) =
      (2 : ℝ) • (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (u i) (u j) : CotangentTensor (CotangentTensor GaugeAlgebra)) := by
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    simp only [antisymmetrize, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      PiLp.smul_apply]
    rw [InfinitesimalGaugeAlgebra.bracket_anticomm (u j) (u i)]; module
  rw [h, map_smul, smul_smul]; norm_num

theorem toLp_gaugeFixingCondition_linearizedEquations (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) :
    (WithLp.toLp 2 (WithLp.toLp 2 (gaugeFixingCondition t m c v z, (linearizedEquations t m c v z).fst), (linearizedEquations t m c v z).snd) : DeformationTarget) =
    deformationFirstOrderPart m c v z + deformationMassPart t (spinorField c z) (v z) := by
  simp only [gaugeFixingCondition, linearizedEquations, deformationFirstOrderPart, deformationMassPart, QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, complexCoord_complexEmbedding, spinorField, liftedSpinor]
  apply orthogonalSum_ext
  · apply orthogonalSum_ext
    · simp only [WithLp.add_fst, WithLp.toLp_fst]; module
    · simp only [WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst, WithLp.toLp_snd]; rfl
  · simp only [WithLp.add_snd, WithLp.toLp_snd]; rfl

theorem fieldEquations_add (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) {z : ℂ} {c v : ℂ → FieldSpace} (hc : DifferentiableAt ℝ c z)
    (hv : DifferentiableAt ℝ v z) : fieldEquations t m (c + v) z = fieldEquations t m c z + linearizedEquations t m c v z + quadraticPart t (v z) := by
  have hq := (Fact.out : DeformationExpansion).equations_add_eq_linear_add_quadratic (P := bifundamentalDoubletFirstRep) t (e := m.orthonormalFrame) (A := liftedPotential c) (a := liftedPotential v)
    (Φ := liftedSpinor c) (φ := liftedSpinor v) (x := complexEmbedding z) QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary (differentiableAt_liftedPotential hc) (differentiableAt_liftedPotential hv) (differentiableAt_liftedSpinor hc) (differentiableAt_liftedSpinor hv)
  have hp : liftedPotential (c + v) = liftedPotential c + liftedPotential v := by funext x; simp [liftedPotential, WithLp.add_fst]
  have hs : liftedSpinor (c + v) = liftedSpinor c + liftedSpinor v := by funext x; simp [liftedSpinor, WithLp.add_snd]
  have hu : (fun y => WithLp.toLp 2 (liftedPotential v y, liftedSpinor v y)) = (fun x => v (planeComplexCoord x)) := rfl
  unfold fieldEquations linearizedEquations quadraticPart
  rw [hp, hs, hq.1, hq.2, hu]
  apply orthogonalSum_ext
  · simp only [WithLp.add_fst, WithLp.toLp_fst, QuaternionicRepresentation.equationQuadraticPart]
    rw [half_smul_selfDualPart_antisymmetrize_bracket (fun i => (v z).fst i)]
    simp only [liftedPotential, liftedSpinor, complexCoord_complexEmbedding]
  · simp only [WithLp.add_snd, WithLp.toLp_snd, QuaternionicRepresentation.equationQuadraticPart, liftedPotential, liftedSpinor, complexCoord_complexEmbedding]

theorem exp_smul_deformationFirstOrderPart_snd [Fact FieldEquationsCoordFormulas] (t : GaugeFactor 2 2 → ℝ) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U)
    {c v : ℂ → FieldSpace} (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) :
    Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c v z).snd = scaledChiralOperator m c (spinorField v) z :=
  (((Fact.out : FieldEquationsCoordFormulas) m U hm t c z hz hc).2.2.2.2.2.2.2 (spinorField v) (differentiableAt_snd_of_complex hv)).1

theorem infinitesimalGaugeAction_eq [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) (c : ℂ → FieldSpace)
    (ξ : ℂ → GaugeAlgebra) (hξ : DifferentiableAt ℝ ξ z) : planarInfinitesimalGaugeAction m c ξ z = WithLp.toLp 2 (WithLp.toLp 2
    ![-(Real.exp (-m.logConformalFactor z) • adjointCovDerivRe m c ξ z), -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (ξ z), -(Real.exp (-m.logConformalFactor z) • adjointCovDerivIm m c ξ z),
      -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (ξ z)], infinitesimalRepresentation (ξ z) (spinorField c z)) := by
  obtain ⟨d0, d1, d2, d3⟩ := orthonormalFrame_directionalDeriv_comp_complexCoord hm hz ξ hξ
  have hE : Real.exp (m.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  apply orthogonalSum_ext
  · refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [planarInfinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, adjointConnection, liftedPotential, d0, d1, d2, d3, complexCoord_complexEmbedding, adjointCovDerivRe, adjointCovDerivIm, potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, map_smul]
    all_goals (try rw [Real.exp_neg]); match_scalars <;> field_simp
  · simp [planarInfinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, complexCoord_complexEmbedding, liftedSpinor, spinorField]

end LinearizedEquationsComplexCoords

open LinearizedEquationsComplexCoords in
theorem linearizationCoordFormulas_holds [Fact WarpedFrameFormulas] [Fact FieldEquationsCoordFormulas] : LinearizationCoordFormulas := by
  intro m U hm t c v z hz hc hv
  exact ⟨fieldEquations_add t m hc hv, toLp_gaugeFixingCondition_linearizedEquations t m c v z, exp_smul_deformationFirstOrderPart_fst_fst hm hz hv, exp_smul_deformationFirstOrderPart_fst_snd_one hm hz hv, exp_smul_deformationFirstOrderPart_fst_snd_zero hm hz hv, exp_smul_deformationFirstOrderPart_fst_snd_two hm hz hv,
    exp_smul_deformationFirstOrderPart_snd t hm hz hc hv, fun ξ hξ => infinitesimalGaugeAction_eq hm hz c ξ hξ⟩

instance instFactLinearizationCoordFormulas [Fact WarpedFrameFormulas] [Fact FieldEquationsCoordFormulas] : Fact LinearizationCoordFormulas := ⟨linearizationCoordFormulas_holds⟩
end MonopoleEquations
