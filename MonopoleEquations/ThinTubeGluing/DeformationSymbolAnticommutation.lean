import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.ConnectionsAndCurvature.DeformationExpansion
import MonopoleEquations.ConnectionsAndCurvature.TransitionFieldEquations
import MonopoleEquations.ConnectionsAndCurvature.TransitionConnectionCovariance
import MonopoleEquations.ConnectionsAndCurvature.GaugeConnectionIdentities
import MonopoleEquations.ConnectionsAndCurvature.SelfDualCodifferentialIdentities
import MonopoleEquations.ConnectionsAndCurvature.PrincipalSymbolEquivariance
import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthIdentities
import MonopoleEquations.ConnectionsAndCurvature.BilinearProductRule
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCommutator
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryCurvatureNaturality
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.TwoFormDecomposition
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.ConnectionsAndCurvature.InducedConnectionCurvature
import MonopoleEquations.ConnectionsAndCurvature.CurvatureTensorSymmetries
import MonopoleEquations.ConnectionsAndCurvature.ParallelMapProperties
import MonopoleEquations.ConnectionsAndCurvature.CotangentTensorPowerRebracketing
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorStructure
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {U : Set RealFourSpace}

theorem contDiffOn_toLp_prod {f : RealFourSpace → W} {g : RealFourSpace → W'} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (f x, g x) : WithLp 2 (W × W'))) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.contDiff.comp_contDiffOn (hf.prodMk hg)

theorem contDiffOn_withLp_fst {f : RealFourSpace → WithLp 2 (W × W')} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => (f x).fst) U :=
  (orthogonalSumFst W W').contDiff.comp_contDiffOn hf

theorem contDiffOn_withLp_snd {f : RealFourSpace → WithLp 2 (W × W')} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => (f x).snd) U :=
  (orthogonalSumSnd W W').contDiff.comp_contDiffOn hf

theorem satisfiesAnticommutationRelations_of_adjoint (γ : Fin 4 → W →L[ℝ] W') (γs : Fin 4 → W' →L[ℝ] W)
    (adj : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫)
    (cliff : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0) :
    SatisfiesAnticommutationRelations γ := by
  intro i j v w
  rw [adj i v, adj j v, ← inner_add_right, cliff i j w]
  split_ifs <;> simp [inner_smul_right]
end

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext m
  simp only [leftRightMulCLM, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, piLpProj_apply, smul_eq_mul, ContinuousLinearMap.one_apply]
  fin_cases m <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four]

theorem frameChange_one_one (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) : SpinGaugeMonoid.frameChange (fun y => ((1 : ℍ), (1 : ℍ), g y)) x = 1 := by
  simp [SpinGaugeMonoid.frameChange, leftRightMulCLM_one_one]

theorem pullback_frameChange_one_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W)
    (g : RealFourSpace → GaugeAmbientAlgebra 2 2) : Γ.pullback id (SpinGaugeMonoid.frameChange fun y => ((1 : ℍ), (1 : ℍ), g y)) = Γ := by
  funext x i
  simp only [Connection.pullback, frameChange_one_one, ContinuousLinearMap.one_apply, id]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [EuclideanSpace.single_apply, Ne.symm hj]
  · simp

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  simp only [selfDualTensorMap, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    piLpProj_apply]
  fin_cases a <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem positiveAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  simp [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem negativeAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.negativeAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  simp [QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem fieldSymmetryAction_one_one_fst_eq_ad (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst i = InfinitesimalGaugeAlgebra.adjointAction g (v.fst i) := by
  simp only [fieldSymmetryAction, star_one, leftRightMulCLM_one_one]
  exact cotangentTensorMap_one_apply _ _ _

theorem fieldSymmetryAction_one_one_snd (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).snd = bifundamentalDoubletFirstRep.groupAction g v.snd := by
  simp only [fieldSymmetryAction, positiveAction_one_one]; rfl

theorem equationSymmetryAction_one_one_fst_eq_ad (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) (a : Fin 3) :
    (equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) y).fst a = InfinitesimalGaugeAlgebra.adjointAction g (y.fst a) := by
  simp only [equationSymmetryAction]
  exact selfDualTensorMap_one_apply _ _ _

theorem equationSymmetryAction_one_one_snd (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) : (equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) y).snd = bifundamentalDoubletFirstRep.groupAction g y.snd := by
  simp only [equationSymmetryAction, negativeAction_one_one]; rfl

theorem satisfiesAnticommutationRelations_deformationSymbol : SatisfiesAnticommutationRelations deformationSymbol := by
  have hD := (Fact.out : CodiffSelfDualIdentities).selfDual_hasParallelAnticommutingSymbol Frame.flat Set.univ (0 : Connection GaugeAlgebra)
  have hG := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol (P := bifundamentalDoubletFirstRep) Frame.flat Set.univ (0 : GaugePotential 2 2) bifundamentalDoubletFirstRep_isQuaternionicUnitary
  have c1 := satisfiesAnticommutationRelations_of_adjoint _ _ hD.inner_apply_eq_inner_adjoint hD.adjoint_comp_add_adjoint_comp
  have c2 := satisfiesAnticommutationRelations_of_adjoint _ _ hG.inner_apply_eq_inner_adjoint hG.adjoint_comp_add_adjoint_comp
  intro i j v w
  have e1 := c1 i j v.fst w.fst
  have e2 := c2 i j v.snd w.snd
  have key : ∀ k l (u u' : FieldSpace), ⟪deformationSymbol k u, deformationSymbol l u'⟫ =
      ⟪codiffSelfDualSymbol GaugeAlgebra k u.fst, codiffSelfDualSymbol GaugeAlgebra l u'.fst⟫ + ⟪bifundamentalDoubletFirstRep.symbol k u.snd, bifundamentalDoubletFirstRep.symbol l u'.snd⟫ :=
    fun k l u u' => WithLp.prod_inner_apply (deformationSymbol k u) (deformationSymbol l u')
  have hv : ⟪v, w⟫ = ⟪WithLp.fst v, WithLp.fst w⟫ + ⟪WithLp.snd v, WithLp.snd w⟫ :=
    WithLp.prod_inner_apply v w
  rw [key, key, hv]
  split_ifs at e1 e2 ⊢ <;> linarith

end DeformationOperatorStructure
end MonopoleEquations
