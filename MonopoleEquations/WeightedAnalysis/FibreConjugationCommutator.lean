import MonopoleEquations.WeightedAnalysis.NegationSymmetryDiagonalCoupling
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreNegationSymmetry
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem couplingScale_comm_negationSymmetry_bracket_adjointAction (a : GaugeFactor 2 2 → ℝ) : fieldCouplingScale a ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldCouplingScale a ∧ equationCouplingScale a ∘L equationNegationSymmetry = equationNegationSymmetry ∘L equationCouplingScale a ∧
    InfinitesimalGaugeAlgebra.couplingScale a ∘L gaugeNegationSymmetry = gaugeNegationSymmetry ∘L InfinitesimalGaugeAlgebra.couplingScale a ∧
    IsAdjointPair (InfinitesimalGaugeAlgebra.couplingScale a) (InfinitesimalGaugeAlgebra.couplingScale a) ∧ (∀ a' ξ, InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.couplingScale a' ξ) = InfinitesimalGaugeAlgebra.couplingScale (a * a') ξ) ∧
    (∀ ξ ζ : GaugeAlgebra, InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.couplingScale a ζ) = InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.bracket ξ ζ)) ∧
    ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ ξ : GaugeAlgebra, InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.couplingScale a ξ) = InfinitesimalGaugeAlgebra.couplingScale a (InfinitesimalGaugeAlgebra.adjointAction g ξ) := by
  refine ⟨?_, ?_, ?_, fun ξ ζ => InfinitesimalGaugeAlgebra.inner_couplingScale a ξ ζ, fun a' ξ => InfinitesimalGaugeAlgebra.couplingScale_couplingScale a a' ξ,
    fun ξ ζ => (InfinitesimalGaugeAlgebra.couplingScale_bracket a ξ ζ).symm, fun g _ ξ => (InfinitesimalGaugeAlgebra.couplingScale_adjointAction a g ξ).symm⟩
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, fieldCouplingScale_apply_fst, fieldNegationSymmetry_fst, map_smul, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
    · rfl
  · ext1 u; refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, equationCouplingScale_apply_fst, equationNegationSymmetry_fst, map_smul, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
    · rfl
  · ext1 ξ; simp only [ContinuousLinearMap.comp_apply, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem cotangentTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ w i = κ (w i) := by
  rw [cotangentTensorMap_apply]
  simp

theorem leftRightMulCLM_one_one_single (i j : Fin 4) : leftRightMulCLM 1 1 (EuclideanSpace.single i 1) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four]

theorem cotangentTensorMap_leftRightMulCLM_star_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap (leftRightMulCLM (star (1 : ℍ)) (star 1)) κ w i = κ (w i) := by
  rw [cotangentTensorMap_apply, star_one]
  simp [leftRightMulCLM_one_one_single]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (k : Fin 3) : selfDualTensorMap 1 κ w k = κ (w k) := by
  rw [selfDualTensorMap_apply]
  fin_cases k <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem actOnConfig_actOnEquation_apply_gaugeToFibreAlgebra : (∀ (w : ModelFibreAlgebra) (u : FieldSpace), w.actOnConfig u = mkField (fun i => w.adjointPart (u.fst i)) (w.positivePart u.snd)) ∧
    (∀ (w : ModelFibreAlgebra) (y : EquationSpace), (∀ k, (w.actOnEquation y).fst k = w.adjointPart (y.fst k)) ∧ (w.actOnEquation y).snd = w.negativePart y.snd) ∧
    ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), (∀ u, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u = fieldSymmetryAction (1, 1, g) u) ∧
      ∀ y, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation y = equationSymmetryAction (1, 1, g) y := by
  have hq : bifundamentalDoubletFirstRep.quaternionMul 1 = 1 := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one
  refine ⟨fun w u => fieldSpace_ext (fun i => cotangentTensorMap_one_apply _ _ i) rfl, fun w y => ⟨fun k => selfDualTensorMap_one_apply _ _ k, rfl⟩,
    fun g _ => ⟨fun u => fieldSpace_ext (fun i => ?_) ?_, fun y => equationSpace_ext (fun k => ?_) ?_⟩⟩
  · show pullbackTensorMap 1 (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart u.fst i = pullbackTensorMap (leftRightMulCLM (star (1 : ℍ)) (star 1)) (InfinitesimalGaugeAlgebra.adjointAction g) u.fst i
    rw [cotangentTensorMap_one_apply, cotangentTensorMap_leftRightMulCLM_star_one_apply, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.adjointPart_mk]
  · show (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).positivePart u.snd = (bifundamentalDoubletFirstRep.quaternionMul 1 * bifundamentalDoubletFirstRep.groupAction g) u.snd
    rw [hq, one_mul, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.positivePart_mk]
  · show selfDualTensorMap 1 (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart y.fst k = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst k
    rw [QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.adjointPart_mk]
  · show (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).negativePart y.snd = (bifundamentalDoubletFirstRep.quaternionMul 1 * bifundamentalDoubletFirstRep.groupAction g) y.snd
    rw [hq, one_mul, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.negativePart_mk]

theorem fibreConj_apply (k w : ModelFibreAlgebra) : fibreConj k w = (k.mul w).mul k.star :=
  clmOfFun_apply ⟨(FibreAlgebraLinearMaps.mulBilinearMap.flip k.star).comp (FibreAlgebraLinearMaps.mulBilinearMap k), fun _ => rfl⟩ w

theorem fibreCommutator_apply (k w : ModelFibreAlgebra) : fibreCommutator k w = k.mul w - w.mul k :=
  clmOfFun_apply ⟨FibreAlgebraLinearMaps.mulBilinearMap k - FibreAlgebraLinearMaps.mulBilinearMap.flip k, fun _ => rfl⟩ w

theorem fibreConj_eq_comp_mulBilinearMap : fibreConj = fun k : ModelFibreAlgebra => (FibreAlgebraLinearMaps.mulBilinearMap.flip (FibreAlgebraLinearMaps.componentwiseStarCLM k)).comp (FibreAlgebraLinearMaps.mulBilinearMap k) := by
  funext k; ext1 w
  rw [fibreConj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, FibreAlgebraLinearMaps.mulBilinearMap_apply,
    FibreAlgebraLinearMaps.mulBilinearMap_apply, FibreAlgebraLinearMaps.starCLM_apply]

theorem fibreConj_contDiff_fibreCommutator_bilinear : (∀ k w : ModelFibreAlgebra, fibreConj k w = (k.mul w).mul k.star ∧ fibreCommutator k w = k.mul w - w.mul k) ∧
    (∃ L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ k, L k = fibreCommutator k) ∧ ContDiff ℝ ∞ fibreConj := by
  refine ⟨fun k w => ⟨fibreConj_apply k w, fibreCommutator_apply k w⟩, ⟨FibreAlgebraLinearMaps.mulBilinearMap - FibreAlgebraLinearMaps.mulBilinearMap.flip, fun k => ?_⟩, ?_⟩
  · ext1 w
    rw [fibreCommutator_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply,
      FibreAlgebraLinearMaps.mulBilinearMap_apply, FibreAlgebraLinearMaps.mulBilinearMap_apply]
  · rw [fibreConj_eq_comp_mulBilinearMap]
    have h1 : ContDiff ℝ ∞ fun k : ModelFibreAlgebra => (FibreAlgebraLinearMaps.mulBilinearMap : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra).flip (FibreAlgebraLinearMaps.componentwiseStarCLM k) :=
      ((FibreAlgebraLinearMaps.mulBilinearMap : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra).flip.comp (FibreAlgebraLinearMaps.componentwiseStarCLM : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra)).contDiff
    have h2 : ContDiff ℝ ∞ fun k : ModelFibreAlgebra => (FibreAlgebraLinearMaps.mulBilinearMap : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra) k :=
      (FibreAlgebraLinearMaps.mulBilinearMap : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra).contDiff
    exact h1.clm_comp h2

end MonopoleEquations.FibreNegationSymmetry
