import MonopoleEquations.ThinTubeGluing.CurrentPairingBilinearBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext m
  simp only [leftRightMulCLM, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, piLpProj_apply, smul_eq_mul, ContinuousLinearMap.one_apply]
  fin_cases m <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four]

theorem conjImMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (u : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ u a = κ (u a) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul]

theorem cotangentTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (u : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap 1 κ u i = κ (u i) := by
  simp [pullbackTensorMap, ite_smul]

theorem positiveAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  simp [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem negativeAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.negativeAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  simp [QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem fieldSymmetryAction_one_one_fst (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst i = InfinitesimalGaugeAlgebra.adjointAction g (v.fst i) := by
  simp only [fieldSymmetryAction, star_one, leftRightMulCLM_one_one]
  exact cotangentTensorMap_one_apply _ _ _

theorem fieldSymmetryAction_one_one_snd (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).snd = bifundamentalDoubletFirstRep.groupAction g v.snd := by
  simp only [fieldSymmetryAction, positiveAction_one_one]; rfl

theorem equationSymmetryAction_one_one_fst (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) (a : Fin 3) :
    (equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) y).fst a = InfinitesimalGaugeAlgebra.adjointAction g (y.fst a) := by
  simp only [equationSymmetryAction]
  exact selfDualTensorMap_one_apply _ _ _

theorem equationSymmetryAction_one_one_snd (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) : (equationSymmetryAction ((1 : ℍ), (1 : ℍ), g) y).snd = bifundamentalDoubletFirstRep.groupAction g y.snd := by
  simp only [equationSymmetryAction, negativeAction_one_one]; rfl

theorem norm_fieldSymmetryAction_fst (hA : FrameChangeActionProperties) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) :
    ‖(fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst‖ = ‖v.fst‖ := by
  have hk : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
    refine Unitary.mem_iff.2 ⟨Prod.ext (by simp) (Prod.ext (by simp) (by simp [Unitary.star_mul_self_of_mem hg])),
      Prod.ext (by simp) (Prod.ext (by simp) (by simp [Unitary.mul_star_self_of_mem hg]))⟩
  have h := (hA.1 _ _ hk hk).2.2.2.1 (WithLp.toLp 2 (v.fst, 0))
  have h0 : (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) (WithLp.toLp 2 (v.fst, 0))).snd = 0 := by
    rw [fieldSymmetryAction_one_one_snd]; simp
  have h1 : (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) (WithLp.toLp 2 (v.fst, 0))).fst =
      (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst := piLp_ext fun i => by rw [fieldSymmetryAction_one_one_fst, fieldSymmetryAction_one_one_fst]; rfl
  have e1 := WithLp.prod_norm_sq_eq_of_L2 (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) (WithLp.toLp 2 (v.fst, 0)))
  have e2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (v.fst, (0 : MatterSpace)) : FieldSpace)
  rw [h0, h1, h] at e1
  simp only [norm_zero] at e1 e2
  have e2' : ‖(WithLp.toLp 2 (v.fst, (0 : MatterSpace)) : FieldSpace)‖ ^ 2 = ‖v.fst‖ ^ 2 := by rw [e2]; simp
  have : ‖(fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).fst‖ ^ 2 = ‖v.fst‖ ^ 2 := by rw [← e2', e1]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem norm_fieldSymmetryAction_snd {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) :
    ‖(fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v).snd‖ = ‖v.snd‖ := by
  rw [fieldSymmetryAction_one_one_snd, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg]

theorem groupAction_symbol_comm {g : GaugeAmbientAlgebra 2 2} (i : Fin 4) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.symbol i v) = bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g (star (quaternionBasis i)))
  simpa [QuaternionicRepresentation.symbol] using this

theorem groupAction_infinitesimalAction_apply {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : RankTwoGaugeAlgebra) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hg ξ); simpa using this

theorem matterCurrent_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (Ψ : MatterSpace) (v : FieldSpace) :
    matterCurrent (bifundamentalDoubletFirstRep.groupAction g Ψ) (fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g) v) = matterCurrent Ψ v := by
  refine piLp_ext fun i => ?_
  simp only [matterCurrent, fieldSymmetryAction_one_one_fst, fieldSymmetryAction_one_one_snd]
  have : ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g (v.fst j)) (bifundamentalDoubletFirstRep.groupAction g Ψ)) =
      bifundamentalDoubletFirstRep.groupAction g (∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (v.fst j) Ψ)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [groupAction_symbol_comm, groupAction_infinitesimalAction_apply hg]
  rw [this, ← groupAction_symbol_comm, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hg]

theorem matterCurrent_basePoint_toLp_eq_symbolPairingCurrent (a : CotangentTensor RankTwoGaugeAlgebra) (φ : MatterSpace) : matterCurrent firstRepBasePointAtOne (WithLp.toLp 2 (a, φ)) = symbolPairingCurrent a φ := rfl

theorem isSlice_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (Ψ φ : MatterSpace) (h : IsSlice Ψ φ) :
    IsSlice (bifundamentalDoubletFirstRep.groupAction g Ψ) (bifundamentalDoubletFirstRep.groupAction g φ) := by
  intro ξ
  have hAd : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [← hAd, ← groupAction_infinitesimalAction_apply hg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hg]
  exact h _

theorem codiffSelfDualOperator_adjointConnection_add (e : Frame) (A B : GaugePotential 2 2) (a : RealFourSpace → CotangentTensor RankTwoGaugeAlgebra) (x : RealFourSpace) :
    codiffSelfDualOperator e (adjointConnection (fun y => A y + B y)) a x =
      codiffSelfDualOperator e (adjointConnection A) a x + ∑ i, codiffSelfDualSymbol RankTwoGaugeAlgebra i (WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (B x i) (a x j)) := by
  simp only [codiffSelfDualOperator, covariantFirstOrderOperator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]; congr 1
  simp only [covariantDerivAlong, add_assoc]; congr 1
  refine piLp_ext fun j => ?_
  simp [Connection.cotangentTensor, adjointConnection]; abel

theorem chiralOperator_add_potential (e : Frame) (A B : GaugePotential 2 2) (φ : RealFourSpace → MatterSpace) (x : RealFourSpace) :
    bifundamentalDoubletFirstRep.chiralOperator e (fun y => A y + B y) φ x =
      bifundamentalDoubletFirstRep.chiralOperator e A φ x + ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (B x i) (φ x)) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]; congr 1
  simp only [covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, PiLp.add_apply, map_add, ContinuousLinearMap.add_apply]; abel

end CurrentPairingInequality
end MonopoleEquations
