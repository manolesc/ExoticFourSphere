import MonopoleEquations.ConnectionsAndCurvature.QuaternionBasisProducts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ChiralOperatorSquareIdentity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sum_sum_quaternionMul_apply (P : QuaternionicRepresentation r s V) (c : Fin 4 → Fin 4 → ℍ) (v : V) :
    ∑ i, ∑ j, P.quaternionMul (c i j) v = P.quaternionMul (∑ i, ∑ j, c i j) v := by
  simp only [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply]

theorem quaternionMul_real_smul_one_apply (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (c : ℝ) (v : V) : P.quaternionMul (c • (1 : ℍ)) v = c • v := by
  rw [map_smul, hP.quaternionMul_one]; rfl

theorem scalarCurvature_eq_sum_curvatureTensor (e : Frame) (x : RealFourSpace) : e.scalarCurvature x = ∑ i, ∑ j, e.curvatureTensor x i j j i := by
  simp only [Frame.scalarCurvature, Frame.contractedCurvature]; exact Finset.sum_comm

theorem selfDualCurvature_contraction_eq_neg_scalarCurvature [Fact CurvatureTensorSymmetries] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (v : V) :
    (1 / 2 : ℝ) • ∑ i, ∑ j, P.quaternionMul (quaternionBasis i) (P.quaternionMul (star (quaternionBasis j)) (P.quaternionMul (e.selfDualCurvatureQuaternion x i j) v)) =
      -(e.scalarCurvature x / 4) • v := by
  have hR := (Fact.out : CurvatureTensorSymmetries)
  have qq : ∀ i j, P.quaternionMul (quaternionBasis i) (P.quaternionMul (star (quaternionBasis j)) (P.quaternionMul (e.selfDualCurvatureQuaternion x i j) v)) =
      P.quaternionMul (quaternionBasis i * star (quaternionBasis j) * e.selfDualCurvatureQuaternion x i j) v := fun i j => by
    rw [hP.quaternionMul_mul, hP.quaternionMul_mul]; rfl
  simp only [qq]
  simp only [Frame.selfDualCurvatureQuaternion]
  rw [sum_sum_quaternionMul_apply, sum_quaternionBasis_mul_star_contraction_eq (e.curvatureTensor x) (fun i j k l => hR.curvatureTensor_antisymm_first_pair e x i j k l) (hR.curvatureTensor_antisymm_last_pair he x hx)
    (hR.curvatureTensor_cyclic_sum_eq_zero he x hx) (hR.curvatureTensor_pair_symm he x hx), quaternionMul_real_smul_one_apply P hP, smul_smul, scalarCurvature_eq_sum_curvatureTensor]
  congr 1; ring

theorem antiSelfDualCurvature_contraction_eq_neg_scalarCurvature [Fact CurvatureTensorSymmetries] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (v : V) :
    (1 / 2 : ℝ) • ∑ i, ∑ j, P.quaternionMul (star (quaternionBasis i)) (P.quaternionMul (quaternionBasis j) (P.quaternionMul (e.antiSelfDualCurvatureQuaternion x i j) v)) =
      -(e.scalarCurvature x / 4) • v := by
  have hR := (Fact.out : CurvatureTensorSymmetries)
  have qq : ∀ i j, P.quaternionMul (star (quaternionBasis i)) (P.quaternionMul (quaternionBasis j) (P.quaternionMul (e.antiSelfDualCurvatureQuaternion x i j) v)) =
      P.quaternionMul (star (quaternionBasis i) * quaternionBasis j * e.antiSelfDualCurvatureQuaternion x i j) v := fun i j => by
    rw [hP.quaternionMul_mul, hP.quaternionMul_mul]; rfl
  simp only [qq]
  simp only [Frame.antiSelfDualCurvatureQuaternion]
  rw [sum_sum_quaternionMul_apply, sum_star_quaternionBasis_mul_contraction_eq (e.curvatureTensor x) (fun i j k l => hR.curvatureTensor_antisymm_first_pair e x i j k l) (hR.curvatureTensor_antisymm_last_pair he x hx)
    (hR.curvatureTensor_cyclic_sum_eq_zero he x hx) (hR.curvatureTensor_pair_symm he x hx), quaternionMul_real_smul_one_apply P hP, smul_smul, scalarCurvature_eq_sum_curvatureTensor]
  congr 1; ring

theorem selfDualFieldStrength_eq {e : Frame} {A : GaugePotential r s} {x : RealFourSpace} : (fun a => selfDualFieldStrength e A x a) =
    ![fieldStrength e A x 0 1 + fieldStrength e A x 2 3, fieldStrength e A x 0 2 + fieldStrength e A x 3 1,
      fieldStrength e A x 0 3 + fieldStrength e A x 1 2] := by
  funext a; fin_cases a <;> rfl

theorem antiSelfDualFieldStrength_eq {e : Frame} {A : GaugePotential r s} {x : RealFourSpace} : (fun a => antiSelfDualFieldStrength e A x a) =
    ![fieldStrength e A x 0 1 - fieldStrength e A x 2 3, fieldStrength e A x 0 2 - fieldStrength e A x 3 1,
      fieldStrength e A x 0 3 - fieldStrength e A x 1 2] := by
  funext a; fin_cases a <;> rfl

theorem firstOrderOperator_neg {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) :
    covariantFirstOrderOperator e Γ γ (-u) x = -covariantFirstOrderOperator e Γ γ u x := by
  simp only [covariantFirstOrderOperator]
  rw [show (-u) = fun y => -u y from rfl]
  simp only [covariantDerivAlong_neg, map_neg, Finset.sum_neg_distrib]

variable [Fact FirstOrderOperatorIdentities] [Fact GaugeConnectionIdentities] [Fact CurvatureTensorSymmetries]

theorem chiralOperatorAdjoint_chiralOperator_eq {P : QuaternionicRepresentation r s V} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hP : P.IsQuaternionicUnitary)
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hΦ : ContDiffOn ℝ ∞ Φ U) (x : RealFourSpace) (hx : x ∈ U) :
    P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x =
      -divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x + (e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x) := by
  have hG := (Fact.out : GaugeConnectionIdentities)
  have hW := (Fact.out : FirstOrderOperatorIdentities)
  obtain ⟨_, hmP, hmM⟩ := hG.connections_isMetricOn hP he hA
  have hw := hW.neg_firstOrderOperator_comp_eq he hmP hmM (hG.hasParallelAnticommutingSymbol e U A hP) hΦ x hx
  have hc := fun i j => (hG.curvature_eq_infinitesimalAction hP he hA x hx i j).2.1
  have hF := (hG.adjointConnection_isMetricOn_and_curvature he hA).2.2.2.1 x
  show -covariantFirstOrderOperator e (P.negativeSpinorConnection e A) P.adjointSymbol (covariantFirstOrderOperator e (P.positiveSpinorConnection e A) P.symbol Φ) x = _
  rw [hw]
  simp only [hc, ContinuousLinearMap.add_apply, map_add, Finset.sum_add_distrib, smul_add, QuaternionicRepresentation.symbol,
    QuaternionicRepresentation.adjointSymbol]
  rw [selfDualCurvature_contraction_eq_neg_scalarCurvature P hP he hx, sum_basis_mul_star_action_eq_neg_selfDual P hP (fun i j => fieldStrength e A x i j) hF, selfDualFieldStrength_eq]
  module

theorem chiralOperator_chiralOperatorAdjoint_eq {P : QuaternionicRepresentation r s V} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {Ψ : RealFourSpace → V} (hP : P.IsQuaternionicUnitary)
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (x : RealFourSpace) (hx : x ∈ U) :
    P.chiralOperator e A (P.chiralOperatorAdjoint e A Ψ) x =
      -divCovariantDeriv e (P.negativeSpinorConnection e A) Ψ x + (e.scalarCurvature x / 4) • Ψ x - P.imQuaternionTensorAction (fun a => antiSelfDualFieldStrength e A x a) (Ψ x) := by
  have hG := (Fact.out : GaugeConnectionIdentities)
  have hW := (Fact.out : FirstOrderOperatorIdentities)
  obtain ⟨_, hmP, hmM⟩ := hG.connections_isMetricOn hP he hA
  have hw := hW.neg_firstOrderOperator_comp_eq he hmM hmP (hW.hasParallelAnticommutingSymbol_symm hmP hmM (hG.hasParallelAnticommutingSymbol e U A hP)) hΨ x hx
  have hc := fun i j => (hG.curvature_eq_infinitesimalAction hP he hA x hx i j).2.2
  have hF := (hG.adjointConnection_isMetricOn_and_curvature he hA).2.2.2.1 x
  show covariantFirstOrderOperator e (P.positiveSpinorConnection e A) P.symbol (-covariantFirstOrderOperator e (P.negativeSpinorConnection e A) P.adjointSymbol Ψ) x = _
  rw [firstOrderOperator_neg, hw]
  simp only [hc, ContinuousLinearMap.add_apply, map_add, Finset.sum_add_distrib, smul_add, QuaternionicRepresentation.symbol,
    QuaternionicRepresentation.adjointSymbol]
  rw [antiSelfDualCurvature_contraction_eq_neg_scalarCurvature P hP he hx, sum_star_basis_mul_action_eq_antiSelfDual P hP (fun i j => fieldStrength e A x i j) hF, antiSelfDualFieldStrength_eq]
  module

theorem divCovariantDeriv_and_normSq_of_isSolutionOn [Fact ScalarIdentities] {P : QuaternionicRepresentation r s V} {t} {e : Frame} {U : Set RealFourSpace} {η} {A : GaugePotential r s}
    {Φ : RealFourSpace → V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) (hs : P.IsSolutionOn t e U η A Φ) (x : RealFourSpace)
    (hx : x ∈ U) :
    divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x = (e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x) ∧
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖Φ y‖ ^ 2) x = 2 * ‖covariantDeriv e (P.positiveSpinorConnection e A) Φ x‖ ^ 2 +
      e.scalarCurvature x / 2 * ‖Φ x‖ ^ 2 + 2 * P.weightedMomentMapNormSq t (Φ x) + 2 * ∑ a, ⟪η x a, P.momentMap (Φ x) a⟫ := by
  have hG := (Fact.out : GaugeConnectionIdentities)
  have hS := (Fact.out : ScalarIdentities)
  obtain ⟨_, hmP, _⟩ := hG.connections_isMetricOn hP he hs.contDiffOn_potential
  have hpl := chiralOperatorAdjoint_chiralOperator_eq hP he hs.contDiffOn_potential hs.contDiffOn_section x hx
  have hD0 : P.chiralOperator e A Φ =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => hs.chiralOperator_eq_zero y hy
  have hadjChiral : P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x = 0 := by
    show -covariantFirstOrderOperator e (P.negativeSpinorConnection e A) P.adjointSymbol (P.chiralOperator e A Φ) x = 0
    rw [(firstOrderOperator_congr hD0 P.adjointSymbol).eq_of_nhds]
    simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv]
  rw [hadjChiral] at hpl
  have h1 : divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x = (e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x) := by
    rw [← sub_eq_zero]
    rw [show divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x - ((e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x)) =
      -(-divCovariantDeriv e (P.positiveSpinorConnection e A) Φ x + (e.scalarCurvature x / 4) • Φ x + P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x)) by abel,
      ← hpl, neg_zero]
  refine ⟨h1, ?_⟩
  have hfp : selfDualFieldStrength e A x = η x + P.scaledMomentMap t (Φ x) (Φ x) := sub_eq_iff_eq_add.1 (hs.curvatureResidual_eq x hx)
  have hcl : ⟪P.imQuaternionTensorAction (fun a => selfDualFieldStrength e A x a) (Φ x), Φ x⟫ =
      ∑ a, ⟪η x a, P.momentMap (Φ x) a⟫ + P.weightedMomentMapNormSq t (Φ x) := by
    rw [QuaternionicRepresentation.inner_imQuaternionTensorAction, QuaternionicRepresentation.weightedMomentMapNormSq_eq_sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hfp, PiLp.add_apply, inner_add_left]
    rfl
  rw [hS.traceSecondCovariantDeriv_normSq he hmP hs.contDiffOn_section x hx, h1, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hcl]
  ring

end ChiralOperatorSquareIdentity

open ChiralOperatorSquareIdentity in
theorem spinorSecondOrderCurvatureIdentities_holds [Fact FirstOrderOperatorIdentities] [Fact GaugeConnectionIdentities] [Fact CurvatureTensorSymmetries] [Fact ScalarIdentities] :
    SpinorSecondOrderCurvatureIdentities :=
  ⟨fun hP he hA hΦ x hx => chiralOperatorAdjoint_chiralOperator_eq hP he hA hΦ x hx, fun hP he hA hΨ x hx => chiralOperator_chiralOperatorAdjoint_eq hP he hA hΨ x hx,
    fun hP he hs x hx => divCovariantDeriv_and_normSq_of_isSolutionOn hP he hs x hx⟩

instance instFactSpinorSecondOrderCurvatureIdentities [Fact FirstOrderOperatorIdentities]
    [Fact GaugeConnectionIdentities] [Fact CurvatureTensorSymmetries] [Fact ScalarIdentities] : Fact SpinorSecondOrderCurvatureIdentities :=
  ⟨spinorSecondOrderCurvatureIdentities_holds⟩

end MonopoleEquations
