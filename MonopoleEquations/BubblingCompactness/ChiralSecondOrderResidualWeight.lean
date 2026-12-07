import MonopoleEquations.BubblingCompactness.ChiralOperatorSquareExpansion
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
namespace SpinorFieldWeight

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ)

theorem forall_contDiffOn_gaugeConnection : ∀ n : {D : LocalConfiguration r s V // D.IsSmooth}, ContDiffOn ℝ ∞ (P.gaugeConnection n.1.potential) n.1.domain :=
  fun n => contDiffOn_gaugeConnection_of_contDiffOn P n.2.potential_contDiffOn

theorem gaugeConnection_quaternionMul_comm (hL : P.BracketIdentities) (a : ℍ) :
    ∀ (n : {D : LocalConfiguration r s V // D.IsSmooth}) x i v, P.gaugeConnection n.1.potential x i (P.quaternionMul a v) = P.quaternionMul a (P.gaugeConnection n.1.potential x i v) := by
  intro n x i v
  have := congrArg (fun M => M v) (hL.infinitesimalAction_commute_quaternionMul (n.1.potential x i) a)
  simpa [QuaternionicRepresentation.gaugeConnection] using this

theorem hasWeight_connectionCoeff_div_four [Fact HasWeightLinearityRules] (i j k : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun _ => (0 : Connection ℝ)) (fun n x => n.1.frame.connectionCoeff i j k x / 4) 1 1 :=
  hasWeight_congr (hasWeight_smul (1 / 4) (hasWeight_connectionCoeff P τ i j k)) (by intro n x _; simp only [smul_eq_mul]; ring)

theorem hasWeight_spinConnectionTerm [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hL : P.BracketIdentities) (i : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n => spinConnectionTerm P n.1.frame n.1.spinor i) 2 1 := by
  have h : ∀ j k, (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential)
      (fun n x => (n.1.frame.connectionCoeff i j k x / 4) • P.quaternionMul (quaternionBasis k * star (quaternionBasis j)) (n.1.spinor x)) 2 1 :=
    fun j k => hasWeight_function_smul_map (P.quaternionMul _) (gaugeConnection_quaternionMul_comm P hL _) (hasWeight_connectionCoeff_div_four P τ i j k) (hasWeight_spinor P τ)
  exact hasWeight_congr (hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun j _ => hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun k _ => h j k)
    (by intro n x _; simp [spinConnectionTerm, Frame.selfDualConnectionForm, map_sum, map_smul])

theorem hasWeight_gaugeCovariantDeriv [Fact HasWeightLinearityRules] (i : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n => gaugeCovariantDeriv P n.1.frame n.1.potential n.1.spinor i) 2 2 :=
  hasWeight_covariantDerivAlong i (hasWeight_spinor P τ)

theorem hasWeight_chiralOperator [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hL : P.BracketIdentities) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n => P.chiralOperator n.1.frame n.1.potential n.1.spinor) 2 2 :=
  hasWeight_congr (hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun i _ => hasWeight_map (P.symbol i) (forall_contDiffOn_gaugeConnection P) (gaugeConnection_quaternionMul_comm P hL _)
    (hasWeight_add (hasWeight_gaugeCovariantDeriv P τ i) (hasWeight_of_le_jetOrder (hasWeight_spinConnectionTerm P τ hL i) (by norm_num))))
    (by intro n x _; rw [chiralOperator_eq_sum])

theorem contDiffOn_chiralSecondOrderResidual (n : {D : LocalConfiguration r s V // D.IsSmooth}) : ContDiffOn ℝ ∞ (n.1.chiralSecondOrderResidual P) n.1.domain := by
  have he := n.2.frame_isSmoothOn
  have hΨ : ContDiffOn ℝ ∞ (P.chiralOperator n.1.frame n.1.potential n.1.spinor) n.1.domain := by
    rw [chiralOperator_eq_sum]
    exact ContDiffOn.sum fun i _ => (P.symbol i).contDiff.comp_contDiffOn
      ((contDiffOn_gaugeCovariantDeriv he n.2.potential_contDiffOn n.2.spinor_contDiffOn i).add (contDiffOn_spinConnectionTerm he n.2.spinor_contDiffOn i))
  have h : ContDiffOn ℝ ∞ (fun x => -∑ j, P.adjointSymbol j (covariantDerivAlong n.1.frame (P.gaugeConnection n.1.potential) j
      (P.chiralOperator n.1.frame n.1.potential n.1.spinor) x + P.quaternionMul (n.1.frame.antiSelfDualConnectionForm x j) (P.chiralOperator n.1.frame n.1.potential n.1.spinor x))) n.1.domain :=
    (ContDiffOn.sum fun j _ => (P.adjointSymbol j).contDiff.comp_contDiffOn
      ((contDiffOn_covariantDerivAlong_of_contDiffOn he (contDiffOn_gaugeConnection_of_contDiffOn P n.2.potential_contDiffOn) j hΨ).add
        ((P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_antiSelfDualConnectionForm he j)).clm_apply hΨ))).neg
  exact h.congr fun x _ => chiralOperatorAdjoint_apply P n.1.frame n.1.potential _ x

theorem hasWeight_chiralSecondOrderResidual : (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n => n.1.chiralSecondOrderResidual P) 3 2 where
  contDiffOn_connection := forall_contDiffOn_gaugeConnection P
  contDiffOn_section := contDiffOn_chiralSecondOrderResidual P
  norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun D x _ t hJ I hI => by
    rw [one_mul, show 3 + m = I.length + 3 by omega]
    exact hJ.1.chiralSecondOrderResidual_jetLe I (by omega)⟩

theorem hasWeight_sum_basisMulStarBasis_covariantDerivAlong [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hL : P.BracketIdentities) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n x => ∑ j, ∑ i,
      basisMulStarBasis P j i (covariantDerivAlong n.1.frame (P.gaugeConnection n.1.potential) j (spinConnectionTerm P n.1.frame n.1.spinor i) x)) 3 2 :=
  hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun j _ => hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun i _ =>
    hasWeight_map (basisMulStarBasis P j i) (forall_contDiffOn_gaugeConnection P) (gaugeConnection_quaternionMul_comm P hL _) (hasWeight_covariantDerivAlong j (hasWeight_spinConnectionTerm P τ hL i))

theorem hasWeight_sum_adjointSymbol_chiralOperator [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hP : P.IsQuaternionicUnitary) (hL : P.BracketIdentities) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n x => ∑ j,
      P.adjointSymbol j (P.quaternionMul (n.1.frame.antiSelfDualConnectionForm x j) (P.chiralOperator n.1.frame n.1.potential n.1.spinor x))) 3 2 := by
  have h : ∀ j i k, (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential)
      (fun n x => (n.1.frame.connectionCoeff j i k x / 4) • P.quaternionMul (quaternionBasis j * (star (quaternionBasis i) * quaternionBasis k))
        (P.chiralOperator n.1.frame n.1.potential n.1.spinor x)) 3 2 :=
    fun j i k => hasWeight_function_smul_map (P.quaternionMul _) (gaugeConnection_quaternionMul_comm P hL _) (hasWeight_of_le_jetOrder (hasWeight_connectionCoeff_div_four P τ j i k) (by norm_num))
      (hasWeight_chiralOperator P τ hL)
  refine hasWeight_congr (hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun j _ => hasWeight_neg (hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P)
    fun i _ => hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun k _ => h j i k)) ?_
  intro n x _
  simp [QuaternionicRepresentation.adjointSymbol, Frame.antiSelfDualConnectionForm, map_sum, map_smul, hP.quaternionMul_mul]

theorem hasWeight_covariantDerivCommutator [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hL : P.BracketIdentities) (j i : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential) (fun n => covariantDerivCommutator P n.1.frame n.1.potential n.1.spinor j i) 3 2 := by
  have h1 : (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential)
      (fun n x => P.infinitesimalAction (n.1.fieldStrengthComponent j i x) (n.1.spinor x)) (2 + 1) 2 :=
    hasWeight_bilinear P.infinitesimalAction (forall_contDiffOn_gaugeConnection P)
      (by
        intro n x i' u v
        simp only [QuaternionicRepresentation.gaugeConnection, adjointConnection, hL.infinitesimalAction_bracket, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.mul_apply]
        abel)
      (hasWeight_fieldStrength P τ j i) (hasWeight_of_le_jetOrder (hasWeight_spinor P τ) (by norm_num))
  have h2 : ∀ k, (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential)
      (fun n x => n.1.frame.structureCoeff j i k x • ContinuousLinearMap.id ℝ V (gaugeCovariantDeriv P n.1.frame n.1.potential n.1.spinor k x))
      (1 + 2) 2 :=
    fun k => hasWeight_function_smul_map _ (by intro n x i' v; simp) (hasWeight_of_le_jetOrder (hasWeight_structureCoeff P τ j i k) (by norm_num))
      (hasWeight_gaugeCovariantDeriv P τ k)
  exact hasWeight_congr (hasWeight_add h1 (hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun k _ => h2 k))
    (by intro n x _; simp [covariantDerivCommutator, LocalConfiguration.fieldStrengthComponent])

theorem hasWeight_sumCovariantDerivSq [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hP : P.IsQuaternionicUnitary) (hL : P.BracketIdentities) (hcomm : CovariantDerivCommutatorIdentities) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential)
      (fun n => sumCovariantDerivSq n.1.frame (P.gaugeConnection n.1.potential) n.1.spinor) 3 2 := by
  have hconn : (LocalConfiguration.smoothFamily P τ).HasWeight (fun n => P.gaugeConnection n.1.potential)
      (fun n x => ∑ j, ∑ i, basisMulStarBasis P j i (covariantDerivCommutator P n.1.frame n.1.potential n.1.spinor j i x)) 3 2 :=
    hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun j _ => hasWeight_sum Finset.univ (forall_contDiffOn_gaugeConnection P) fun i _ =>
      hasWeight_map (basisMulStarBasis P j i) (forall_contDiffOn_gaugeConnection P) (gaugeConnection_quaternionMul_comm P hL _) (hasWeight_covariantDerivCommutator P τ hL j i)
  refine hasWeight_congr (hasWeight_sub (hasWeight_sub (hasWeight_sub (hasWeight_neg (hasWeight_chiralSecondOrderResidual P τ)) (hasWeight_sum_basisMulStarBasis_covariantDerivAlong P τ hL))
    (hasWeight_sum_adjointSymbol_chiralOperator P τ hP hL)) (hasWeight_smul (1 / 2) hconn)) ?_
  intro n x hx
  rw [sumCovariantDerivSq_eq hP hL hcomm n.2.frame_isSmoothOn n.2.potential_contDiffOn n.2.spinor_contDiffOn hx]
  rfl

end SpinorFieldWeight
end MonopoleEquations
