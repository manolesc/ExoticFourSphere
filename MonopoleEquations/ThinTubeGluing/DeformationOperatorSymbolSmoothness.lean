import MonopoleEquations.ThinTubeGluing.DeformationOperatorDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorStructure
open PlanarFieldEquations DeckPeriodicTubeSolutions

variable {e : Frame} {U : Set RealFourSpace} {N : RealFourSpace → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace}

theorem orthogonalSumProd_symbol_eq_deformationSymbol : (fun i => orthogonalSumProd (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra 2 2) i ∘L orthogonalSumFst _ _) (bifundamentalDoubletFirstRep.symbol i ∘L orthogonalSumSnd _ _)) = deformationSymbol := rfl

theorem exists_deformationOperator_eq_symbolFrameOperator (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ Set.univ))
    (hc : ContDiffOn ℝ ∞ c U) :
    ∃ b : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget, ContDiffOn ℝ ∞ b U ∧ ∀ v, ∀ x ∈ U, DifferentiableAt ℝ v x →
      deformationOperator e N c v x = symbolFrameOperator e deformationSymbol b v x := by
  obtain ⟨β0, βt, β3, h0, ht, h3⟩ := exists_continuousBilinear_zerothOrderCoefficients
  refine ⟨fun x => (∑ i, deformationSymbol i ∘L deformationConnection e c x i) + zerothOrderOperator β0 βt β3 (spinorPart c x) (fderiv ℝ (N x) (spinorPart c x)), ?_, ?_⟩
  · have hΓ := (deformationConnection_isMetricOn he hc).contDiffOn
    exact (ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.1 hΓ i)).add
      (contDiffOn_zerothOrderOperator β0 βt β3 (contDiffOn_spinorPart hc) (contDiffOn_fderiv_equationPerturbation he.isOpen hN (contDiffOn_spinorPart hc)))
  · intro v x hx hv
    rw [deformationOperator_eq_repDeformationOperator_add_sub, (Fact.out : DeformationExpansion).deformationOperator_eq_firstOrderOperator_add firstRepCouplings hv, orthogonalSumProd_symbol_eq_deformationSymbol]
    have hz := zerothOrderOperator_apply h0 ht h3 (spinorPart c x) (fderiv ℝ (N x) (spinorPart c x)) (v x)
    simp only [symbolFrameOperator, covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, hz]
    have hΓ : (((adjointConnection (potentialPart c)).cotangentTensor e).orthogonalSum (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c))) = deformationConnection e c := rfl
    rw [hΓ]
    abel

theorem contDiffOn_symbolFrameOperator_deformationSymbol (he : e.IsSmoothOn U) {b : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget} (hb : ContDiffOn ℝ ∞ b U) {v : RealFourSpace → FieldSpace}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (symbolFrameOperator e deformationSymbol b v) U := by
  unfold symbolFrameOperator
  exact (ContDiffOn.sum fun i _ => contDiffOn_const.clm_apply (he.contDiffOn_directionalDeriv hv i)).add (hb.clm_apply hv)

theorem contDiffOn_deformationOperator_and_components (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ Set.univ))
    (hc : ContDiffOn ℝ ∞ c U) {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (deformationOperator e N c v) U ∧ ContDiffOn ℝ ∞ (periodicLinearizedEquations e N c v) U ∧ ContDiffOn ℝ ∞ (balancedGaugeCondition e c v) U := by
  obtain ⟨b, hb, hT⟩ := exists_deformationOperator_eq_symbolFrameOperator he hN hc
  have h1 : ContDiffOn ℝ ∞ (deformationOperator e N c v) U :=
    (contDiffOn_symbolFrameOperator_deformationSymbol he hb hv).congr fun x hx => hT v x hx (he.differentiableAt hv hx)
  refine ⟨h1, ?_, ?_⟩
  · exact (contDiffOn_toLp_prod (contDiffOn_withLp_snd (contDiffOn_withLp_fst h1)) (contDiffOn_withLp_snd h1)).congr fun x _ => rfl
  · exact (contDiffOn_withLp_fst (contDiffOn_withLp_fst h1)).congr fun x _ => rfl

theorem deformationOperator_smul_add_apply (he : e.IsSmoothOn U) (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (U ×ˢ Set.univ))
    (hc : ContDiffOn ℝ ∞ c U) {v : RealFourSpace → FieldSpace} (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U)
    (χ : RealFourSpace → ℝ) (w : RealFourSpace → FieldSpace) (hχ : ContDiffOn ℝ ∞ χ U) (hw : ContDiffOn ℝ ∞ w U) :
    deformationOperator e N c (fun y => χ y • v y + w y) x =
      χ x • deformationOperator e N c v x + ∑ i, e.directionalDeriv i χ x • deformationSymbol i (v x) + deformationOperator e N c w x := by
  obtain ⟨b, -, hT⟩ := exists_deformationOperator_eq_symbolFrameOperator he hN hc
  have dv := he.differentiableAt hv hx
  have dw := he.differentiableAt hw hx
  have dχ := he.differentiableAt hχ hx
  have dχv : DifferentiableAt ℝ (fun y => χ y • v y) x := dχ.smul dv
  have dsum : DifferentiableAt ℝ (fun y => χ y • v y + w y) x := dχv.add dw
  rw [hT _ x hx dsum, hT v x hx dv, hT w x hx dw]
  unfold symbolFrameOperator
  have hd : ∀ i, e.directionalDeriv i (fun y => χ y • v y + w y) x = e.directionalDeriv i χ x • v x + χ x • e.directionalDeriv i v x + e.directionalDeriv i w x := by
    intro i
    rw [Frame.directionalDeriv_add dχv dw, Frame.directionalDeriv_smul dχ dv]
  simp only [hd, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  abel

end DeformationOperatorStructure
end MonopoleEquations
