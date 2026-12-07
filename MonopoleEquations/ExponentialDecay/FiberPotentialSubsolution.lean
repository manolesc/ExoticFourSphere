import MonopoleEquations.ExponentialDecay.CouplingWeightedSecondDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace AdjointMatterCovariantDeriv
open PlanarFieldEquations

section
variable {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace}

theorem contDiffOn_fst_apply (hc : ContDiffOn ℝ ∞ c U) (j : Fin 4) : ContDiffOn ℝ ∞ (fun z => (c z).fst j) U :=
  (piLpProj GaugeAlgebra j ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
theorem contDiffOn_spinorField (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (spinorField c) U :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
theorem contDiffOn_potentialRe (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialRe m c) U :=
  (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).smul (contDiffOn_fst_apply hc 0)
theorem contDiffOn_potentialIm (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (potentialIm m c) U :=
  (Real.contDiff_exp.comp_contDiffOn hm.contDiffOn_logConformalFactor).smul (contDiffOn_fst_apply hc 2)
theorem contDiffOn_firstFiberPotential (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (firstFiberPotential c) U := contDiffOn_fst_apply hc 1
theorem contDiffOn_secondFiberPotential (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (secondFiberPotential c) U := contDiffOn_fst_apply hc 3
theorem contDiffOn_weightedFirstFiberPotential (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (weightedFirstFiberPotential m c) U :=
  hm.contDiffOn_firstFiberWarp.smul (contDiffOn_fst_apply hc 1)
theorem contDiffOn_weightedSecondFiberPotential (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (weightedSecondFiberPotential m c) U :=
  hm.contDiffOn_secondFiberWarp.smul (contDiffOn_fst_apply hc 3)
end

theorem exp_two_mul_eq_exp_sq (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

end AdjointMatterCovariantDeriv
open PlanarFieldEquations AdjointMatterCovariantDeriv

theorem fiberPotentialSubsolution_of_facts [Fact FieldEquationsCoordFormulas] [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : FiberPotentialSubsolution := by
  intro m U hm t₀ t' h₀ h' c hc heq z hz
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have H : bifundamentalDoubletFirstRep.BracketIdentities := (Fact.out : RepresentationBracketIdentities) 2 2 MatterSpace bifundamentalDoubletFirstRep hV
  set t := doubletCouplings t₀ t' with ht_def
  have ht : ∀ f, 0 < t f := doubletCouplings_pos (by linarith) (by linarith)
  have ho := hm.isOpen
  have hE := (Fact.out : FieldEquationsCoordFormulas) m U hm t c
  have hPp : ∀ x ∈ U, 0 < m.firstFiberWarp x := fun x hx => (hm.fiberWarps_pos x hx).1
  have hQp : ∀ x ∈ U, 0 < m.secondFiberWarp x := fun x hx => (hm.fiberWarps_pos x hx).2
  have k0 : ∀ x ∈ U, curvatureReFirstFiber m c x + curvatureImSecondFiber m c x = Real.exp (m.logConformalFactor x) • scaledPolarizedMomentMap t (spinorField c x) (spinorField c x) 0 := by
    intro x hx
    have h := (hE x hx (differentiableAt_of_contDiffOn_of_isOpen hc ho hx)).2.1
    rw [heq x hx] at h
    simp only [WithLp.zero_fst, PiLp.zero_apply, smul_zero] at h
    exact (sub_eq_zero.1 h.symm)
  have k2 : ∀ x ∈ U, curvatureReSecondFiber m c x - curvatureImFirstFiber m c x = Real.exp (m.logConformalFactor x) • scaledPolarizedMomentMap t (spinorField c x) (spinorField c x) 2 := by
    intro x hx
    have h := (hE x hx (differentiableAt_of_contDiffOn_of_isOpen hc ho hx)).2.2.2.1
    rw [heq x hx] at h
    simp only [WithLp.zero_fst, PiLp.zero_apply, smul_zero] at h
    exact (sub_eq_zero.1 h.symm)
  have kF : curvatureReIm m c z = -(Real.exp (m.logConformalFactor z) ^ 2) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z) - scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 1) := by
    have h := (hE z hz (differentiableAt_of_contDiffOn_of_isOpen hc ho hz)).2.2.1
    rw [heq z hz] at h
    simp only [WithLp.zero_fst, PiLp.zero_apply, smul_zero] at h
    rw [← exp_two_mul_eq_exp_sq]; linear_combination (norm := module) -h
  have kD : scaledChiralOperator m c (spinorField c) z = 0 := by
    have h := (hE z hz (differentiableAt_of_contDiffOn_of_isOpen hc ho hz)).1
    rw [heq z hz] at h
    simp only [WithLp.zero_snd, smul_zero] at h
    exact h.symm
  have hPne : ∀ x ∈ U, m.firstFiberWarp x ≠ 0 := fun x hx => (hPp x hx).ne'
  have hQne : ∀ x ∈ U, m.secondFiberWarp x ≠ 0 := fun x hx => (hQp x hx).ne'
  have dδt : ∀ x ∈ U, adjointCovDerivRe m c (weightedFirstFiberPotential m c) x = m.firstFiberWarp x • curvatureReFirstFiber m c x := fun x hx =>
    adjointCovariantDeriv_real_smul 1 (potentialRe m c) (differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_firstFiberWarp ho hx) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_firstFiberPotential hc) ho hx) (hPne x hx)
  have dδh : ∀ x ∈ U, adjointCovDerivIm m c (weightedFirstFiberPotential m c) x = m.firstFiberWarp x • curvatureImFirstFiber m c x := fun x hx =>
    adjointCovariantDeriv_real_smul Complex.I (potentialIm m c) (differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_firstFiberWarp ho hx) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_firstFiberPotential hc) ho hx) (hPne x hx)
  have dμt : ∀ x ∈ U, adjointCovDerivRe m c (weightedSecondFiberPotential m c) x = m.secondFiberWarp x • curvatureReSecondFiber m c x := fun x hx =>
    adjointCovariantDeriv_real_smul 1 (potentialRe m c) (differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_secondFiberWarp ho hx) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_secondFiberPotential hc) ho hx) (hQne x hx)
  have dμh : ∀ x ∈ U, adjointCovDerivIm m c (weightedSecondFiberPotential m c) x = m.secondFiberWarp x • curvatureImSecondFiber m c x := fun x hx =>
    adjointCovariantDeriv_real_smul Complex.I (potentialIm m c) (differentiableAt_of_contDiffOn_of_isOpen hm.contDiffOn_secondFiberWarp ho hx) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_secondFiberPotential hc) ho hx) (hQne x hx)
  have iδ : (m.firstFiberWarp z)⁻¹ • weightedFirstFiberPotential m c z = firstFiberPotential c z := inv_smul_smul₀ (hPne z hz) _
  have iμ : (m.secondFiberWarp z)⁻¹ • weightedSecondFiberPotential m c z = secondFiberPotential c z := inv_smul_smul₀ (hQne z hz) _
  have hLL : (fun x => m.logConformalFactor x + Real.log (m.firstFiberWarp x * m.secondFiberWarp x)) = logConformalWarpProduct m := rfl
  have hLL' : (fun x => m.logConformalFactor x + Real.log (m.secondFiberWarp x * m.firstFiberWarp x)) = logConformalWarpProduct m := by
    funext x; simp only [logConformalWarpProduct, WarpedMetric.fiberWarpProduct, mul_comm]
  refine ⟨?_, ?_⟩
  · have := neg_le_sum_second_deriv_couplingWeightedInner_self hV H ht ho hz 1 Complex.I (A₁ := potentialRe m c) (A₂ := potentialIm m c) (a := weightedFirstFiberPotential m c) (b := weightedSecondFiberPotential m c)
      (Φ := spinorField c) (σ := m.logConformalFactor) (P := m.firstFiberWarp) (Q := m.secondFiberWarp) (contDiffOn_potentialRe hm hc) (contDiffOn_potentialIm hm hc) (contDiffOn_weightedFirstFiberPotential hm hc)
      (contDiffOn_weightedSecondFiberPotential hm hc) (contDiffOn_spinorField hc) hm.contDiffOn_logConformalFactor hm.contDiffOn_firstFiberWarp hm.contDiffOn_secondFiberWarp hPp hQp ?_ ?_ ?_ ?_
    · exact this
    · intro x hx
      show (m.secondFiberWarp x / m.firstFiberWarp x) • adjointCovDerivRe m c (weightedFirstFiberPotential m c) x = _ - adjointCovDerivIm m c (weightedSecondFiberPotential m c) x
      rw [dδt x hx, dμh x hx, smul_smul, div_mul_cancel₀ _ (hPne x hx),
        mul_comm (Real.exp _) (m.secondFiberWarp x), ← smul_smul, ← k0 x hx, smul_add]
      abel
    · intro x hx
      show (m.secondFiberWarp x / m.firstFiberWarp x) • adjointCovDerivIm m c (weightedFirstFiberPotential m c) x = adjointCovDerivRe m c (weightedSecondFiberPotential m c) x - _
      rw [dδh x hx, dμt x hx, smul_smul, div_mul_cancel₀ _ (hPne x hx),
        mul_comm (Real.exp _) (m.secondFiberWarp x), ← smul_smul, ← k2 x hx, smul_sub]
      abel
    · show curvatureReIm m c z = _
      rw [iδ, iμ, kF]
    · show matterCovDerivRe m c (spinorField c) z - imaginaryUnitAction 1 (matterCovDerivIm m c (spinorField c) z) = _
      rw [iδ, iμ, hLL]
      have h := kD
      simp only [scaledChiralOperator] at h
      simp only [matterCovariantDeriv, matterCovDerivRe, matterCovDerivIm, derivAlongReal, derivAlongImag] at h ⊢
      linear_combination (norm := module) h
  · have := neg_le_sum_second_deriv_couplingWeightedInner_self hV H ht ho hz Complex.I (-1) (A₁ := potentialIm m c) (A₂ := fun x => -potentialRe m c x) (a := weightedSecondFiberPotential m c)
      (b := fun x => -weightedFirstFiberPotential m c x) (Φ := spinorField c) (σ := m.logConformalFactor) (P := m.secondFiberWarp) (Q := m.firstFiberWarp) (contDiffOn_potentialIm hm hc)
      (contDiffOn_potentialRe hm hc).neg (contDiffOn_weightedSecondFiberPotential hm hc) (contDiffOn_weightedFirstFiberPotential hm hc).neg (contDiffOn_spinorField hc) hm.contDiffOn_logConformalFactor hm.contDiffOn_secondFiberWarp hm.contDiffOn_firstFiberWarp hQp hPp ?_ ?_ ?_ ?_
    · have e : fderiv ℝ (fun x => m.firstFiberWarp x / m.secondFiberWarp x * fderiv ℝ (fun y => couplingWeightedInner t (weightedSecondFiberPotential m c y) (weightedSecondFiberPotential m c y)) x (-1)) z (-1) =
          fderiv ℝ (fun x => m.firstFiberWarp x / m.secondFiberWarp x * fderiv ℝ (fun y => couplingWeightedInner t (weightedSecondFiberPotential m c y) (weightedSecondFiberPotential m c y)) x 1) z 1 := by
        have e' : (fun x => m.firstFiberWarp x / m.secondFiberWarp x * fderiv ℝ (fun y => couplingWeightedInner t (weightedSecondFiberPotential m c y) (weightedSecondFiberPotential m c y)) x (-1)) =
            fun x => -(m.firstFiberWarp x / m.secondFiberWarp x * fderiv ℝ (fun y => couplingWeightedInner t (weightedSecondFiberPotential m c y) (weightedSecondFiberPotential m c y)) x 1) := by
          funext x; rw [map_neg, mul_neg]
        rw [e', fderiv_neg_apply, map_neg, neg_neg]
      rw [e, map_neg, neg_sq] at this
      simp only [divWeightedGrad, derivAlongReal, derivAlongImag]
      linarith
    · intro x hx
      rw [adjointCovariantDeriv_neg_direction, adjointCovariantDeriv_neg_section, neg_neg]
      show (m.firstFiberWarp x / m.secondFiberWarp x) • adjointCovDerivIm m c (weightedSecondFiberPotential m c) x = _ - adjointCovDerivRe m c (weightedFirstFiberPotential m c) x
      rw [dμh x hx, dδt x hx, smul_smul, div_mul_cancel₀ _ (hQne x hx),
        mul_comm (Real.exp _) (m.firstFiberWarp x), ← smul_smul, ← k0 x hx, smul_add]
      abel
    · intro x hx
      rw [adjointCovariantDeriv_neg_direction, adjointCovariantDeriv_neg_section]
      show (m.firstFiberWarp x / m.secondFiberWarp x) • -adjointCovDerivRe m c (weightedSecondFiberPotential m c) x = -adjointCovDerivIm m c (weightedFirstFiberPotential m c) x - _
      rw [dμt x hx, dδh x hx, smul_neg, smul_smul, div_mul_cancel₀ _ (hQne x hx),
        mul_comm (Real.exp _) (m.firstFiberWarp x), ← smul_smul, ← k2 x hx, smul_sub]
      abel
    · have e1 : fderiv ℝ (fun x => -potentialRe m c x) z Complex.I - fderiv ℝ (potentialIm m c) z (-1) +
          InfinitesimalGaugeAlgebra.bracket (potentialIm m c z) (-potentialRe m c z) = curvatureReIm m c z := by
        rw [fderiv_neg_apply, map_neg, map_neg, InfinitesimalGaugeAlgebra.bracket_anticomm (potentialIm m c z) (potentialRe m c z)]
        simp only [curvatureReIm, derivAlongReal, derivAlongImag]; abel
      rw [e1, smul_neg, iδ, iμ, kF, map_neg, ContinuousLinearMap.neg_apply, InfinitesimalGaugeAlgebra.bracket_anticomm (firstFiberPotential c z), neg_neg]
    · rw [matterCovariantDeriv_neg_direction, iμ, smul_neg, iδ, hLL', map_neg, map_neg]
      have h := congrArg (imaginaryUnitAction 1) kD
      simp only [scaledChiralOperator, map_add, map_sub, map_smul, map_neg, map_zero, imaginaryUnitAction_one_one_apply hV, imaginaryUnitAction_one_zero_apply hV, imaginaryUnitAction_one_two_apply hV] at h
      simp only [matterCovariantDeriv, matterCovDerivRe, matterCovDerivIm, derivAlongReal, derivAlongImag, map_neg, ContinuousLinearMap.neg_apply] at h ⊢
      linear_combination (norm := module) h

instance instFactFiberPotentialSubsolution [Fact FieldEquationsCoordFormulas] [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact FiberPotentialSubsolution := ⟨fiberPotentialSubsolution_of_facts⟩

end MonopoleEquations
