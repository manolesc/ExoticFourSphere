import MonopoleEquations.APrioriEstimates.SymbolPerturbationTerm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.LocalSupremumBound
open MonopoleEquations

variable {K : ℝ}

theorem symbolPerturbationTerm_apply_infinitesimalAction [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (d : Frame × (RealFourSpace → ℝ) × (RealFourSpace → ℝ)) (y : RealFourSpace) (ξ : RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    symbolPerturbationTerm d y (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = bifundamentalDoubletFirstRep.infinitesimalAction ξ (symbolPerturbationTerm d y v) := by
  have h : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp [symbolPerturbationTerm, QuaternionicRepresentation.symbol, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, map_sum, map_smul]

theorem norm_gammaAction_apply [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (i : Fin 4) (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.adjointSymbol i v‖ = ‖v‖ := by
  have h : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  rw [QuaternionicRepresentation.adjointSymbol, h.norm_quaternionMul, norm_quaternionBasis, one_mul]

theorem exists_norm_adjoint_apply_le_of_eq_perturbation [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ∃ C₁ C₂ : ℝ, ∀ (e : Frame) (A : GaugePotential 2 2) (Φ : RealFourSpace → RepresentationSpace) (f ρ : RealFourSpace → ℝ)
    (U : Set RealFourSpace) (x : RealFourSpace), e.IsSmoothOn U → FrameBoundedOn e U 2 K → IteratedFDerivBoundedOn f U 2 K → IteratedFDerivBoundedOn ρ U 2 K →
    ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ ρ U → x ∈ U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ Φ U →
    (∀ y ∈ U, bifundamentalDoubletFirstRep.chiralOperator e A Φ y = chiralEquationRhs e f ρ (y, Φ y)) →
    ‖bifundamentalDoubletFirstRep.chiralOperatorAdjoint e A (bifundamentalDoubletFirstRep.chiralOperator e A Φ) x‖ ≤ C₁ * ‖Φ x‖ + C₂ * ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x‖ := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨Cb, hCb⟩ := (uniformFirstOrderBound_symbolPerturbationTerm (K := K)).exists_norm_le
  obtain ⟨Cd, hCd⟩ := exists_norm_directionalDeriv_le_of_uniformFirstOrderBound (uniformFirstOrderBound_symbolPerturbationTerm (K := K))
  obtain ⟨Cs, hCs⟩ : ∃ Cs, ∀ d x, BoundedSecondOrderDataAt K d x → ∀ i, ‖d.1.selfDualConnectionForm x i‖ ≤ Cs ∧ ‖d.1.antiSelfDualConnectionForm x i‖ ≤ Cs := by
    refine exists_forall_of_finite_of_monotone (P := fun i Cs => ∀ d x, BoundedSecondOrderDataAt K d x → ‖d.1.selfDualConnectionForm x i‖ ≤ Cs ∧ ‖d.1.antiSelfDualConnectionForm x i‖ ≤ Cs)
      (fun i C D h hCD d x hS => ⟨(h d x hS).1.trans hCD, (h d x hS).2.trans hCD⟩) (fun i => ?_)
      |>.imp fun Cs h d x hS i => h i d x hS
    obtain ⟨C1, h1⟩ := (uniformFirstOrderBound_selfDualConnectionForm (K := K) i).exists_norm_le
    obtain ⟨C2, h2⟩ := (uniformFirstOrderBound_antiSelfDualConnectionForm (K := K) i).exists_norm_le
    exact ⟨|C1| + |C2|, fun d x hS => ⟨(h1 d x hS).trans (by have := abs_nonneg C2; have := le_abs_self C1; linarith),
      (h2 d x hS).trans (by have := abs_nonneg C1; have := le_abs_self C2; linarith)⟩⟩
  refine ⟨4 * (|Cd| + 2 * (|Cb| * |Cs|)), 4 * |Cb|, ?_⟩
  intro e A Φ f ρ U x he hB hf hρ hsf hsρ hx hA hΦ hD
  have hS : BoundedSecondOrderDataAt K (e, f, ρ) x := ⟨U, he, hB, hf, hρ, hsf, hsρ, hx⟩
  set B := symbolPerturbationTerm (e, f, ρ) with hBdef
  have hB0 : ‖B x‖ ≤ |Cb| := (hCb _ x hS).trans (le_abs_self _)
  have hBd : ∀ i, ‖e.directionalDeriv i B x‖ ≤ |Cd| := fun i => (hCd _ x hS i).trans (le_abs_self _)
  have hBdiff : DifferentiableAt ℝ B x := by
    obtain ⟨C, hC⟩ := (uniformFirstOrderBound_symbolPerturbationTerm (K := K)); exact (hC _ x hS).differentiableAt
  have hΦd : DifferentiableAt ℝ Φ x := he.differentiableAt hΦ hx
  have hev : bifundamentalDoubletFirstRep.chiralOperator e A Φ =ᶠ[𝓝 x] fun y => B y (Φ y) := by
    filter_upwards [he.isOpen.mem_nhds hx] with y hy
    rw [hD y hy, chiralEquationRhs_eq_symbolPerturbationTerm]
  have hΨx : bifundamentalDoubletFirstRep.chiralOperator e A Φ x = B x (Φ x) := hev.eq_of_nhds
  have hcov : ∀ i, covariantDerivAlong e (bifundamentalDoubletFirstRep.negativeSpinorConnection e A) i (bifundamentalDoubletFirstRep.chiralOperator e A Φ) x =
      e.directionalDeriv i B x (Φ x) + B x (covariantDerivAlong e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) i Φ x) - B x (bifundamentalDoubletFirstRep.quaternionMul (e.selfDualConnectionForm x i) (Φ x)) +
        bifundamentalDoubletFirstRep.quaternionMul (e.antiSelfDualConnectionForm x i) (B x (Φ x)) := by
    intro i
    rw [covariantDerivAlong, Frame.directionalDeriv_congr hev, Frame.directionalDeriv_clm_apply hBdiff hΦd, hΨx]
    simp only [covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, QuaternionicRepresentation.positiveSpinorConnection, ContinuousLinearMap.add_apply, map_add,
      symbolPerturbationTerm_apply_infinitesimalAction, hBdef]
    abel
  have hΦ0 := norm_nonneg (Φ x)
  have hc : ∀ i, ‖covariantDerivAlong e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) i Φ x‖ ≤ ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x‖ := fun i =>
    PiLp.norm_apply_le (covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x) i
  have hterm : ∀ i, ‖covariantDerivAlong e (bifundamentalDoubletFirstRep.negativeSpinorConnection e A) i (bifundamentalDoubletFirstRep.chiralOperator e A Φ) x‖ ≤
      (|Cd| + 2 * (|Cb| * |Cs|)) * ‖Φ x‖ + |Cb| * ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x‖ := by
    intro i
    rw [hcov i]
    have h1 : ‖e.directionalDeriv i B x (Φ x)‖ ≤ |Cd| * ‖Φ x‖ :=
      ((e.directionalDeriv i B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBd i) hΦ0)
    have h2 : ‖B x (covariantDerivAlong e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) i Φ x)‖ ≤ |Cb| * ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x‖ :=
      ((B x).le_opNorm _).trans (mul_le_mul hB0 (hc i) (norm_nonneg _) (abs_nonneg _))
    have hsP := ((hCs _ x hS i).1).trans (le_abs_self Cs)
    have hsM := ((hCs _ x hS i).2).trans (le_abs_self Cs)
    have h3 : ‖B x (bifundamentalDoubletFirstRep.quaternionMul (e.selfDualConnectionForm x i) (Φ x))‖ ≤ |Cb| * |Cs| * ‖Φ x‖ := by
      refine ((B x).le_opNorm _).trans ?_
      rw [hV.norm_quaternionMul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hB0 hsP (norm_nonneg _) (abs_nonneg _)) hΦ0
    have h4 : ‖bifundamentalDoubletFirstRep.quaternionMul (e.antiSelfDualConnectionForm x i) (B x (Φ x))‖ ≤ |Cb| * |Cs| * ‖Φ x‖ := by
      rw [hV.norm_quaternionMul]
      calc ‖e.antiSelfDualConnectionForm x i‖ * ‖B x (Φ x)‖ ≤ |Cs| * (|Cb| * ‖Φ x‖) :=
            mul_le_mul hsM (((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB0 hΦ0))
              (norm_nonneg _) (abs_nonneg _)
        _ = |Cb| * |Cs| * ‖Φ x‖ := by ring
    calc _ ≤ ‖e.directionalDeriv i B x (Φ x)‖ + ‖B x (covariantDerivAlong e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) i Φ x)‖ +
          ‖B x (bifundamentalDoubletFirstRep.quaternionMul (e.selfDualConnectionForm x i) (Φ x))‖ + ‖bifundamentalDoubletFirstRep.quaternionMul (e.antiSelfDualConnectionForm x i) (B x (Φ x))‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ _ := by nlinarith
  show ‖-covariantFirstOrderOperator e (bifundamentalDoubletFirstRep.negativeSpinorConnection e A) bifundamentalDoubletFirstRep.adjointSymbol (bifundamentalDoubletFirstRep.chiralOperator e A Φ) x‖ ≤ _
  rw [norm_neg, covariantFirstOrderOperator]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (|Cd| + 2 * (|Cb| * |Cs|)) * ‖Φ x‖ +
    |Cb| * ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) Φ x‖) fun i _ => ?_).trans (le_of_eq (by simp; ring))
  rw [norm_gammaAction_apply]; exact hterm i

end MonopoleEquations.LocalSupremumBound
