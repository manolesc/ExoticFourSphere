import MonopoleEquations.BubblingCompactness.CovariantDerivativeSmoothness
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivGaugeAction
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : Frame}
  {U : Set RealFourSpace}

theorem eqOn_iteratedCovariantDerivAlong_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) {A A' : GaugePotential r s}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA : ContDiffOn ℝ ∞ A U) (hg : ContDiffOn ℝ ∞ g U)
    (hgd : ∀ x ∈ U, ∀ i, e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    {u : RealFourSpace → V} (hu : ContDiffOn ℝ ∞ u U) :
    ∀ I, EqOn (iteratedCovariantDerivAlong e (P.gaugeConnection A') I (fun y => P.groupAction (g y) (u y)))
      (fun y => P.groupAction (g y) (iteratedCovariantDerivAlong e (P.gaugeConnection A) I u y)) U
  | [] => fun _ _ => rfl
  | i :: I => fun x hx => by
      show covariantDerivAlong e (P.gaugeConnection A') i (iteratedCovariantDerivAlong e (P.gaugeConnection A') I (fun y => P.groupAction (g y) (u y))) x = _
      rw [(covariantDerivAlong_congr (Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx)
        (eqOn_iteratedCovariantDerivAlong_groupAction hP he hA hg hgd hu I)) i).eq_of_nhds]
      exact covariantDerivAlong_groupAction hP i 0 (by simp) (by simp [QuaternionicRepresentation.gaugeConnection]) (by simp [QuaternionicRepresentation.gaugeConnection]) (hgd x hx i)
        (he.differentiableAt hg hx) (he.differentiableAt (contDiffOn_iteratedCovariantDerivAlong he (contDiffOn_gaugeConnection P hA) hu I) hx)

theorem selfDualPart_adjointAction (g : GaugeAmbientAlgebra r s) {F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))}
    (h : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.adjointAction g (F i j)) (a : Fin 3) :
    selfDualComponents (InfinitesimalGaugeAlgebra r s) F' a = InfinitesimalGaugeAlgebra.adjointAction g (selfDualComponents (InfinitesimalGaugeAlgebra r s) F a) := by
  fin_cases a <;> simp [selfDualComponents, h, map_add]

theorem scaledMomentMap_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (τ : GaugeFactor r s → ℝ) (v : V) (a : Fin 3) :
    P.scaledMomentMap τ (P.groupAction g v) (P.groupAction g v) a = InfinitesimalGaugeAlgebra.adjointAction g (P.scaledMomentMap τ v v a) := by
  simp [QuaternionicRepresentation.scaledMomentMap, hP.polarizedMomentMap_groupAction hg, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]

theorem curvatureResidual_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) {A A' : GaugePotential r s}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} {Φ : RealFourSpace → V} {x : RealFourSpace}
    (hF : ∀ i j, fieldStrength e A' x i j = InfinitesimalGaugeAlgebra.adjointAction (g x) (fieldStrength e A x i j)) (hg : g x ∈ unitary (GaugeAmbientAlgebra r s))
    (a : Fin 3) :
    P.curvatureResidual τ e A' (fun y => P.groupAction (g y) (Φ y)) x a = InfinitesimalGaugeAlgebra.adjointAction (g x) (P.curvatureResidual τ e A Φ x a) := by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, PiLp.sub_apply, selfDualPart_adjointAction (g x) hF a, scaledMomentMap_groupAction hP hg, map_sub]

theorem contDiffOn_curvatureResidual (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (he : e.IsSmoothOn U) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) {Φ : RealFourSpace → V} (hΦ : ContDiffOn ℝ ∞ Φ U) (a : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => P.curvatureResidual τ e A Φ y a) U := by
  have : (fun y => P.curvatureResidual τ e A Φ y a) = fun y =>
      piLpProj (InfinitesimalGaugeAlgebra r s) a (selfDualComponents (InfinitesimalGaugeAlgebra r s) (fieldStrength e A y)) - InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a (Φ y) (Φ y)) := by
    funext y; simp [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, QuaternionicRepresentation.scaledMomentMap]
  rw [this]
  exact ((piLpProj (InfinitesimalGaugeAlgebra r s) a).contDiff.comp_contDiffOn
    ((selfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn (contDiffOn_fieldStrength he hA))).sub
    ((InfinitesimalGaugeAlgebra.couplingScale τ).contDiff.comp_contDiffOn (((P.polarizedMomentMap a).contDiff.comp_contDiffOn hΦ).clm_apply hΦ))

theorem chiralOperator_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) {A A' : GaugePotential r s}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hgd : ∀ x ∈ U, ∀ i, e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    {Φ : RealFourSpace → V} (hΦ : ContDiffOn ℝ ∞ Φ U) {x : RealFourSpace} (hx : x ∈ U) :
    P.chiralOperator e A' (fun y => P.groupAction (g y) (Φ y)) x = P.groupAction (g x) (P.chiralOperator e A Φ x) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantDerivAlong_groupAction (Γ := P.positiveSpinorConnection e A) (Γ' := P.positiveSpinorConnection e A') hP i (P.quaternionMul (e.selfDualConnectionForm x i)) (hP.groupAction_commute_quaternionMul _ _) rfl rfl (hgd x hx i) (he.differentiableAt hg hx)
    (he.differentiableAt hΦ hx)]
  have := congrArg (fun L => L (covariantDerivAlong e (P.positiveSpinorConnection e A) i Φ x)) (hP.groupAction_commute_quaternionMul (g x) (star (quaternionBasis i)))
  simpa [QuaternionicRepresentation.symbol] using this.symm

theorem chiralOperatorAdjoint_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) {A A' : GaugePotential r s}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hgd : ∀ x ∈ U, ∀ i, e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A' x i) * g x)
    {Ψ Ψ' : RealFourSpace → V} (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΨ' : EqOn Ψ' (fun y => P.groupAction (g y) (Ψ y)) U)
    {x : RealFourSpace} (hx : x ∈ U) :
    P.chiralOperatorAdjoint e A' Ψ' x = P.groupAction (g x) (P.chiralOperatorAdjoint e A Ψ x) := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, map_sum, map_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(covariantDerivAlong_congr (Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) hΨ') i).eq_of_nhds,
    covariantDerivAlong_groupAction (Γ := P.negativeSpinorConnection e A) (Γ' := P.negativeSpinorConnection e A') hP i (P.quaternionMul (e.antiSelfDualConnectionForm x i)) (hP.groupAction_commute_quaternionMul _ _) rfl rfl (hgd x hx i) (he.differentiableAt hg hx)
    (he.differentiableAt hΨ hx)]
  have := congrArg (fun L => L (covariantDerivAlong e (P.negativeSpinorConnection e A) i Ψ x)) (hP.groupAction_commute_quaternionMul (g x) (quaternionBasis i))
  simpa [QuaternionicRepresentation.adjointSymbol] using this.symm

theorem jetsBoundedByScale_congr {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {Γ : Connection W} {Γ' : Connection W'} {u : RealFourSpace → W}
    {u' : RealFourSpace → W'} {w d : ℕ} {x : RealFourSpace} {t : ℝ}
    (h : ∀ I, ‖iteratedCovariantDerivAlong e Γ' I u' x‖ = ‖iteratedCovariantDerivAlong e Γ I u x‖) :
    JetsBoundedByScale e Γ' u' w d x t ↔ JetsBoundedByScale e Γ u w d x t := by
  simp only [JetsBoundedByScale, h]

theorem iteratedCovariantDerivNormSq_congr {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {Γ : Connection W} {Γ' : Connection W'} {u : RealFourSpace → W}
    {u' : RealFourSpace → W'} {x : RealFourSpace} (h : ∀ I, ‖iteratedCovariantDerivAlong e Γ' I u' x‖ = ‖iteratedCovariantDerivAlong e Γ I u x‖) (k : ℕ) :
    iteratedCovariantDerivNormSq e Γ' k u' x = iteratedCovariantDerivNormSq e Γ k u x := by
  simp only [iteratedCovariantDerivNormSq, h]

end CovariantDerivGaugeAction
end MonopoleEquations
