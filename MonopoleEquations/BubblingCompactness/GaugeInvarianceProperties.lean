import MonopoleEquations.BubblingCompactness.CovariantDerivativeGaugeEquivariance
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open CovariantDerivGaugeAction

theorem gaugeInvarianceProperties_of_gaugeCovariance [Fact CurvatureGaugeCovariant] : GaugeInvarianceProperties := by
  intro r s V _ _ _ P τ hP D g hD hg
  obtain ⟨hA', hF, hgd, -, -, -, -, hcov⟩ :=
    (Fact.out : CurvatureGaugeCovariant) r s D.frame D.domain D.potential g hD.frame_isSmoothOn hD.potential_contDiffOn hg
  have hU := hD.frame_isSmoothOn.isOpen
  have hu : ∀ x ∈ D.domain, g x ∈ unitary (GaugeAmbientAlgebra r s) := hg.mem_unitary
  have hPs := contDiffOn_positiveSpinorConnection P hD.frame_isSmoothOn hD.potential_contDiffOn
  have nV : ∀ {u u' : RealFourSpace → V}, ContDiffOn ℝ ∞ u D.domain →
      EqOn u' (fun y => P.groupAction (g y) (u y)) D.domain → ∀ x ∈ D.domain, ∀ I,
      ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection (gaugeTransform D.frame g D.potential)) I u' x‖ = ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I u x‖ := by
    intro u u' hus hu' x hx I
    rw [eqOn_iteratedCovariantDerivAlong _ hU hu' I hx, eqOn_iteratedCovariantDerivAlong_groupAction hP hD.frame_isSmoothOn hD.potential_contDiffOn hg.contDiffOn hgd hus I hx,
      hP.norm_groupAction (hu x hx)]
  have nE : ∀ {u u' : RealFourSpace → InfinitesimalGaugeAlgebra r s}, ContDiffOn ℝ ∞ u D.domain →
      EqOn u' (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (u y)) D.domain → ∀ x ∈ D.domain, ∀ I,
      ‖iteratedCovariantDerivAlong D.frame (adjointConnection (gaugeTransform D.frame g D.potential)) I u' x‖ = ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I u x‖ := by
    intro u u' hus hu' x hx I
    rw [eqOn_iteratedCovariantDerivAlong _ hU hu' I hx, hcov I u hus x hx, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (hu x hx)]
  have hFeq : ∀ i j, EqOn ((D.applyGaugeTransform P g).fieldStrengthComponent i j) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (D.fieldStrengthComponent i j y)) D.domain :=
    fun i j y hy => hF y hy i j
  have hηeq : ∀ a, EqOn ((D.applyGaugeTransform P g).curvatureResidual P τ a) (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (D.curvatureResidual P τ a y)) D.domain :=
    fun a y hy => curvatureResidual_groupAction hP τ (fun i j => hF y hy i j) (hu y hy) a
  have hDeq : EqOn (P.chiralOperator D.frame (gaugeTransform D.frame g D.potential) (fun y => P.groupAction (g y) (D.spinor y)))
      (fun y => P.groupAction (g y) (P.chiralOperator D.frame D.potential D.spinor y)) D.domain :=
    fun y hy => chiralOperator_groupAction hP hD.frame_isSmoothOn hg.contDiffOn hgd hD.spinor_contDiffOn hy
  have hζeq : EqOn ((D.applyGaugeTransform P g).chiralSecondOrderResidual P) (fun y => P.groupAction (g y) (D.chiralSecondOrderResidual P y)) D.domain :=
    fun y hy => chiralOperatorAdjoint_groupAction hP hD.frame_isSmoothOn hg.contDiffOn hgd (contDiffOn_firstOrderOperator_of_frame hD.frame_isSmoothOn hPs hD.spinor_contDiffOn P.symbol) hDeq hy
  have hFs : ∀ i j, ContDiffOn ℝ ∞ (D.fieldStrengthComponent i j) D.domain := fun i j => contDiffOn_fieldStrength_apply hD.frame_isSmoothOn hD.potential_contDiffOn i j
  have hηs : ∀ a, ContDiffOn ℝ ∞ (D.curvatureResidual P τ a) D.domain := fun a => contDiffOn_curvatureResidual P τ hD.frame_isSmoothOn hD.potential_contDiffOn hD.spinor_contDiffOn a
  have hζs : ContDiffOn ℝ ∞ (D.chiralSecondOrderResidual P) D.domain :=
    (contDiffOn_firstOrderOperator_of_frame hD.frame_isSmoothOn (contDiffOn_negativeSpinorConnection P hD.frame_isSmoothOn hD.potential_contDiffOn) (contDiffOn_firstOrderOperator_of_frame hD.frame_isSmoothOn hPs hD.spinor_contDiffOn P.symbol) P.adjointSymbol).neg
  refine ⟨⟨hD.frame_isSmoothOn, hA', (hP.contDiff_groupAction.comp_contDiffOn hg.contDiffOn).clm_apply hD.spinor_contDiffOn⟩,
    fun x hx => ⟨fun d t => ?_, fun d t => ?_, fun k => ?_, hP.norm_groupAction (hu x hx) _,
      fun a => hηeq a hx, hDeq hx, hζeq hx⟩⟩
  · have h1 := fun a => jetsBoundedByScale_congr (w := 2) (d := d + 1) (t := t) (nE (hηs a) (hηeq a) x hx)
    have h2 := jetsBoundedByScale_congr (w := 3) (d := d + 1) (t := t) (nV hζs hζeq x hx)
    exact ⟨fun h => ⟨h.nonneg, h.structureCoeff_jetLe, fun a => (h1 a).1 (h.curvatureResidual_jetLe a), h2.1 h.chiralSecondOrderResidual_jetLe⟩,
      fun h => ⟨h.nonneg, h.structureCoeff_jetLe, fun a => (h1 a).2 (h.curvatureResidual_jetLe a), h2.2 h.chiralSecondOrderResidual_jetLe⟩⟩
  · have h1 := fun i j => jetsBoundedByScale_congr (w := 2) (d := d) (t := t) (nE (hFs i j) (hFeq i j) x hx)
    have h2 := jetsBoundedByScale_congr (w := 1) (d := d) (t := t)
      (nV (u' := (D.applyGaugeTransform P g).spinor) hD.spinor_contDiffOn (fun _ _ => rfl) x hx)
    exact ⟨fun h => ⟨fun i j => (h1 i j).1 (h.fieldStrength_jetLe i j), h2.1 h.spinor_jetLe⟩,
      fun h => ⟨fun i j => (h1 i j).2 (h.fieldStrength_jetLe i j), h2.2 h.spinor_jetLe⟩⟩
  · exact congrArg₂ (fun a b => a + b)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        iteratedCovariantDerivNormSq_congr (nE (hFs i j) (hFeq i j) x hx) k)
      (iteratedCovariantDerivNormSq_congr (nV (u' := (D.applyGaugeTransform P g).spinor) hD.spinor_contDiffOn (fun _ _ => rfl) x hx) (k + 1))

instance instFactGaugeInvarianceProperties [Fact CurvatureGaugeCovariant] : Fact GaugeInvarianceProperties := ⟨gaugeInvarianceProperties_of_gaugeCovariance⟩

end MonopoleEquations
