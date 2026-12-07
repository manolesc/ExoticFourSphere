import MonopoleEquations.RoundFourSphere.GaugeDirectionCovariantDerivative
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus
variable {r s : ℕ}

theorem contDiffOn_clutchingTransition_and_mem_unitary [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    ContDiffOn ℝ ∞ (clutchingTransition v.clutchingMap) {0}ᶜ ∧ ∀ y, y ≠ 0 → clutchingTransition v.clutchingMap y ∈ unitary (SpinGaugeMonoid r s) :=
  ((Fact.out : ChiralOperatorConformalCovariance) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) ((Fact.out : CotangentAdjointRepresentationProperties) r s).1 v hv).1

theorem spinGaugeMonoid_star_smul (c : ℝ) (x : SpinGaugeMonoid r s) : star (c • x) = c • star x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp
  · ext <;> simp
  · exact star_real_smul c x.2.2

def tripleAlgebraStarCLM : SpinGaugeMonoid r s →L[ℝ] SpinGaugeMonoid r s :=
  LinearMap.toContinuousLinearMap ⟨⟨fun x => star x, fun x y => star_add x y⟩, spinGaugeMonoid_star_smul⟩

theorem adjointAction_clutchingMap_smooth_isometric {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    ContDiffOn ℝ ∞ (fun y => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y)) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (fun y => InfinitesimalGaugeAlgebra.adjointAction (star (v.clutchingMap y))) {0}ᶜ ∧
    ∀ y, y ≠ 0 → (∀ w, ‖InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y) w‖ = ‖w‖) ∧ ∀ w, InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y) (InfinitesimalGaugeAlgebra.adjointAction (star (v.clutchingMap y)) w) = w := by
  have hc := hv.isClutchingMap
  refine ⟨contDiff_adjointAction.comp_contDiffOn hc.1, contDiff_adjointAction.comp_contDiffOn ?_, fun y hy =>
    ⟨fun w => norm_adjointAction_of_mem_unitary (hc.2 y hy) w, fun w => adjointAction_adjointAction_star (hc.2 y hy) w⟩⟩
  exact (gaugeAlgebraStarCLM (r := r) (s := s)).contDiff.comp_contDiffOn hc.1

theorem negativeAction_clutchingTransition_smooth_isometric [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    ContDiffOn ℝ ∞ (fun y => (cotangentAdjointRepresentation r s).negativeAction (clutchingTransition v.clutchingMap y)) {0}ᶜ ∧
    ContDiffOn ℝ ∞ (fun y => (cotangentAdjointRepresentation r s).negativeAction (star (clutchingTransition v.clutchingMap y))) {0}ᶜ ∧
    ∀ y, y ≠ 0 → (∀ w, ‖(cotangentAdjointRepresentation r s).negativeAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, (cotangentAdjointRepresentation r s).negativeAction (clutchingTransition v.clutchingMap y) ((cotangentAdjointRepresentation r s).negativeAction (star (clutchingTransition v.clutchingMap y)) w) = w := by
  have hV := ((Fact.out : CotangentAdjointRepresentationProperties) r s).1
  have hk := contDiffOn_clutchingTransition_and_mem_unitary hv
  refine ⟨(contDiff_negativeAction hV).comp_contDiffOn hk.1, (contDiff_negativeAction hV).comp_contDiffOn
    ((tripleAlgebraStarCLM (r := r) (s := s)).contDiff.comp_contDiffOn hk.1), fun y hy =>
    ⟨fun w => norm_negativeAction_of_mem_unitary hV (hk.2 y hy) w, fun w => negativeAction_negativeAction_star hV (hk.2 y hy) w⟩⟩

theorem differentiableAt_of_contDiff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (h : ContDiff ℝ ∞ f) (x : E) : DifferentiableAt ℝ f x :=
  h.contDiffAt.differentiableAt (by simp)

theorem exists_gauge_removing_radialComponent [Fact ExistsGaugeRemovingRadialComponent] [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    {a a1 : GaugePotential r s} (hS : v.IsAdjointOneForm a a1) (hd : ∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a y).snd = 0) :
    ∃ ξ ξ1 b, v.IsAdjointSection 0 ξ ξ1 ∧ ξ1 0 = 0 ∧ v.IsAdjointOneForm (a - covariantDeriv Frame.flat (adjointConnection v.potential) ξ) b ∧
      (∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) (a - covariantDeriv Frame.flat (adjointConnection v.potential) ξ) y).snd = 0) ∧
      ContDiff ℝ ∞ b ∧ ∀ w ∈ ball (0 : RealFourSpace) 1, contract w (b w) = 0 ∧
        (codiffSelfDualOperator Frame.flat (adjointConnection v.potentialAtInfinity) b w).snd = 0 := by
  have hV := ((Fact.out : CotangentAdjointRepresentationProperties) r s).1
  have hW := (Fact.out : ChiralOperatorConformalCovariance) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) hV v hv
  obtain ⟨ξ1, hξ1s, hξ1c, hξ10, hrad⟩ := (Fact.out : ExistsGaugeRemovingRadialComponent) r s v.potentialAtInfinity a1 hv.contDiff_potentialAtInfinity hS.contDiff_atInfinity
  have hρ := adjointAction_clutchingMap_smooth_isometric hv
  obtain ⟨ξ, hξ⟩ := ((Fact.out : WeightedSectionCalculus) (InfinitesimalGaugeAlgebra r s) (fun y => InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y))
    (fun y => InfinitesimalGaugeAlgebra.adjointAction (star (v.clutchingMap y))) 0 hρ.2.1 hρ.2.2).2.2.2.1 ξ1 hξ1s hξ1c hρ.1
  have hS0 : v.IsAdjointSection 0 ξ ξ1 := hξ
  have hcov := hW.2.2.2.2.2.1 ξ ξ1 hS0
  have hS' := isWeightedSection_sub hS hcov
  have hd' : ∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) (a - covariantDeriv Frame.flat (adjointConnection v.potential) ξ) y).snd = 0 := by
    intro y
    rw [codiffSelfDualOperator_sub (differentiableAt_of_contDiff hS.contDiff y) (differentiableAt_of_contDiff (contDiff_covariantDeriv hv.contDiff_potential hξ.contDiff) y)]
    simp [hd y, codiffSelfDualOperator_covariantDeriv_snd_eq_zero hv.contDiff_potential hv.selfDualFieldStrength_eq_zero hξ.contDiff y]
  exact ⟨ξ, ξ1, a1 - covariantDeriv Frame.flat (adjointConnection v.potentialAtInfinity) ξ1, hS0, hξ10, hS', hd', hS'.contDiff_atInfinity,
    fun w hw => ⟨hrad w hw, hW.2.2.2.2.2.2 _ _ hS' hd' w⟩⟩

theorem cotangentTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W)
    (i : Fin 4) : pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]

theorem exists_isWeightedSection_three_of_contract_eq_zero [Fact RadialFormFactorization] [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    {a' b : GaugePotential r s} (hS : v.IsAdjointOneForm a' b) (hb : ContDiff ℝ ∞ b)
    (hb1 : ∀ w ∈ ball (0 : RealFourSpace) 1, contract w (b w) = 0 ∧ (codiffSelfDualOperator Frame.flat (adjointConnection v.potentialAtInfinity) b w).snd = 0) :
    ∃ ψ1, IsWeightedSection 3 (fun y => (cotangentAdjointRepresentation r s).negativeAction (clutchingTransition v.clutchingMap y)) a' ψ1 := by
  have hV := ((Fact.out : CotangentAdjointRepresentationProperties) r s).1
  have hW := (Fact.out : ChiralOperatorConformalCovariance) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) hV v hv
  obtain ⟨G, hGs, hG⟩ := (Fact.out : RadialFormFactorization) r s v.potentialAtInfinity b hv.contDiff_potentialAtInfinity hb hb1
  have hρ := negativeAction_clutchingTransition_smooth_isometric hv
  suffices hpt : ∀ y, y ≠ 0 → ‖y‖⁻¹ < 1 →
      a' y = ‖y‖⁻¹ ^ 3 • (cotangentAdjointRepresentation r s).negativeAction (clutchingTransition v.clutchingMap y) ((fun w => -G w) (quaternionNegInv y)) by
    obtain ⟨ψ1, hψ, -⟩ := ((Fact.out : WeightedSectionCalculus) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) _ _ 3 hρ.2.1 hρ.2.2).2.2.2.2 a'
      (fun w => -G w) 1 one_pos hS.contDiff hGs.neg hpt
    exact ⟨ψ1, hψ⟩
  intro y hy hy1
  have hw : quaternionNegInv y ∈ ball (0 : RealFourSpace) 1 := by rw [mem_ball_zero_iff, norm_quaternionNegInv]; exact hy1
  rw [hS.eq_norm_inv_pow_smul y hy, pow_zero, one_smul, hW.2.1 y hy]
  refine PiLp.ext fun m => ?_
  rw [PiLp.smul_apply, cotangentAdjointRepresentation_negativeAction_apply, cotangentTensorMap_apply]
  have e1 : ∑ j, (‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y) (EuclideanSpace.single m 1) j •
      InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y) (b (quaternionNegInv y) j) = ∑ n, (∑ j, (‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition v.clutchingMap) y)
        (EuclideanSpace.single m 1) j * leftRightMulMatrix (toQuaternion (quaternionNegInv y)) 1 j n) • InfinitesimalGaugeAlgebra.adjointAction (v.clutchingMap y) (G (quaternionNegInv y) n) := by
    simp only [hG _ hw, map_sum, map_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [e1]
  simp only [sum_frameChange_mul_leftRightMulMatrix_quaternionNegInv hy, clutchingTransition, Finset.smul_sum, smul_smul, PiLp.neg_apply, map_neg, smul_neg, neg_smul]

end UnitaryGaugeActionCalculus
end MonopoleEquations
