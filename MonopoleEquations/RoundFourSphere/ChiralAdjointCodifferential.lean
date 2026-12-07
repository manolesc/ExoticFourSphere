import MonopoleEquations.RoundFourSphere.RadialGaugeFixing
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus
variable {r s : ℕ}

theorem quaternionNegInv_zero : quaternionNegInv (0 : RealFourSpace) = 0 := by
  have := norm_quaternionNegInv (0 : RealFourSpace); rw [norm_zero, inv_zero] at this; exact norm_eq_zero.1 this

theorem chiralOperatorAdjoint_eq_gaugeAlgebraTmulOne_codiff [Fact CotangentAdjointRepresentationProperties] {A a : GaugePotential r s} (hd : ∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection A) a y).snd = 0) (y : RealFourSpace) :
    (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat A a y = gaugeAlgebraTmulOne (codiffSelfDualOperator Frame.flat (adjointConnection A) a y).fst := by
  have h := ((Fact.out : CotangentAdjointRepresentationProperties) r s).2.2.2.2.1 A a y
  refine PiLp.ext fun m => ?_
  fin_cases m
  · simpa [gaugeAlgebraTmulOne] using h.1
  · simpa [gaugeAlgebraTmulOne, hd y] using h.2 0
  · simpa [gaugeAlgebraTmulOne, hd y] using h.2 1
  · simpa [gaugeAlgebraTmulOne, hd y] using h.2 2

theorem contDiff_codiff_and_isAdjointSection_six [Fact SmoothDivisionByCoordinate] [Fact ChiralOperatorConformalCovariance] [Fact CotangentAdjointRepresentationProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {a' ψ1 : GaugePotential r s}
    (hψ : IsWeightedSection 3 (fun y => (cotangentAdjointRepresentation r s).negativeAction (clutchingTransition v.clutchingMap y)) a' ψ1)
    (hd : ∀ y, (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a' y).snd = 0) :
    ContDiff ℝ ∞ (fun y => (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a' y).fst) ∧
    ∃ f', v.IsAdjointSection 6 (fun y => (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a' y).fst) f' := by
  have hV := ((Fact.out : CotangentAdjointRepresentationProperties) r s).1
  have hW := (Fact.out : ChiralOperatorConformalCovariance) r s (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (cotangentAdjointRepresentation r s) (fun _ => 0) hV v hv
  have hχ := hW.2.2.1 a' ψ1 hψ
  set f : RealFourSpace → InfinitesimalGaugeAlgebra r s := fun y => (codiffSelfDualOperator Frame.flat (adjointConnection v.potential) a' y).fst with hfdef
  set χ1 := (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat v.potentialAtInfinity ψ1 with hχ1
  have hadj : ∀ y, (cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat v.potential a' y = gaugeAlgebraTmulOne (f y) := chiralOperatorAdjoint_eq_gaugeAlgebraTmulOne_codiff hd
  have hf : ContDiff ℝ ∞ f := by
    have : f = fun y => piLpProj (InfinitesimalGaugeAlgebra r s) 0 ((cotangentAdjointRepresentation r s).chiralOperatorAdjoint Frame.flat v.potential a' y) := by
      funext y; rw [hadj]; simp [gaugeAlgebraTmulOne]
    rw [this]; exact (piLpProj (InfinitesimalGaugeAlgebra r s) 0).contDiff.comp hχ.contDiff
  refine ⟨hf, ?_⟩
  set f1 : RealFourSpace → InfinitesimalGaugeAlgebra r s := fun w => ‖quaternionNegInv w‖ ^ 6 • InfinitesimalGaugeAlgebra.adjointAction (star (v.clutchingMap (quaternionNegInv w))) (f (quaternionNegInv w)) with hf1
  have hqc : ContinuousOn quaternionNegInv {0}ᶜ := contDiffOn_quaternionNegInv_and_involutive_norm.1.continuousOn
  have hmaps : MapsTo quaternionNegInv {0}ᶜ {0}ᶜ := fun w hw => quaternionNegInv_ne_zero hw
  have hf1c : ContinuousOn f1 {0}ᶜ := by
    refine ((continuous_norm.comp_continuousOn hqc).pow 6).smul ?_
    refine ContinuousOn.clm_apply ?_ (hf.continuous.comp_continuousOn hqc)
    exact contDiff_adjointAction.continuous.comp_continuousOn ((gaugeAlgebraStarCLM (r := r) (s := s)).continuous.comp_continuousOn
      (hv.isClutchingMap.1.continuousOn.comp hqc hmaps))
  have hkey : ∀ w, w ≠ 0 → -(χ1 w 0) = w 0 • f1 w := by
    intro w hw
    obtain ⟨y, rfl⟩ : ∃ y, w = quaternionNegInv y := ⟨quaternionNegInv w, (quaternionNegInv_quaternionNegInv w).symm⟩
    have hy : y ≠ 0 := by rintro rfl; exact hw quaternionNegInv_zero
    have hN : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have hk := (contDiffOn_clutchingTransition_and_mem_unitary hv).2 y hy
    have e1 : χ1 (quaternionNegInv y) = ‖y‖ ^ 5 • (cotangentAdjointRepresentation r s).positiveAction (star (clutchingTransition v.clutchingMap y)) (gaugeAlgebraTmulOne (f y)) := by
      have h2 := congrArg ((cotangentAdjointRepresentation r s).positiveAction (star (clutchingTransition v.clutchingMap y))) (hχ.eq_norm_inv_pow_smul y hy)
      rw [map_smul, positiveAction_star_positiveAction hV hk, hadj] at h2
      rw [h2, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hN), one_smul]
    rw [e1, PiLp.smul_apply, cotangentAdjointRepresentation_positiveAction_apply, quaternionNegInv_apply_zero, normSq_toQuaternion]
    simp only [hf1, quaternionNegInv_quaternionNegInv, Fin.sum_univ_four, gaugeAlgebraTmulOne, clutchingTransition]
    simp [leftRightMulMatrix, quaternionCoords, quaternion_star_smul, toQuaternion_re, smul_smul, quaternionBasis]
    congr 1
    field_simp
  obtain ⟨f', hf's, hf'eq⟩ := (Fact.out : SmoothDivisionByCoordinate) (InfinitesimalGaugeAlgebra r s) (fun w => -(χ1 w 0)) f1
    ((piLpProj (InfinitesimalGaugeAlgebra r s) 0).contDiff.comp hχ.contDiff_atInfinity).neg hf1c hkey
  refine ⟨f', hf, hf's, fun y hy => ?_⟩
  have hN : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  rw [hf'eq (quaternionNegInv_ne_zero hy)]
  simp only [hf1, quaternionNegInv_quaternionNegInv, norm_quaternionNegInv, map_smul]
  rw [adjointAction_adjointAction_star (hv.isClutchingMap.2 y hy), smul_smul]
  convert (one_smul ℝ (f y)).symm using 2
  field_simp

end UnitaryGaugeActionCalculus
end MonopoleEquations
