import MonopoleEquations.WeightedAnalysis.ImaginaryUnitGaugeFibreAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreNegationSymmetry
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem positiveAction_negationLift_apply_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.positiveAction negationLift v) = v := by
  rw [← ContinuousLinearMap.mul_apply, positiveAction_negationLift_mul_self]; rfl

theorem positiveAction_negationLift_conj_groupAction (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction negationLift * bifundamentalDoubletFirstRep.groupAction g * bifundamentalDoubletFirstRep.positiveAction negationLift = bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * g * star imaginaryUnitGauge) :=
  calc bifundamentalDoubletFirstRep.positiveAction negationLift * bifundamentalDoubletFirstRep.groupAction g * bifundamentalDoubletFirstRep.positiveAction negationLift
      = bifundamentalDoubletFirstRep.positiveAction negationLift * bifundamentalDoubletFirstRep.groupAction g * (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1))) := by rw [groupAction_mul_quaternionMul_eq_positiveAction]
    _ = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge * bifundamentalDoubletFirstRep.groupAction g * bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge)) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) := by
        show bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge * bifundamentalDoubletFirstRep.groupAction g * _ = _; simp only [mul_assoc]
    _ = bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * g * star imaginaryUnitGauge) := by
        rw [← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul, mul_assoc, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, imaginaryUnits_one_mul_star_self, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, mul_one]

theorem positiveAction_negationLift_conj_gaugeAction (ξ : GaugeAlgebra) : bifundamentalDoubletFirstRep.positiveAction negationLift * infinitesimalRepresentation ξ * bifundamentalDoubletFirstRep.positiveAction negationLift = infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) :=
  calc bifundamentalDoubletFirstRep.positiveAction negationLift * infinitesimalRepresentation ξ * bifundamentalDoubletFirstRep.positiveAction negationLift
      = bifundamentalDoubletFirstRep.positiveAction negationLift * infinitesimalRepresentation ξ * (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1))) := by rw [groupAction_mul_quaternionMul_eq_positiveAction]
    _ = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge * infinitesimalRepresentation ξ) * bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) := by
        show bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge * infinitesimalRepresentation ξ * _ = _; simp only [mul_assoc]
    _ = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) * (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge * bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge)) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) := by
        rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction imaginaryUnitGauge_mem_unitary]; simp only [mul_assoc]
    _ = infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) * (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1))) := by
        rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_star_self imaginaryUnitGauge_mem_unitary, mul_one, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_mul_quaternionMul_comm, mul_assoc]
    _ = infinitesimalRepresentation (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) := by rw [← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, imaginaryUnits_one_mul_star_self, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, mul_one]

theorem ofGaugeAlgebra_star (y : GaugeAmbientAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (star y) = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra y := by
  refine PiLp.ext fun α => ?_
  rcases α with ⟨a, k⟩ | b
  · rw [PiLp.neg_apply, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl]
    fin_cases k <;> simp [imCoords]
  · rw [PiLp.neg_apply, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]
    simp

theorem ofGaugeAlgebra_conj_imaginaryUnitGauge (x : GaugeAmbientAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (imaginaryUnitGauge * x * star imaginaryUnitGauge) = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra x) := by
  rw [gaugeNegationSymmetry, GaugeAlgebraBracketFormulas.adjointAction_def, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, map_smul, map_sub,
    show imaginaryUnitGauge * star x * star imaginaryUnitGauge = star (imaginaryUnitGauge * x * star imaginaryUnitGauge) by simp only [star_mul, star_star, mul_assoc], ofGaugeAlgebra_star,
    sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

theorem fibreNegationSymmetry_map_mul_star_involutive : (∀ w w' : ModelFibreAlgebra, fibreNegationSymmetry (w.mul w') = (fibreNegationSymmetry w).mul (fibreNegationSymmetry w') ∧ fibreNegationSymmetry w.star = (fibreNegationSymmetry w).star ∧
      fibreNegationSymmetry (fibreNegationSymmetry w) = w) ∧ fibreNegationSymmetry fibreOne = fibreOne ∧
    (∀ g, fibreNegationSymmetry (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g) = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (imaginaryUnitGauge * g * star imaginaryUnitGauge)) ∧ (∀ ξ, fibreNegationSymmetry (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (gaugeNegationSymmetry ξ)) := by
  refine ⟨fun w w' => ⟨?_, ?_, ?_⟩, ?_, fun g => ?_, fun ξ => ?_⟩
  · apply fibreAlgebra_ext
    · simp only [fibreNegationSymmetry_gaugePart, gaugePart_mul]; exact conj_mul_eq_mul_conj_of_mul_eq_one (Unitary.star_mul_self_of_mem imaginaryUnitGauge_mem_unitary) _ _
    · simp only [fibreNegationSymmetry_adjointPart, adjointPart_mul]; exact conj_mul_eq_mul_conj_of_mul_eq_one adjointAction_imaginaryUnitGauge_mul_self _ _
    · simp only [fibreNegationSymmetry_positivePart, positivePart_mul]; exact conj_mul_eq_mul_conj_of_mul_eq_one positiveAction_negationLift_mul_self _ _
    · simp only [fibreNegationSymmetry_negativePart, negativePart_mul]; exact conj_mul_eq_mul_conj_of_mul_eq_one positiveAction_negationLift_mul_self _ _
  · apply fibreAlgebra_ext
    · simp only [fibreNegationSymmetry_gaugePart, FibreAlgebraLinearMaps.gaugePart_star, star_mul, star_star, mul_assoc]
    · simp only [fibreNegationSymmetry_adjointPart, adjointPart_star, adjoint_mul, adjoint_adjointAction_imaginaryUnitGauge, mul_assoc]
    · simp only [fibreNegationSymmetry_positivePart, positivePart_star, adjoint_mul, adjoint_positiveAction_negationLift, mul_assoc]
    · simp only [fibreNegationSymmetry_negativePart, negativePart_star, adjoint_mul, adjoint_positiveAction_negationLift, mul_assoc]
  · apply fibreAlgebra_ext
    · simp only [fibreNegationSymmetry_gaugePart]; exact imaginaryUnitGauge_conj_conj _
    · simp only [fibreNegationSymmetry_adjointPart]; exact conj_conj_of_mul_self_eq_one adjointAction_imaginaryUnitGauge_mul_self _
    · simp only [fibreNegationSymmetry_positivePart]; exact conj_conj_of_mul_self_eq_one positiveAction_negationLift_mul_self _
    · simp only [fibreNegationSymmetry_negativePart]; exact conj_conj_of_mul_self_eq_one positiveAction_negationLift_mul_self _
  · apply fibreAlgebra_ext
    · rw [fibreNegationSymmetry_gaugePart, fibreOne, FibreAlgebraLinearMaps.gaugePart_mk, mul_one, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary]
    · rw [fibreNegationSymmetry_adjointPart, fibreOne, FibreAlgebraLinearMaps.adjointPart_mk, mul_one, adjointAction_imaginaryUnitGauge_mul_self]
    · rw [fibreNegationSymmetry_positivePart, fibreOne, FibreAlgebraLinearMaps.positivePart_mk, mul_one, positiveAction_negationLift_mul_self]
    · rw [fibreNegationSymmetry_negativePart, fibreOne, FibreAlgebraLinearMaps.negativePart_mk, mul_one, positiveAction_negationLift_mul_self]
  · apply fibreAlgebra_ext
    · rw [fibreNegationSymmetry_gaugePart, QuaternionicRepresentation.gaugeToFibreAlgebra, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.gaugePart_mk, FibreAlgebraLinearMaps.gaugePart_mk]
    · rw [fibreNegationSymmetry_adjointPart, QuaternionicRepresentation.gaugeToFibreAlgebra, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.adjointPart_mk, FibreAlgebraLinearMaps.adjointPart_mk, InfinitesimalGaugeAlgebra.adjointAction_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, adjointAction_star_imaginaryUnitGauge]
    · rw [fibreNegationSymmetry_positivePart, QuaternionicRepresentation.gaugeToFibreAlgebra, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.positivePart_mk, FibreAlgebraLinearMaps.positivePart_mk]; exact positiveAction_negationLift_conj_groupAction g
    · rw [fibreNegationSymmetry_negativePart, QuaternionicRepresentation.gaugeToFibreAlgebra, QuaternionicRepresentation.gaugeToFibreAlgebra, FibreAlgebraLinearMaps.negativePart_mk, FibreAlgebraLinearMaps.negativePart_mk]; exact positiveAction_negationLift_conj_groupAction g
  · apply fibreAlgebra_ext
    · rw [fibreNegationSymmetry_gaugePart, QuaternionicRepresentation.infinitesimalToFibreAlgebra, QuaternionicRepresentation.infinitesimalToFibreAlgebra, FibreAlgebraLinearMaps.gaugePart_mk, FibreAlgebraLinearMaps.gaugePart_mk, gaugeNegationSymmetry, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]
    · rw [fibreNegationSymmetry_adjointPart, QuaternionicRepresentation.infinitesimalToFibreAlgebra, QuaternionicRepresentation.infinitesimalToFibreAlgebra, FibreAlgebraLinearMaps.adjointPart_mk, FibreAlgebraLinearMaps.adjointPart_mk, gaugeNegationSymmetry]
      ext1 η
      show InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge η)) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) η
      rw [InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary imaginaryUnitGauge_mem_unitary, adjointAction_imaginaryUnitGauge_apply_apply]
    · rw [fibreNegationSymmetry_positivePart, QuaternionicRepresentation.infinitesimalToFibreAlgebra, QuaternionicRepresentation.infinitesimalToFibreAlgebra, FibreAlgebraLinearMaps.positivePart_mk, FibreAlgebraLinearMaps.positivePart_mk]; exact positiveAction_negationLift_conj_gaugeAction ξ
    · rw [fibreNegationSymmetry_negativePart, QuaternionicRepresentation.infinitesimalToFibreAlgebra, QuaternionicRepresentation.infinitesimalToFibreAlgebra, FibreAlgebraLinearMaps.negativePart_mk, FibreAlgebraLinearMaps.negativePart_mk]; exact positiveAction_negationLift_conj_gaugeAction ξ

theorem fibreNegationSymmetry_parts_intertwine (w : ModelFibreAlgebra) : (fibreNegationSymmetry w).gaugePart = imaginaryUnitGauge * w.gaugePart * star imaginaryUnitGauge ∧ InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fibreNegationSymmetry w).gaugePart = gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) ∧
    (∀ u, (fibreNegationSymmetry w).actOnConfig (fieldNegationSymmetry u) = fieldNegationSymmetry (w.actOnConfig u)) ∧ (∀ y, (fibreNegationSymmetry w).actOnEquation (equationNegationSymmetry y) = equationNegationSymmetry (w.actOnEquation y)) ∧
    (∀ ξ, (fibreNegationSymmetry w).adjointPart (gaugeNegationSymmetry ξ) = gaugeNegationSymmetry (w.adjointPart ξ)) ∧ ∀ v, (fibreNegationSymmetry w).positivePart (bifundamentalDoubletFirstRep.positiveAction negationLift v) = bifundamentalDoubletFirstRep.positiveAction negationLift (w.positivePart v) := by
  obtain ⟨hX, hY, -⟩ := actOnConfig_actOnEquation_apply_gaugeToFibreAlgebra
  refine ⟨fibreNegationSymmetry_gaugePart w, by rw [fibreNegationSymmetry_gaugePart]; exact ofGaugeAlgebra_conj_imaginaryUnitGauge w.gaugePart, fun u => ?_, fun y => ?_, fun ξ => ?_, fun v => ?_⟩
  · rw [hX, hX]
    refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [mkField_fst, fieldNegationSymmetry_fst, fibreNegationSymmetry_adjointPart, map_smul, ContinuousLinearMap.mul_apply, gaugeNegationSymmetry, adjointAction_imaginaryUnitGauge_apply_apply]
    · simp only [mkField_snd, fieldNegationSymmetry_snd, fibreNegationSymmetry_positivePart, ContinuousLinearMap.mul_apply, positiveAction_negationLift_apply_apply]
  · refine equationSpace_ext (fun k => ?_) ?_
    · rw [(hY _ _).1, equationNegationSymmetry_fst, equationNegationSymmetry_fst, (hY _ _).1]
      simp only [fibreNegationSymmetry_adjointPart, map_smul, ContinuousLinearMap.mul_apply, gaugeNegationSymmetry, adjointAction_imaginaryUnitGauge_apply_apply]
    · rw [(hY _ _).2, equationNegationSymmetry_snd, equationNegationSymmetry_snd, (hY _ _).2, negativeAction_negationLift]
      simp only [fibreNegationSymmetry_negativePart, ContinuousLinearMap.neg_apply, map_neg, ContinuousLinearMap.mul_apply, positiveAction_negationLift_apply_apply]
  · simp only [fibreNegationSymmetry_adjointPart, ContinuousLinearMap.mul_apply, gaugeNegationSymmetry, adjointAction_imaginaryUnitGauge_apply_apply]
  · simp only [fibreNegationSymmetry_positivePart, ContinuousLinearMap.mul_apply, positiveAction_negationLift_apply_apply]

end MonopoleEquations.FibreNegationSymmetry
