import MonopoleEquations.WeightedAnalysis.NegationIntertwining
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.NegationEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def deformationPerturbationForm (e k Pt Ph Qt Qh : ℝ) (x1 x3 : GaugeAlgebra) : FieldSpace →L[ℝ] DeformationTarget :=
  (e / 2) • mkDeformationCLM (-((Pt + Qt) • connectionComponent 0 + (Ph + Qh) • connectionComponent 2))
      ![(Pt - Qt) • connectionComponent 1 + (Qh - Ph) • connectionComponent 3, -((Pt + Qt) • connectionComponent 2 - (Ph + Qh) • connectionComponent 0),
        (Qt - Pt) • connectionComponent 3 - (Ph - Qh) • connectionComponent 1] 0 +
    k • mkDeformationCLM (-(InfinitesimalGaugeAlgebra.bracket x1 ∘L connectionComponent 1 + InfinitesimalGaugeAlgebra.bracket x3 ∘L connectionComponent 3))
      ![-(InfinitesimalGaugeAlgebra.bracket x1 ∘L connectionComponent 0 + InfinitesimalGaugeAlgebra.bracket x3 ∘L connectionComponent 2), InfinitesimalGaugeAlgebra.bracket x3 ∘L connectionComponent 1 - InfinitesimalGaugeAlgebra.bracket x1 ∘L connectionComponent 3,
        -(InfinitesimalGaugeAlgebra.bracket x3 ∘L connectionComponent 0 - InfinitesimalGaugeAlgebra.bracket x1 ∘L connectionComponent 2)]
      (-((imaginaryUnitAction 0 ∘L infinitesimalRepresentation x1 + imaginaryUnitAction 2 ∘L infinitesimalRepresentation x3) ∘L spinorComponent))

theorem fiberDirectionPart_eq_deformationPerturbationForm (D : CouplingPath) (s : ℝ) (z : ℂ) : D.fiberDirectionPart s z = deformationPerturbationForm (lengthScale z) (lengthScale z ^ D.coneExponentAt s) (derivAlongReal (logFirstFiberWarp (D.warpedMetricAt s)) z)
    (derivAlongImag (logFirstFiberWarp (D.warpedMetricAt s)) z) (derivAlongReal (logSecondFiberWarp (D.warpedMetricAt s)) z) (derivAlongImag (logSecondFiberWarp (D.warpedMetricAt s)) z) (firstFiberPotential (D.referenceConfigurationAt s) z) (secondFiberPotential (D.referenceConfigurationAt s) z) := rfl

section
variable (e k Pt Ph Qt Qh : ℝ) (x1 x3 : GaugeAlgebra) (v : FieldSpace)
theorem deformationGaugeProj_deformationPerturbationForm : deformationGaugeProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 v) = (e / 2) • -((Pt + Qt) • v.fst 0 + (Ph + Qh) • v.fst 2) +
    k • -(InfinitesimalGaugeAlgebra.bracket x1 (v.fst 1) + InfinitesimalGaugeAlgebra.bracket x3 (v.fst 3)) := rfl
theorem deformationEquationProj_deformationPerturbationForm_fst_zero : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 v)).fst 0 = (e / 2) • ((Pt - Qt) • v.fst 1 + (Qh - Ph) • v.fst 3) +
    k • -(InfinitesimalGaugeAlgebra.bracket x1 (v.fst 0) + InfinitesimalGaugeAlgebra.bracket x3 (v.fst 2)) := rfl
theorem deformationEquationProj_deformationPerturbationForm_fst_one : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 v)).fst 1 = (e / 2) • -((Pt + Qt) • v.fst 2 - (Ph + Qh) • v.fst 0) +
    k • (InfinitesimalGaugeAlgebra.bracket x3 (v.fst 1) - InfinitesimalGaugeAlgebra.bracket x1 (v.fst 3)) := rfl
theorem deformationEquationProj_deformationPerturbationForm_fst_two : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 v)).fst 2 = (e / 2) • ((Qt - Pt) • v.fst 3 - (Ph - Qh) • v.fst 1) +
    k • -(InfinitesimalGaugeAlgebra.bracket x3 (v.fst 0) - InfinitesimalGaugeAlgebra.bracket x1 (v.fst 2)) := rfl
theorem deformationEquationProj_deformationPerturbationForm_snd : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 v)).snd = (e / 2) • (0 : MatterSpace) +
    k • -(imaginaryUnitAction 0 (infinitesimalRepresentation x1 v.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation x3 v.snd)) := rfl
end

theorem deformationTarget_ext {w w' : DeformationTarget} (h1 : deformationGaugeProj w = deformationGaugeProj w') (h2 : ∀ k, (deformationEquationProj w).fst k = (deformationEquationProj w').fst k)
    (h3 : (deformationEquationProj w).snd = (deformationEquationProj w').snd) : w = w' := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ h3
  apply WithLp.ofLp_injective 2
  exact Prod.ext h1 (PiLp.ext h2)

theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem fieldInfinitesimalAction_fst (ξ : GaugeAlgebra) (u : FieldSpace) (i : Fin 4) : (fieldInfinitesimalAction ξ u).fst i = InfinitesimalGaugeAlgebra.bracket ξ (u.fst i) := rfl
theorem fieldInfinitesimalAction_snd (ξ : GaugeAlgebra) (u : FieldSpace) : (fieldInfinitesimalAction ξ u).snd = infinitesimalRepresentation ξ u.snd := rfl

theorem imaginaryUnits_one_zero_anticomm : imaginaryUnits 1 * imaginaryUnits 0 = -(imaginaryUnits 0 * imaginaryUnits 1) := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnits_one_two_anticomm : imaginaryUnits 1 * imaginaryUnits 2 = -(imaginaryUnits 2 * imaginaryUnits 1) := by ext <;> simp [imaginaryUnits]
theorem imaginaryUnitAction_anticomm_of_anticomm (a b : Fin 3) (hab : imaginaryUnits a * imaginaryUnits b = -(imaginaryUnits b * imaginaryUnits a)) (y : MatterSpace) : imaginaryUnitAction a (imaginaryUnitAction b y) = -imaginaryUnitAction b (imaginaryUnitAction a y) := by
  simp only [imaginaryUnitAction]
  rw [← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, hab, map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl

section
variable (hF : FieldComponentProperties) (hS : SymbolComplexStructureProperties)
include hF

theorem fieldNegationSymmetry_fst_zero (v : FieldSpace) : (fieldNegationSymmetry v).fst 0 = -gaugeNegationSymmetry (v.fst 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; rw [h]; rfl
theorem fieldNegationSymmetry_fst_one (v : FieldSpace) : (fieldNegationSymmetry v).fst 1 = gaugeNegationSymmetry (v.fst 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; rw [h]; rfl
theorem fieldNegationSymmetry_fst_two (v : FieldSpace) : (fieldNegationSymmetry v).fst 2 = -gaugeNegationSymmetry (v.fst 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; rw [h]; rfl
theorem fieldNegationSymmetry_fst_three (v : FieldSpace) : (fieldNegationSymmetry v).fst 3 = gaugeNegationSymmetry (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; rw [h]; rfl
theorem fieldNegationSymmetry_snd (v : FieldSpace) : (fieldNegationSymmetry v).snd = bifundamentalDoubletFirstRep.positiveAction negationLift v.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; rw [h]; rfl
theorem equationNegationSymmetry_fst_zero (y : EquationSpace) : (equationNegationSymmetry y).fst 0 = -gaugeNegationSymmetry (y.fst 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; exact (h y).1
theorem equationNegationSymmetry_fst_one (y : EquationSpace) : (equationNegationSymmetry y).fst 1 = gaugeNegationSymmetry (y.fst 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; exact (h y).2.1
theorem equationNegationSymmetry_fst_two (y : EquationSpace) : (equationNegationSymmetry y).fst 2 = -gaugeNegationSymmetry (y.fst 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; exact (h y).2.2.1
theorem equationNegationSymmetry_snd (y : EquationSpace) : (equationNegationSymmetry y).snd = -bifundamentalDoubletFirstRep.positiveAction negationLift y.snd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF; exact (h y).2.2.2
theorem deformationGaugeProj_deformationNegationSymmetry (w : DeformationTarget) : deformationGaugeProj (deformationNegationSymmetry w) = gaugeNegationSymmetry (deformationGaugeProj w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF
  exact congrArg (fun T : DeformationTarget →L[ℝ] GaugeAlgebra => T w) h
theorem deformationEquationProj_deformationNegationSymmetry (w : DeformationTarget) : deformationEquationProj (deformationNegationSymmetry w) = equationNegationSymmetry (deformationEquationProj w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF
  exact congrArg (fun T : DeformationTarget →L[ℝ] EquationSpace => T w) h
theorem positiveAction_imaginaryUnitAction_of_anticomm (a : Fin 3) (hab : imaginaryUnits 1 * imaginaryUnits a = -(imaginaryUnits a * imaginaryUnits 1)) (x : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction negationLift (imaginaryUnitAction a x) = -imaginaryUnitAction a (bifundamentalDoubletFirstRep.positiveAction negationLift x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hF
  have hq : ∀ b y, bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (bifundamentalDoubletFirstRep.quaternionMul b y) = bifundamentalDoubletFirstRep.quaternionMul b (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge y) := fun b y => by
    have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T y) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul imaginaryUnitGauge b); simpa using this
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  show imaginaryUnitAction 1 (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) x)) = _
  rw [hq]; exact imaginaryUnitAction_anticomm_of_anticomm 1 a hab _

include hS
theorem gaugeNegationSymmetry_bracket (ξ η : GaugeAlgebra) : gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (gaugeNegationSymmetry ξ) (gaugeNegationSymmetry η) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := hS
  have h := congrArg (fun T : FieldSpace →L[ℝ] FieldSpace => (T (mkField (fun _ => η) 0)).fst 1) (hr ξ).2.2.2.2
  simp only [ContinuousLinearMap.comp_apply, fieldInfinitesimalAction_fst, fieldNegationSymmetry_fst_one hF, mkField_fst] at h
  exact h.symm
theorem positiveAction_gaugeAction (ξ : GaugeAlgebra) (φ : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (infinitesimalRepresentation ξ φ) = infinitesimalRepresentation (gaugeNegationSymmetry ξ) (bifundamentalDoubletFirstRep.positiveAction negationLift φ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := hS
  have h := congrArg (fun T : FieldSpace →L[ℝ] FieldSpace => (T (mkField 0 φ)).snd) (hr ξ).2.2.2.2
  simp only [ContinuousLinearMap.comp_apply, fieldInfinitesimalAction_snd, fieldNegationSymmetry_snd hF, mkField_snd] at h
  exact h.symm

theorem intertwines_deformationPerturbationForm_neg (e k Pt Ph Qt Qh : ℝ) {x1 x3 : GaugeAlgebra} (hx1 : gaugeNegationSymmetry x1 = -x1) (hx3 : gaugeNegationSymmetry x3 = -x3) :
    IntertwinesNegationSymmetries (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3) (deformationPerturbationForm e k (-Pt) (-Ph) (-Qt) (-Qh) (-x1) (-x3)) := by
  unfold IntertwinesNegationSymmetries
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply]
  apply deformationTarget_ext
  · rw [deformationGaugeProj_deformationNegationSymmetry hF, deformationGaugeProj_deformationPerturbationForm, deformationGaugeProj_deformationPerturbationForm, fieldNegationSymmetry_fst_zero hF, fieldNegationSymmetry_fst_one hF, fieldNegationSymmetry_fst_two hF, fieldNegationSymmetry_fst_three hF]
    simp only [map_add, map_neg, map_smul, gaugeNegationSymmetry_bracket hF hS, hx1, hx3, neg_neg, ContinuousLinearMap.neg_apply]
    module
  · have h0 : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 (fieldNegationSymmetry v))).fst 0 =
        (equationNegationSymmetry (deformationEquationProj (deformationPerturbationForm e k (-Pt) (-Ph) (-Qt) (-Qh) (-x1) (-x3) v))).fst 0 := by
      rw [equationNegationSymmetry_fst_zero hF, deformationEquationProj_deformationPerturbationForm_fst_zero, deformationEquationProj_deformationPerturbationForm_fst_zero, fieldNegationSymmetry_fst_zero hF, fieldNegationSymmetry_fst_one hF, fieldNegationSymmetry_fst_two hF, fieldNegationSymmetry_fst_three hF]
      simp only [map_add, map_sub, map_neg, map_smul, gaugeNegationSymmetry_bracket hF hS, hx1, hx3, neg_neg, ContinuousLinearMap.neg_apply]
      module
    have h1 : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 (fieldNegationSymmetry v))).fst 1 =
        (equationNegationSymmetry (deformationEquationProj (deformationPerturbationForm e k (-Pt) (-Ph) (-Qt) (-Qh) (-x1) (-x3) v))).fst 1 := by
      rw [equationNegationSymmetry_fst_one hF, deformationEquationProj_deformationPerturbationForm_fst_one, deformationEquationProj_deformationPerturbationForm_fst_one, fieldNegationSymmetry_fst_zero hF, fieldNegationSymmetry_fst_one hF, fieldNegationSymmetry_fst_two hF, fieldNegationSymmetry_fst_three hF]
      simp only [map_add, map_sub, map_neg, map_smul, gaugeNegationSymmetry_bracket hF hS, hx1, hx3, neg_neg, ContinuousLinearMap.neg_apply]
      module
    have h2 : (deformationEquationProj (deformationPerturbationForm e k Pt Ph Qt Qh x1 x3 (fieldNegationSymmetry v))).fst 2 =
        (equationNegationSymmetry (deformationEquationProj (deformationPerturbationForm e k (-Pt) (-Ph) (-Qt) (-Qh) (-x1) (-x3) v))).fst 2 := by
      rw [equationNegationSymmetry_fst_two hF, deformationEquationProj_deformationPerturbationForm_fst_two, deformationEquationProj_deformationPerturbationForm_fst_two, fieldNegationSymmetry_fst_zero hF, fieldNegationSymmetry_fst_one hF, fieldNegationSymmetry_fst_two hF, fieldNegationSymmetry_fst_three hF]
      simp only [map_add, map_sub, map_neg, map_smul, gaugeNegationSymmetry_bracket hF hS, hx1, hx3, neg_neg, ContinuousLinearMap.neg_apply]
      module
    intro j; rw [deformationEquationProj_deformationNegationSymmetry hF]; fin_cases j
    exacts [h0, h1, h2]
  · rw [deformationEquationProj_deformationNegationSymmetry hF, equationNegationSymmetry_snd hF, deformationEquationProj_deformationPerturbationForm_snd, deformationEquationProj_deformationPerturbationForm_snd, fieldNegationSymmetry_snd hF]
    simp only [map_add, map_neg, map_smul, smul_zero, zero_add, positiveAction_imaginaryUnitAction_of_anticomm hF 0 imaginaryUnits_one_zero_anticomm, positiveAction_imaginaryUnitAction_of_anticomm hF 2 imaginaryUnits_one_two_anticomm,
      positiveAction_gaugeAction hF hS, hx1, hx3, neg_neg, ContinuousLinearMap.neg_apply]
    module
end

end MonopoleEquations.NegationEquivariance
