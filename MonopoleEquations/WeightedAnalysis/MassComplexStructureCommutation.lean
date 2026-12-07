import MonopoleEquations.WeightedAnalysis.ActionCommutator
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace MassComplexStructureEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem smul_add_add_sub_smul_add_sub_smul {V : Type} [AddCommGroup V] [Module ℝ V] (r : ℝ) (X a b c : V) :
    r • (X + (a + b + c)) - r • (X + a) - r • b = r • c := by
  simp only [smul_add]; abel
theorem smul_add_add_smul_smul_eq {V : Type} [AddCommGroup V] [Module ℝ V] (r s : ℝ) (X a b : V) :
    r • (X + a) + s • (r • b) = r • (X + (a + s • b)) := by
  rw [smul_comm s r]; simp only [smul_add]; abel

section
variable (D : CouplingPath) (t : ℝ)

set_option maxHeartbeats 800000 in
theorem representsMultiplication_sub_sub (T T₀ B : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hT : WeightedPuncturedPlane.RepresentsFirstOrderOperator T symbol (D.modelCoefficient t)) (hT₀ : WeightedPuncturedPlane.RepresentsFirstOrderOperator T₀ symbol (D.symmetricModelPart t))
    (hB : WeightedPuncturedPlane.RepresentsMultiplication B (fun z => slowWeight z • D.fiberDirectionPart t z)) : WeightedPuncturedPlane.RepresentsMultiplication (T - T₀ - B) (fun z => slowWeight z • D.remainderPart t z) := by
  intro u z hz
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.coe_sub, Submodule.coe_sub, Pi.sub_apply,
    Pi.sub_apply, hT u z hz, hT₀ u z hz, hB u z hz]
  simp only [firstOrderOperator, ModelDeformationComplex.CouplingPath.modelCoefficient, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  exact smul_add_add_sub_smul_add_sub_smul _ _ _ _ _

set_option maxHeartbeats 800000 in
theorem representsFirstOrderOperator_add_smul (T₀ B : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hT₀ : WeightedPuncturedPlane.RepresentsFirstOrderOperator T₀ symbol (D.symmetricModelPart t))
    (hB : WeightedPuncturedPlane.RepresentsMultiplication B (fun z => slowWeight z • D.fiberDirectionPart t z)) (s : ℝ) :
    WeightedPuncturedPlane.RepresentsFirstOrderOperator (T₀ + s • B) symbol (fun z => D.symmetricModelPart t z + s • D.fiberDirectionPart t z) := by
  intro u z hz
  rw [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, hT₀ u z hz, hB u z hz]
  simp only [firstOrderOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  exact smul_add_add_smul_smul_eq _ _ _ _ _
end

theorem actOnEquation_smul (w : ModelFibreAlgebra) (c : ℝ) (y : EquationSpace) : w.actOnEquation (c • y) = c • w.actOnEquation y := by
  rw [← FibreAlgebraLinearMaps.actOnEquationBilinear_apply, ← FibreAlgebraLinearMaps.actOnEquationBilinear_apply, map_smul]

section
variable [Fact SymbolComplexStructureProperties] [Fact MassTermProperties]

theorem apply_apply_eq_neg_of_fieldMassComplexStructure (inj : ∀ u v : rapidEquivariantSubmodule fieldNegationSymmetry, Set.EqOn u.1 v.1 originComplement → u = v) (J : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry)
    (hJ : WeightedPuncturedPlane.RepresentsMultiplication J (fun _ => fieldMassComplexStructure)) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : J (J u) = -u := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  refine inj _ _ fun z hz => ?_
  rw [hJ _ z hz, hJ u z hz, Submodule.coe_neg, Pi.neg_apply]
  simpa using DFunLike.congr_fun h9 (u.1 z)

theorem apply_apply_eq_neg_of_deformationMassComplexStructure (inj : ∀ u v : rapidEquivariantSubmodule deformationNegationSymmetry, Set.EqOn u.1 v.1 originComplement → u = v) (J : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry)
    (hJ : WeightedPuncturedPlane.RepresentsMultiplication J (fun _ => deformationMassComplexStructure)) (u : rapidEquivariantSubmodule deformationNegationSymmetry) : J (J u) = -u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  refine inj _ _ fun z hz => ?_
  rw [hJ _ z hz, hJ u z hz, Submodule.coe_neg, Pi.neg_apply]
  simpa using DFunLike.congr_fun h10 (u.1 z)

theorem symmetricModelOperator_comm_massComplexStructure (D : CouplingPath) (hD : D.IsAdmissible) (t : ℝ) (inj : ∀ u v : rapidEquivariantSubmodule deformationNegationSymmetry, Set.EqOn u.1 v.1 originComplement → u = v)
    (T₀ : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hT₀ : WeightedPuncturedPlane.RepresentsFirstOrderOperator T₀ symbol (D.symmetricModelPart t)) (J : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry)
    (hJ : WeightedPuncturedPlane.RepresentsMultiplication J (fun _ => fieldMassComplexStructure)) (J' : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hJ' : WeightedPuncturedPlane.RepresentsMultiplication J' (fun _ => deformationMassComplexStructure))
    (u : rapidEquivariantSubmodule fieldNegationSymmetry) : T₀ (J u) = J' (T₀ u) := by
  refine inj _ _ fun z hz => ?_
  rw [hT₀ _ z hz, hJ' _ z hz, hT₀ u z hz, firstOrderOperator_symmetricModelPart_massComplexStructure D hD t J hJ u hz, map_smul]

variable {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) (hM : D.IsConcreteRealization 𝒮)
include hM

theorem configAction_comm_fieldMassComplexStructure (inj : ∀ u v : rapidEquivariantSubmodule fieldNegationSymmetry, Set.EqOn u.1 v.1 originComplement → u = v) (J : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry)
    (hJ : WeightedPuncturedPlane.RepresentsMultiplication J (fun _ => fieldMassComplexStructure)) (g : D.FibreAlgebraSectionSpace) (hg : g ∈ 𝒮.gaugeGroup) (u : rapidEquivariantSubmodule fieldNegationSymmetry) :
    𝒮.configAction g (J u) = J (𝒮.configAction g u) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h22⟩ := (Fact.out : SymbolComplexStructureProperties)
  refine inj _ _ fun z hz => ?_
  obtain ⟨hu, he⟩ := ((hM.mem_gaugeGroup_iff g).1 hg).2 z hz
  rw [hM.configAction_apply g _ z hz, hJ u z hz, hJ _ z hz, hM.configAction_apply g u z hz, he]
  exact (h22 _ hu).1 (u.1 z)

set_option maxHeartbeats 800000 in
theorem splitAction_comm_deformationMassComplexStructure (inj : ∀ u v : rapidEquivariantSubmodule deformationNegationSymmetry, Set.EqOn u.1 v.1 originComplement → u = v)
    (qY : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (qM : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry) (jY : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry)
    (jM : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hqY : WeightedPuncturedPlane.RepresentsMultiplication qY (fun _ => deformationEquationProj)) (hqM : WeightedPuncturedPlane.RepresentsMultiplication qM (fun _ => deformationGaugeProj))
    (hjY : WeightedPuncturedPlane.RepresentsMultiplication jY (fun _ => deformationEquationIncl)) (hjM : WeightedPuncturedPlane.RepresentsMultiplication jM (fun _ => deformationGaugeIncl))
    (J' : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hJ' : WeightedPuncturedPlane.RepresentsMultiplication J' (fun _ => deformationMassComplexStructure)) (g : D.FibreAlgebraSectionSpace) (hg : g ∈ 𝒮.gaugeGroup) (w : rapidEquivariantSubmodule deformationNegationSymmetry) :
    (jY ∘ₗ 𝒮.equationAction g ∘ₗ qY + jM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ qM) (J' w) = J' ((jY ∘ₗ 𝒮.equationAction g ∘ₗ qY + jM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ qM) w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h22⟩ := (Fact.out : SymbolComplexStructureProperties)
  refine inj _ _ fun z hz => ?_
  obtain ⟨hu, he⟩ := ((hM.mem_gaugeGroup_iff g).1 hg).2 z hz
  have eY : ∀ x, (jY x).1 z = deformationEquationIncl (x.1 z) := fun x => hjY x z hz
  have eM : ∀ x, (jM x).1 z = deformationGaugeIncl (x.1 z) := fun x => hjM x z hz
  have fY : ∀ x, (qY x).1 z = deformationEquationProj (x.1 z) := fun x => hqY x z hz
  have fM : ∀ x, (qM x).1 z = deformationGaugeProj (x.1 z) := fun x => hqM x z hz
  have gY : ∀ x, (𝒮.equationAction g x).1 z = (fibreAlgebraFunction g z).actOnEquation (x.1 z) := fun x => hM.equationAction_apply g x z hz
  have gM : ∀ x, (𝒮.gaugeFixingAction g x).1 z = (fibreAlgebraFunction g z).adjointPart (x.1 z) := fun x => hM.sliceAction_apply g x z hz
  have eJ : ∀ x, (J' x).1 z = deformationMassComplexStructure (x.1 z) := fun x => hJ' x z hz
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add, Pi.add_apply, eY, eM, fY, fM, gY, gM,
    eJ, he]
  exact (h22 _ hu).2 (w.1 z)

set_option maxHeartbeats 1600000 in
theorem representsMultiplication_actionCommutator (t : ℝ) (qY : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (qM : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry) (jY : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry)
    (jM : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hqY : WeightedPuncturedPlane.RepresentsMultiplication qY (fun _ => deformationEquationProj)) (hqM : WeightedPuncturedPlane.RepresentsMultiplication qM (fun _ => deformationGaugeProj))
    (hjY : WeightedPuncturedPlane.RepresentsMultiplication jY (fun _ => deformationEquationIncl)) (hjM : WeightedPuncturedPlane.RepresentsMultiplication jM (fun _ => deformationGaugeIncl))
    (B : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry) (hB : WeightedPuncturedPlane.RepresentsMultiplication B (fun z => slowWeight z • D.fiberDirectionPart t z)) (g : D.FibreAlgebraSectionSpace) :
    WeightedPuncturedPlane.RepresentsMultiplication ((jY ∘ₗ 𝒮.equationAction g ∘ₗ qY + jM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ qM) ∘ₗ B - B ∘ₗ 𝒮.configAction g)
      (fun z => slowWeight z • actionCommutator (fibreAlgebraFunction g z) (D.fiberDirectionPart t z)) := by
  intro u z hz
  have eY : ∀ x, (jY x).1 z = deformationEquationIncl (x.1 z) := fun x => hjY x z hz
  have eM : ∀ x, (jM x).1 z = deformationGaugeIncl (x.1 z) := fun x => hjM x z hz
  have fY : ∀ x, (qY x).1 z = deformationEquationProj (x.1 z) := fun x => hqY x z hz
  have fM : ∀ x, (qM x).1 z = deformationGaugeProj (x.1 z) := fun x => hqM x z hz
  have gY : ∀ x, (𝒮.equationAction g x).1 z = (fibreAlgebraFunction g z).actOnEquation (x.1 z) := fun x => hM.equationAction_apply g x z hz
  have gM : ∀ x, (𝒮.gaugeFixingAction g x).1 z = (fibreAlgebraFunction g z).adjointPart (x.1 z) := fun x => hM.sliceAction_apply g x z hz
  have gX : ∀ x, (𝒮.configAction g x).1 z = (fibreAlgebraFunction g z).actOnConfig (x.1 z) := fun x => hM.configAction_apply g x z hz
  have eB : ∀ x, (B x).1 z = slowWeight z • D.fiberDirectionPart t z (x.1 z) := fun x => hB x z hz
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_sub, Submodule.coe_add,
    Pi.sub_apply, Pi.add_apply, eY, eM, fY, fM, gY, gM, gX, eB, ContinuousLinearMap.smul_apply, actionCommutator_apply,
    map_smul, actOnEquation_smul, smul_sub, smul_add]
end

end MassComplexStructureEquivariance
end MonopoleEquations
