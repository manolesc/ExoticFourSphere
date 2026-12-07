import MonopoleEquations.WeightedAnalysis.SymmetricModelOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace MassComplexStructureEquivariance
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def actOnDeformationTarget : ModelFibreAlgebra →L[ℝ] DeformationTarget →L[ℝ] DeformationTarget :=
  (ContinuousLinearMap.compL ℝ DeformationTarget EquationSpace DeformationTarget deformationEquationIncl) ∘L ((ContinuousLinearMap.compL ℝ DeformationTarget EquationSpace EquationSpace).flip deformationEquationProj) ∘L
      FibreAlgebraLinearMaps.actOnEquationBilinear +
    (ContinuousLinearMap.compL ℝ DeformationTarget GaugeAlgebra DeformationTarget deformationGaugeIncl) ∘L ((ContinuousLinearMap.compL ℝ DeformationTarget GaugeAlgebra GaugeAlgebra).flip deformationGaugeProj) ∘L
      FibreAlgebraLinearMaps.adjointEnd

def actionCommutator : ModelFibreAlgebra →L[ℝ] (FieldSpace →L[ℝ] DeformationTarget) →L[ℝ] (FieldSpace →L[ℝ] DeformationTarget) :=
  (ContinuousLinearMap.compL ℝ FieldSpace DeformationTarget DeformationTarget) ∘L actOnDeformationTarget - (ContinuousLinearMap.compL ℝ FieldSpace FieldSpace DeformationTarget).flip ∘L FibreAlgebraLinearMaps.actOnConfigBilinear

theorem actionCommutator_apply (w : ModelFibreAlgebra) (B : FieldSpace →L[ℝ] DeformationTarget) (v : FieldSpace) :
    actionCommutator w B v = deformationEquationIncl (w.actOnEquation (deformationEquationProj (B v))) + deformationGaugeIncl (w.adjointPart (deformationGaugeProj (B v))) - B (w.actOnConfig v) := rfl

theorem fibreOne_ad : fibreOne.adjointPart = 1 := FibreAlgebraLinearMaps.adjointPart_mk _ _ _ _
theorem fibreOne_p : fibreOne.positivePart = 1 := FibreAlgebraLinearMaps.positivePart_mk _ _ _ _
theorem fibreOne_m : fibreOne.negativePart = 1 := FibreAlgebraLinearMaps.negativePart_mk _ _ _ _

theorem fibreOne_actOnField [Fact FieldComponentProperties] (u : FieldSpace) : fibreOne.actOnConfig u = u := by
  obtain ⟨h1, h2, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX, -⟩ :=
    (Fact.out : FieldComponentProperties)
  rw [hX, fibreOne_ad, fibreOne_p]
  simpa using h2 u

theorem fibreOne_actOnEquation [Fact FieldComponentProperties] (y : EquationSpace) : fibreOne.actOnEquation y = y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hY, -⟩ :=
    (Fact.out : FieldComponentProperties)
  refine orthogonalSum_ext (PiLp.ext fun k => ?_) ?_
  · rw [(hY fibreOne y).1, fibreOne_ad]; rfl
  · rw [(hY fibreOne y).2, fibreOne_m]; rfl

theorem actionCommutator_fibreOne [Fact FieldComponentProperties] : actionCommutator fibreOne = 0 := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : FieldComponentProperties)
  ext B v
  rw [actionCommutator_apply, fibreOne_actOnEquation, fibreOne_ad, fibreOne_actOnField]
  have := DFunLike.congr_fun h8 (B v)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at this
  simp [this]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem mem_rapidEquivariantSubmodule_of_isRapidlyDecaying {σ : W →L[ℝ] W} {f : ℂ → W} (h1 : IsRapidlyDecaying f) (h2 : f 0 = 0) (h3 : ∀ z, f z = σ (f (-z))) :
    f ∈ rapidEquivariantSubmodule σ := ⟨h1, h2, h3⟩

def slowWeightRpowSmul [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (q : ℝ) (γ : rapidEquivariantSubmodule σ) : rapidEquivariantSubmodule σ :=
  ⟨fun z => slowWeight z ^ q • γ.1 z, mem_rapidEquivariantSubmodule_of_isRapidlyDecaying (fun p => by
      have := isScaledDerivBounded_rpow_smul (isRapidlyDecaying_of_mem_rapidEquivariantSubmodule γ (p - q)) q
      rwa [show q + (p - q) = p by ring] at this)
    (by simp [rapidEquivariantSubmodule_apply_zero γ])
    (fun z => by rw [map_smul, slowWeight_neg, ← rapidEquivariantSubmodule_apply_eq_neg γ z])⟩
theorem slowWeightRpowSmul_apply [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (q : ℝ) (γ : rapidEquivariantSubmodule σ) (z : ℂ) :
    (slowWeightRpowSmul q γ).1 z = slowWeight z ^ q • γ.1 z := rfl
end

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact TipParallelSectionProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact FieldComponentProperties]

theorem isRapidlyDecaying_connectionWeight_smul (D : CouplingPath) (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) : IsRapidlyDecaying (fun z => connectionWeight z • g.2.1 z) := by
  intro p
  let g' : D.FibreAlgebraSectionSpace := (0, slowWeightRpowSmul (-p) g.2)
  have h := ((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g'
  have e : ∀ z, fibreAlgebraFunction g' z = connectionWeight z • (slowWeight z ^ (-p) • g.2.1 z) := by
    intro z
    simp [fibreAlgebraFunction, scalarPart, limitValue, g', slowWeightRpowSmul_apply, ModelDeformationComplex.CouplingPath.fibreAlgebraAngularTransport]
  have := isScaledDerivBounded_rpow_smul h.1 p
  rw [add_zero] at this
  refine isScaledDerivBounded_of_eqOn_puncturedPlane this fun z _ => ?_
  have hr := slowWeight_pos z
  have hp : slowWeight z ^ p * slowWeight z ^ (-p) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  rw [e, smul_smul, smul_smul]
  congr 1
  calc slowWeight z ^ p * connectionWeight z * slowWeight z ^ (-p) = connectionWeight z * (slowWeight z ^ p * slowWeight z ^ (-p)) := by ring
    _ = connectionWeight z := by rw [hp, mul_one]

theorem bilinear_apply_add_of_apply_eq_zero {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] (L : A →L[ℝ] B →L[ℝ] C) {e : A} (he : L e = 0)
    (c a b : ℝ) (p γ : A) (X : B) : L (c • e + a • p + b • γ) X = L p (a • X) + L (b • γ) X := by
  rw [map_add, map_add, map_smul, he, smul_zero, zero_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, (L p).map_smul]
theorem fibreAlgebraFunction_eq {D : CouplingPath} (g : D.FibreAlgebraSectionSpace) (z : ℂ) : fibreAlgebraFunction g z = scalarPart g • fibreOne + diskCutoff z • D.fibreAlgebraAngularTransport (limitValue g) z + connectionWeight z • g.2.1 z :=
  rfl
theorem actionCommutator_smul_fibreOne_add [Fact FieldComponentProperties] (c a b : ℝ) (p γ : ModelFibreAlgebra) (B : FieldSpace →L[ℝ] DeformationTarget) :
    actionCommutator (c • fibreOne + a • p + b • γ) B = actionCommutator p (a • B) + actionCommutator (b • γ) B := bilinear_apply_add_of_apply_eq_zero actionCommutator actionCommutator_fibreOne c a b p γ B

set_option maxHeartbeats 1600000 in
theorem isScaledDerivBounded_slowWeight_smul_actionCommutator (D : CouplingPath) (hD : D.IsAdmissible) (t : ℝ) (g : D.FibreAlgebraSectionSpace) :
    IsScaledDerivBounded 0 (fun z => slowWeight z • actionCommutator (fibreAlgebraFunction g z) (D.fiberDirectionPart t z)) := by
  obtain ⟨-, hTp, -, -, -, hRp, -⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  obtain ⟨-, h2, -⟩ := (Fact.out : TipParallelSectionProperties) D hD
  have hw : limitValue g ∈ D.fibreAlgebraLimitSubspace := (g.1.snd).property
  have tpar : IsScaledDerivBounded 0 (D.fibreAlgebraAngularTransport (limitValue g)) := (h2 _ hw).2.2.2.2.1
  have t2 := isScaledDerivBounded_bilinear_apply actionCommutator tpar (hRp t (-1))
  have t3 := isScaledDerivBounded_bilinear_apply actionCommutator (isRapidlyDecaying_connectionWeight_smul D hD g (-1)) (isScaledDerivBounded_of_family hTp t)
  rw [zero_add] at t2
  rw [add_zero] at t3
  have t23 := isScaledDerivBounded_slowWeight_smul (t2.add t3)
  rw [show (-1 : ℝ) + 1 = 0 by norm_num] at t23
  refine isScaledDerivBounded_of_eqOn_puncturedPlane t23 fun z _ => ?_
  have e1 : actionCommutator (fibreAlgebraFunction g z) (D.fiberDirectionPart t z) =
      actionCommutator (D.fibreAlgebraAngularTransport (limitValue g) z) (diskCutoff z • D.fiberDirectionPart t z) + actionCommutator (connectionWeight z • g.2.1 z) (D.fiberDirectionPart t z) :=
    (congrArg (fun w => actionCommutator w (D.fiberDirectionPart t z)) (fibreAlgebraFunction_eq g z)).trans
      (actionCommutator_smul_fibreOne_add (scalarPart g) (diskCutoff z) (connectionWeight z) (D.fibreAlgebraAngularTransport (limitValue g) z) (g.2.1 z) (D.fiberDirectionPart t z))
  exact congrArg (fun X => slowWeight z • X) e1.symm
end

end MassComplexStructureEquivariance
end MonopoleEquations
