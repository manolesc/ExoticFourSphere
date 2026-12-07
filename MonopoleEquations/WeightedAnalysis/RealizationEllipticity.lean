import MonopoleEquations.WeightedAnalysis.NegationSymmetryAdjointCoefficients
import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace NegationSymmetryEllipticity
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

set_option maxHeartbeats 1600000 in
theorem ellipticAt_of_isConcreteRealization [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact SymbolComplexStructureProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem)
    (h𝒮 : D.IsConcreteRealization 𝒮) (t : ℝ) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : 𝒮.IsEllipticAt t u := by
  obtain ⟨sW, hsW⟩ := (Fact.out : ExistsStandardScale) DeformationTarget deformationNegationSymmetry
  obtain ⟨qY, qM, jY, jM, -, -, -, -, hgood, hsplit, hK⟩ := (Fact.out : DeformationTargetSplitting) D hD 𝒮 h𝒮 sW hsW
  obtain ⟨K, hKr, hKe, hrep, -, -⟩ := hK t u
  have hsX : IsStandardScale 𝒮.configScale := h𝒮.configScale_isStandard
  obtain ⟨-, -, hBk, hB, -, -, -, -, -, hsym⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  set Bt : ℂ → FieldSpace →L[ℝ] DeformationTarget := fun z => D.modelCoefficient t z + K z with hBt
  have tB : IsScaledDerivBounded 0 Bt := (isScaledDerivBounded_of_family hB t).add (hKr 0)
  have eB : ∀ z ∈ originComplement, Bt z ∘L fieldNegationSymmetry = deformationNegationSymmetry ∘L Bt (-z) := fun z hz => by
    obtain ⟨e1, e2, e3, -⟩ := hsym t z hz
    simp only [hBt, CouplingPath.modelCoefficient, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, e1, e2, e3, hKe z hz]
  obtain ⟨hcl, hcl', hco, -⟩ := (Fact.out : HomotopyCoercivity) D hD t
  have hKk : IsScaledDerivBounded (-1) (fun z => D.remainderPart t z + K z) := (isScaledDerivBounded_of_family hBk t).add (hKr (-1))
  obtain ⟨c1, c2⟩ := hco 1 _ hKk
  have hfz : ∀ z, D.symmetricModelPart t z + (1 : ℝ) • D.fiberDirectionPart t z + (D.remainderPart t z + K z) = Bt z := fun z => by
    simp [hBt, CouplingPath.modelCoefficient, add_assoc]
  simp only [hfz] at c1 c2
  have tBs : IsScaledDerivBounded 0 (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z)) := isScaledDerivBounded_adjoint tB
  have eBs : ∀ z ∈ originComplement, ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z) ∘L deformationNegationSymmetry
      = fieldNegationSymmetry ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt (-z)) :=
    fun z hz => adjoint_comp_eq_comp_adjoint_neg isAdjointPair_fieldNegationSymmetry isAdjointPair_targetNegationSymmetry Bt eB hz
  obtain ⟨hadj, -, -, -, -, hgs, -⟩ := (Fact.out : SymbolComplexStructureProperties)
  have eA : ∀ z ∈ originComplement, adjointZerothOrderTerm symbolAdjoint (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z)) z ∘L deformationNegationSymmetry
      = fieldNegationSymmetry ∘L adjointZerothOrderTerm symbolAdjoint (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z)) (-z) :=
    fun z hz => adjointZerothOrderTerm_comp_eq_comp_neg symbolAdjoint _ (fun i => (hgs i).2) eBs hz
  have tA : IsScaledDerivBounded 0 (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z)) :=
    isScaledDerivBounded_adjointZerothOrderTerm symbolAdjoint _ tBs
  have hOpW := (Fact.out : StandardScaleOperatorBounds) DeformationTarget deformationNegationSymmetry sW hsW FieldSpace fieldNegationSymmetry 𝒮.configScale hsX
  obtain ⟨Ps, hPs⟩ := hOpW.2.2.2.1 (fun i => -symbolAdjoint i)
    (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z)) tA
    (fun i => by
      ext v
      have := congrArg (· v) (hgs i).2
      simp at this ⊢
      simp [this]) eA
  have hOpX := (Fact.out : StandardScaleOperatorBounds) FieldSpace fieldNegationSymmetry 𝒮.configScale hsX DeformationTarget deformationNegationSymmetry sW hsW
  set T : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry := jY ∘ₗ 𝒮.equationDeriv t u + jM ∘ₗ 𝒮.gaugeFixing t u with hT
  have hBa : ∀ z ∈ originComplement, IsAdjointPair (Bt z) (ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z)) := fun z _ v w =>
    (ContinuousLinearMap.adjoint_inner_right (Bt z) v w).symm
  have hadjT : ∀ v w, sW.innerForm 0 (T v) w = 𝒮.configScale.innerForm 0 v (Ps w) :=
    (hOpX.2.2.2.2.2.2.2 T Ps symbol symbolAdjoint Bt (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (Bt z))
      tB tBs hadj hBa hrep hPs).2
  have hEll : InnerProductScale.IsElliptic 𝒮.configScale sW T Ps ∧ InnerProductScale.HasEllipticRegularity 𝒮.configScale sW 1 T :=
    (((Fact.out : StandardScaleElliptic) FieldSpace fieldNegationSymmetry 𝒮.configScale hsX DeformationTarget deformationNegationSymmetry sW hsW).2 T symbol Bt hrep tB hcl c1).2.2
      Ps (fun i => -symbolAdjoint i) _ hPs tA hcl' c2 hadjT
  refine ⟨rapidEquivariantSubmodule deformationNegationSymmetry, inferInstance, inferInstance, sW, qY, qM, jY, jM, T, Ps, hgood, hsplit, hEll.1, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    rw [hT, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add,
      hsplit.proj_left_incl_left, hsplit.proj_left_incl_right, add_zero]
  · refine LinearMap.ext fun v => ?_
    rw [hT, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add,
      hsplit.proj_right_incl_left, hsplit.proj_right_incl_right, zero_add]

end NegationSymmetryEllipticity

theorem realizationElliptic_holds [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact SymbolComplexStructureProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] : IsEllipticEverywhere :=
  fun D hD 𝒮 h𝒮 t u => NegationSymmetryEllipticity.ellipticAt_of_isConcreteRealization D hD 𝒮 h𝒮 t u

instance instFactModelOperatorElliptic
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact DeformationTargetSplitting] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact SymbolComplexStructureProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] : Fact IsEllipticEverywhere := ⟨realizationElliptic_holds⟩

end MonopoleEquations
