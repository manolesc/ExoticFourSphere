import MonopoleEquations.WeightedAnalysis.SymbolAdjointIdentities
open scoped Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open SymbolAdjointIdentities WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

set_option maxHeartbeats 800000 in
theorem symmetricModelIndexZero_holds [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact SymbolComplexStructureProperties]
    [Fact MassTermProperties] [Fact FieldComponentProperties] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] [Fact IndexHomotopyAndSymmetry] : SymmetricModelIndexZero := by
  intro D hD sX sW hX hW s T₀ hT
  have hS : SymbolComplexStructureProperties := Fact.out
  have hA : FieldComponentProperties := Fact.out
  have hOp : StandardScaleOperatorBounds := Fact.out
  have hTC : ScaledDerivBoundedCalculus := Fact.out
  have hOXW := hOp FieldSpace fieldNegationSymmetry sX hX DeformationTarget deformationNegationSymmetry sW hW
  have hOWX := hOp DeformationTarget deformationNegationSymmetry sW hW FieldSpace fieldNegationSymmetry sX hX
  have tK : IsScaledDerivBounded 0 (fun _ : ℂ => quaternionicSymbolAdjoint) := (hTC (DeformationTarget →L[ℝ] FieldSpace) ℝ ℝ).1 quaternionicSymbolAdjoint
  have tK' : IsScaledDerivBounded 0 (fun _ : ℂ => ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint) :=
    (hTC (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).1 (ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint)
  have h16 : quaternionicSymbolAdjoint ∘L deformationNegationSymmetry = fieldNegationSymmetry ∘L quaternionicSymbolAdjoint := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have eK' : ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint ∘L fieldNegationSymmetry
      = deformationNegationSymmetry ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint := by
    ext x
    have := DFunLike.congr_fun h16 (ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint x)
    simp only [ContinuousLinearMap.comp_apply, quaternionicSymbolAdjoint_adjoint_apply_self hS] at this ⊢
    rw [← this, adjoint_quaternionicSymbolAdjoint_apply_self hS]
  obtain ⟨K, hK⟩ := hOWX.2.2.1 0 (fun _ => quaternionicSymbolAdjoint) tK (fun _ _ => h16)
  obtain ⟨K', hK'⟩ := hOXW.2.2.1 0 (fun _ => ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint) tK'
    (fun _ _ => eK')
  have injK : Function.Injective K := by
    refine (injective_iff_map_eq_zero K).2 fun v hv => hOWX.1 v 0 fun z hz => ?_
    have := hK v z hz
    rw [hv] at this
    have h2 := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint) this
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, adjoint_quaternionicSymbolAdjoint_apply_self hS] at h2
    simpa using h2.symm
  have injK' : Function.Injective K' := by
    refine (injective_iff_map_eq_zero K').2 fun v hv => hOXW.1 v 0 fun z hz => ?_
    have := hK' v z hz
    rw [hv] at this
    have h2 := congrArg quaternionicSymbolAdjoint this
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, quaternionicSymbolAdjoint_adjoint_apply_self hS] at h2
    simpa using h2.symm
  have KK' : ∀ u, K (K' u) = u := fun u => hOXW.1 _ _ fun z hz => by
    rw [hK _ z hz]
    dsimp only
    rw [hK' u z hz]
    exact quaternionicSymbolAdjoint_adjoint_apply_self hS _
  have hPs : WeightedPuncturedPlane.RepresentsFirstOrderOperator (K ∘ₗ T₀ ∘ₗ K) (fun i => -symbolAdjoint i)
      (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z)) := by
    intro v z hz
    have hv : DifferentiableAt ℝ v.1 z :=
      ((v.2.1 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
    have hd : fderiv ℝ (K v).1 z = quaternionicSymbolAdjoint ∘L fderiv ℝ v.1 z := by
      have heq : (K v).1 =ᶠ[𝓝 z] fun w => quaternionicSymbolAdjoint (v.1 w) := by
        filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw using hK v w hw
      rw [heq.fderiv_eq]
      exact fderiv_continuousLinearMap_comp quaternionicSymbolAdjoint v.1 z hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rw [hK _ z hz]
    dsimp only
    rw [hT (K v) z hz]
    simp only [firstOrderOperator, hd, hK v z hz, ContinuousLinearMap.comp_apply, map_smul, map_add, map_sum, quaternionicSymbolAdjoint_conj_symbol_eq_neg_symbolAdjoint hS,
      quaternionicSymbolAdjoint_conj_symmetricModelPart hS hA (Fact.out : MassTermProperties) (Fact.out : ScaleFunctionsProperties) (Fact.out : WeightProperties) D hD s hz,
      ContinuousLinearMap.neg_apply]
  have hMT : CoefficientsScaledBoundedEquivariant := Fact.out
  have tB : IsScaledDerivBounded 0 (D.symmetricModelPart s) :=
    ((hTC (FieldSpace →L[ℝ] DeformationTarget) ℝ ℝ).2.2.2.2.2.2.2.2.2.2.2.1 0 D.symmetricModelPart (hMT D hD).1).1 s
  have tBs : IsScaledDerivBounded 0 (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z)) :=
    (hTC (FieldSpace →L[ℝ] DeformationTarget) (DeformationTarget →L[ℝ] FieldSpace) ℝ).2.2.2.2.1 adjointCLM 0 (D.symmetricModelPart s) tB
  have hgg : ∀ i, IsAdjointPair (symbol i) (symbolAdjoint i) := hS.1
  have hBB : ∀ z ∈ originComplement, IsAdjointPair (D.symmetricModelPart s z) (ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z)) :=
    fun z _ v w => (ContinuousLinearMap.adjoint_inner_right _ v w).symm
  have h8 := hOXW.2.2.2.2.2.2.2 T₀ (K ∘ₗ T₀ ∘ₗ K) symbol symbolAdjoint (D.symmetricModelPart s)
    (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z)) tB tBs hgg hBB hT hPs
  have hMC : HomotopyCoercivity := Fact.out
  obtain ⟨cl1, cl2, hco, -⟩ := hMC D hD s
  obtain ⟨c1, c2⟩ := hco 0 0 (IsScaledDerivBounded.zero (-1))
  have hf : (fun z => D.symmetricModelPart s z + (0 : ℝ) • D.fiberDirectionPart s z + (0 : ℂ → FieldSpace →L[ℝ] DeformationTarget) z) = D.symmetricModelPart s := by
    funext z; simp
  have hf2 : (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ)
      (D.symmetricModelPart s z + (0 : ℝ) • D.fiberDirectionPart s z + (0 : ℂ → FieldSpace →L[ℝ] DeformationTarget) z)) =
      fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z) := by
    funext z; simp
  rw [hf] at c1
  rw [hf2] at c2
  have hE : StandardScaleElliptic := Fact.out
  obtain ⟨gX, hEX⟩ := hE FieldSpace fieldNegationSymmetry sX hX DeformationTarget deformationNegationSymmetry sW hW
  have gW := (hE DeformationTarget deformationNegationSymmetry sW hW FieldSpace fieldNegationSymmetry sX hX).1
  have hEll := (hEX T₀ symbol (D.symmetricModelPart s) hT tB cl1 c1).2.2 (K ∘ₗ T₀ ∘ₗ K) (fun i => -symbolAdjoint i)
    (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z)) hPs h8.1 cl2 c2 h8.2
  have hI : IndexHomotopyAndSymmetry := Fact.out
  refine (hI (rapidEquivariantSubmodule fieldNegationSymmetry) sX (rapidEquivariantSubmodule deformationNegationSymmetry) sW gX gW).2 T₀ K' (K ∘ₗ T₀ ∘ₗ K) K hEll.1 injK injK' ?_ ?_
  · intro v hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv
    exact (injective_iff_map_eq_zero K).1 injK _ hv
  · intro u hu
    rw [LinearMap.comp_apply, LinearMap.comp_apply, KK', hu, map_zero]

instance instFactSymmetricOperatorIndex
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity] [Fact SymbolComplexStructureProperties]
    [Fact MassTermProperties] [Fact FieldComponentProperties] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] [Fact IndexHomotopyAndSymmetry] : Fact SymmetricModelIndexZero :=
  ⟨symmetricModelIndexZero_holds⟩

end MonopoleEquations
