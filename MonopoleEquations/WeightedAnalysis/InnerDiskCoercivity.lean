import MonopoleEquations.WeightedAnalysis.InnerDiskAdjointPerturbation
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

theorem coerciveOnInnerDisk [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CylinderModelCoercive] [Fact CoerciveGluingPerturbation] : CoerciveOnInnerDisk := by
  intro W _ _ _ W' _ _ _ σ J Λ σ' γ γs B Bs hT hadj h00 h00' hγ1 hσJ hγσ hB hBs hBBs hclose
  have hW : ScaleFunctionsProperties := Fact.out
  have hTC : ScaledDerivBoundedCalculus := Fact.out
  have hC : CylinderModelCoercive := Fact.out
  have hO : CoerciveGluingPerturbation := Fact.out
  have hs1 := InnerDiskCoercivity.adjoint_one_eq_comp_adjoint_zero hT.isAdjointPair_neg γ γs hadj hγ1
  refine ⟨InnerDiskCoercivity.isOrthonormalAnticommuting_of_eq_neg_comp hT.isAdjointPair_neg hT.comp_self_eq_neg_one γ (γs 0) (hadj 0) h00 hγ1,
    InnerDiskCoercivity.isOrthonormalAnticommuting_neg_adjoint hT.isAdjointPair_neg hT.comp_self_eq_neg_one (γ 0) γs (hadj 0) h00' hs1, ?_, ?_⟩
  · have hm := InnerDiskCoercivity.isCoerciveOn_innerDisk_rotatedModel hW hC σ J Λ γ (γs 0) hT (hadj 0) h00 hγ1
    refine (hO W W' σ γ _ (InnerDiskCoercivity.isScaledDerivBounded_comp_angularRotation_comp hW hTC (γ 0) J Λ)).2 innerDisk B hB ?_ hm
    intro ε hε
    obtain ⟨R, hR⟩ := hclose ε hε
    exact ⟨R, fun z hz hzT hRz => by rw [norm_sub_rev]; exact hR z hz hzT hRz⟩
  · have hσγ := InnerDiskCoercivity.apply_inverse_eq_neg_inverse_apply hγσ h00 h00'
    have hm := InnerDiskCoercivity.isCoerciveOn_innerDisk_adjointZeroOrderModel hW hC σ J Λ σ' γ γs hT (hadj 0) h00' hs1
      (InnerDiskCoercivity.rotatedSection_mem_rapidEquivariantSubmodule hW hTC (γs 0) hσJ hσγ)
    exact (hO W' W σ' (fun i => -γs i) _ (InnerDiskCoercivity.isScaledDerivBounded_adjointZeroOrderModel hW hTC J Λ γs)).2 innerDisk _
      (InnerDiskCoercivity.isScaledDerivBounded_adjointZerothOrderTerm hW hTC γs Bs hBs)
      (InnerDiskCoercivity.norm_adjointZeroOrderModel_sub_le_of_close hW hTC hT.isAdjointPair_neg hT.isAdjointPair_self γ γs (hadj 0) B Bs hBBs hclose) hm

instance instFactCoerciveOnInnerDisk
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact CylinderModelCoercive] [Fact CoerciveGluingPerturbation] : Fact CoerciveOnInnerDisk := ⟨coerciveOnInnerDisk⟩

end MonopoleEquations
