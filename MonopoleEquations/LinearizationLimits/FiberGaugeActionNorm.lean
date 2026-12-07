import MonopoleEquations.LinearizationLimits.DeformationOperatorInfinitesimalAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAlgebra
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def sourceFiberGaugeAction (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (P.groupAction g ∘L orthogonalSumFst _ _) (orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction g ∘L orthogonalSumFst _ _) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) ∘L orthogonalSumSnd _ _) ∘L orthogonalSumSnd _ _)

def targetFiberGaugeAction (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (P.groupAction g ∘L orthogonalSumFst _ _) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) ∘L orthogonalSumSnd _ _)

theorem sourceFiberGaugeAction_apply (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) : sourceFiberGaugeAction P g u = P.positiveGaugeAction g u := rfl
theorem targetFiberGaugeAction_apply (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) (u : DeformationTargetFiber r s V) : targetFiberGaugeAction P g u = P.negativeGaugeAction g u := rfl

theorem sourceFiberGaugeAction_one (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) : sourceFiberGaugeAction P 1 = 1 := by
  ext u : 1
  apply WithLp.ofLp_injective
  simp [sourceFiberGaugeAction, hP.groupAction_one, adjointAction_one, selfDualTensorMap_one_apply, orthogonalSumProd]
  rfl

theorem targetFiberGaugeAction_one (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) : targetFiberGaugeAction P 1 = 1 := by
  ext u : 1
  apply WithLp.ofLp_injective
  have : pullbackTensorMap 1 (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) u.snd = u.snd := by
    ext j; rw [cotangentTensorMap_one_apply]; rfl
  simp [targetFiberGaugeAction, hP.groupAction_one, adjointAction_one, orthogonalSumProd, this]
  rfl

theorem contDiff_sourceFiberGaugeAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) [FiniteDimensional ℝ V] : ContDiff ℝ ∞ (sourceFiberGaugeAction P) := by
  rw [contDiff_clm_apply_iff]
  intro u
  have h1 : ContDiff ℝ ∞ fun g => P.groupAction g u.fst := hP.contDiff_groupAction.clm_apply contDiff_const
  have h2 : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => InfinitesimalGaugeAlgebra.adjointAction g u.snd.fst := contDiff_adjointAction.clm_apply contDiff_const
  have h3 : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.snd.snd := by
    simp_rw [selfDualTensorMap_one_apply]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => InfinitesimalGaugeAlgebra r s)).symm.contDiff.comp
      (contDiff_pi.2 fun a => contDiff_adjointAction.clm_apply contDiff_const)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V _).symm.contDiff.comp
    (h1.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))).symm.contDiff.comp
      (h2.prodMk h3)))

theorem contDiff_targetFiberGaugeAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) [FiniteDimensional ℝ V] : ContDiff ℝ ∞ (targetFiberGaugeAction P) := by
  rw [contDiff_clm_apply_iff]
  intro u
  have h1 : ContDiff ℝ ∞ fun g => P.groupAction g u.fst := hP.contDiff_groupAction.clm_apply contDiff_const
  have h3 : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.snd := by
    have : (fun g : GaugeAmbientAlgebra r s => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.snd) =
        fun g => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.adjointAction g (u.snd j) := by
      funext g; ext j; rw [cotangentTensorMap_one_apply]
    rw [this]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s)).symm.contDiff.comp
      (contDiff_pi.2 fun a => contDiff_adjointAction.clm_apply contDiff_const)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V _).symm.contDiff.comp (h1.prodMk h3)

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩ <;> simp [Prod.ext_iff, Unitary.star_mul_self_of_mem hg, Unitary.mul_star_self_of_mem hg]

theorem norm_groupAction_of_mem_unitary (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul,
    Unitary.star_mul_self_of_mem hg, hP.groupAction_one, ContinuousLinearMap.one_apply]

theorem norm_selfDualTensorMap_one {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (hκ : ∀ v, ‖κ v‖ = ‖v‖) (y : SelfDualTensor W) :
    ‖selfDualTensorMap 1 κ y‖ = ‖y‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp [selfDualTensorMap_one_apply_apply, hκ]

theorem norm_cotangentTensorMap_one {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (hκ : ∀ v, ‖κ v‖ = ‖v‖) (y : CotangentTensor W) :
    ‖pullbackTensorMap 1 κ y‖ = ‖y‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp [cotangentTensorMap_one_apply, hκ]

theorem norm_adjointAction_of_mem_unitary (hE : FieldEquationTransitionCovariance) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.adjointAction g ξ‖ = ‖ξ‖ :=
  (hE.norm_action_of_mem_unitary hP (mk_one_one_mem_unitary hg)).2.2.1 ξ

theorem norm_positiveGaugeAction (hE : FieldEquationTransitionCovariance) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u : DeformationDomainFiber r s V) : ‖P.positiveGaugeAction g u‖ = ‖u‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2 u, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 u.snd]
  simp [QuaternionicRepresentation.positiveGaugeAction, orthogonalSumMk, norm_groupAction_of_mem_unitary P hP hg, norm_adjointAction_of_mem_unitary hE P hP hg, norm_selfDualTensorMap_one _ (norm_adjointAction_of_mem_unitary hE P hP hg)]

theorem norm_negativeGaugeAction (hE : FieldEquationTransitionCovariance) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u : DeformationTargetFiber r s V) : ‖P.negativeGaugeAction g u‖ = ‖u‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2 u]
  rw [← targetFiberGaugeAction_apply]
  simp [targetFiberGaugeAction, orthogonalSumProd, norm_groupAction_of_mem_unitary P hP hg, norm_cotangentTensorMap_one _ (norm_adjointAction_of_mem_unitary hE P hP hg)]

theorem positiveGaugeAction_mul (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g h : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    P.positiveGaugeAction (g * h) u = P.positiveGaugeAction g (P.positiveGaugeAction h u) := by
  apply WithLp.ofLp_injective
  simp [QuaternionicRepresentation.positiveGaugeAction, orthogonalSumMk, hP.groupAction_mul, adjointAction_mul, continuousLinearMap_mul_apply, selfDualTensorMap_one_apply]

theorem negativeGaugeAction_mul (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (g h : GaugeAmbientAlgebra r s) (u : DeformationTargetFiber r s V) :
    P.negativeGaugeAction (g * h) u = P.negativeGaugeAction g (P.negativeGaugeAction h u) := by
  rw [← targetFiberGaugeAction_apply, ← targetFiberGaugeAction_apply, ← targetFiberGaugeAction_apply]
  apply WithLp.ofLp_injective
  have : pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g * h)) u.snd = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction h) u.snd) := by
    ext j; rw [cotangentTensorMap_one_apply, cotangentTensorMap_one_apply, cotangentTensorMap_one_apply, adjointAction_mul, continuousLinearMap_mul_apply]
  simp [targetFiberGaugeAction, orthogonalSumProd, hP.groupAction_mul, this]

end DeformationOperatorAlgebra
end MonopoleEquations
