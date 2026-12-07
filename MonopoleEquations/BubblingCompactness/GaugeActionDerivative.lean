import MonopoleEquations.BubblingCompactness.InfinitesimalGaugeActionCommutation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ConnectionSpinGaugeSplitting
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem positiveGaugeAction_mul (h : P.IsQuaternionicUnitary) (g k : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) :
    P.positiveGaugeAction (g * k) u = P.positiveGaugeAction g (P.positiveGaugeAction k u) := by
  refine orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · change P.groupAction (g * k) (WithLp.fst u) = P.groupAction g (P.groupAction k (WithLp.fst u))
    rw [h.groupAction_mul]; rfl
  · change InfinitesimalGaugeAlgebra.adjointAction (g * k) (WithLp.fst (WithLp.snd u)) = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction k (WithLp.fst (WithLp.snd u)))
    rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
  · refine piLp_ext fun a => ?_
    change selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g * k)) (WithLp.snd (WithLp.snd u)) a =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction k) (WithLp.snd (WithLp.snd u))) a
    rw [selfDualTensorMap_one_apply, selfDualTensorMap_one_apply, selfDualTensorMap_one_apply, InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl

theorem selfDualTensorMap_one_add {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ κ' : W →L[ℝ] W) :
    selfDualTensorMap 1 (κ + κ') = selfDualTensorMap 1 κ + selfDualTensorMap 1 κ' := by
  refine ContinuousLinearMap.ext fun w => piLp_ext fun a => ?_
  rw [ContinuousLinearMap.add_apply]
  change _ = selfDualTensorMap 1 κ w a + selfDualTensorMap 1 κ' w a
  simp [selfDualTensorMap_one_apply]

theorem selfDualTensorMap_one_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : ℝ) (κ : W →L[ℝ] W) :
    selfDualTensorMap 1 (c • κ) = c • selfDualTensorMap 1 κ := by
  refine ContinuousLinearMap.ext fun w => piLp_ext fun a => ?_
  rw [ContinuousLinearMap.smul_apply]
  change _ = c • selfDualTensorMap 1 κ w a
  simp [selfDualTensorMap_one_apply]

def gaugeActionLinearMap (P : QuaternionicRepresentation r s V) :
    ((V →L[ℝ] V) × (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) →ₗ[ℝ] (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) where
  toFun m := orthogonalSumProd (m.1 ∘L orthogonalSumFst _ _) (orthogonalSumProd (m.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap 1 m.2 ∘L orthogonalSumSnd _ _) ∘L orthogonalSumSnd _ _)
  map_add' m m' := by
    refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
    · simp
    · simp
    · simp [selfDualTensorMap_one_add]
  map_smul' c m := by
    refine ContinuousLinearMap.ext fun u => orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
    · simp
    · simp
    · simp [selfDualTensorMap_one_smul]

theorem gaugeActionLinearMap_apply_groupAction (g : GaugeAmbientAlgebra r s) (u : DeformationDomainFiber r s V) : gaugeActionLinearMap P (P.groupAction g, InfinitesimalGaugeAlgebra.adjointAction g) u = P.positiveGaugeAction g u := rfl

theorem fderiv_positiveGaugeAction_one_eq_infinitesimalAction [FiniteDimensional ℝ V] (h : P.IsQuaternionicUnitary) (Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (hG : ∀ g u, Gp g u = P.positiveGaugeAction g u) (ξ : InfinitesimalGaugeAlgebra r s) : fderiv ℝ Gp 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = P.infinitesimalActionDomain ξ := by
  let Φ := LinearMap.toContinuousLinearMap (gaugeActionLinearMap P)
  have hF : Gp = fun g => Φ (P.groupAction g, InfinitesimalGaugeAlgebra.adjointAction g) :=
    funext fun g => ContinuousLinearMap.ext fun u => (hG g u).trans (gaugeActionLinearMap_apply_groupAction g u).symm
  have hd : HasFDerivAt (fun g => Φ (P.groupAction g, InfinitesimalGaugeAlgebra.adjointAction g))
      (Φ.comp ((fderiv ℝ P.groupAction 1).prod (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction 1))) (1 : GaugeAmbientAlgebra r s) :=
    Φ.hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) ((QuaternionicActionDerivative.hasFDerivAt_groupAction h 1).prodMk
      (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) 1).hasFDerivAt)
  rw [hF, hd.fderiv]
  have hA : fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = InfinitesimalGaugeAlgebra.bracket ξ := by
    have := InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul (1 : GaugeAmbientAlgebra r s) ξ
    simpa only [mul_one, InfinitesimalGaugeAlgebra.adjointAction_one] using this
  change gaugeActionLinearMap P (fderiv ℝ P.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ), fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) = _
  rw [hA]; rfl

end MonopoleEquations.ConnectionSpinGaugeSplitting
