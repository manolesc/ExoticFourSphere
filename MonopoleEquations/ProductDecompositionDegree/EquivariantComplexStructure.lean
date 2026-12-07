import MonopoleEquations.ProductDecompositionDegree.PointwiseExtendedOperators
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.ChiralOperatorFiniteIndex
open MonopoleEquations

section
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem rho_mul_comm_of_act_mul_comm (Q : QuaternionicRepresentation r s W) (hQ : Q.IsQuaternionicUnitary) (c : W →L[ℝ] W)
    (hact : ∀ g, Q.groupAction g * c = c * Q.groupAction g) (ξ : InfinitesimalGaugeAlgebra r s) : Q.infinitesimalAction ξ * c = c * Q.infinitesimalAction ξ := by
  have hd : DifferentiableAt ℝ Q.groupAction 1 := (hQ.contDiff_groupAction.differentiable (by simp)).differentiableAt
  have hD := hd.hasFDerivAt
  let Lc : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.mul ℝ (W →L[ℝ] W) c
  let Rc : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) := (ContinuousLinearMap.mul ℝ (W →L[ℝ] W)).flip c
  have h1 : HasFDerivAt (fun g => Q.groupAction g * c) (Rc ∘L fderiv ℝ Q.groupAction 1) 1 := Rc.hasFDerivAt.comp 1 hD
  have h2 : HasFDerivAt (fun g => c * Q.groupAction g) (Lc ∘L fderiv ℝ Q.groupAction 1) 1 := Lc.hasFDerivAt.comp 1 hD
  rw [funext hact] at h1
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  simpa [QuaternionicRepresentation.infinitesimalAction, Lc, Rc] using this

structure IsEquivariantComplexStructure (Q : QuaternionicRepresentation r s W) (Jf : W →L[ℝ] W) : Prop where
  mul_self_eq_neg_one : Jf * Jf = -1
  apply_quaternionMul : ∀ a v, Jf (Q.quaternionMul a v) = Q.quaternionMul a (Jf v)
  apply_infinitesimalAction : ∀ ξ v, Jf (Q.infinitesimalAction ξ v) = Q.infinitesimalAction ξ (Jf v)

theorem isEquivariantComplexStructure_rho_circleGenerator (Q : QuaternionicRepresentation r s W) (hQ : Q.IsQuaternionicUnitary) (b : Fin s)
    (hcx : Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = -1)
    (hcomm : ∀ g, Q.groupAction g * Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * Q.groupAction g) :
    IsEquivariantComplexStructure Q (Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))) where
  mul_self_eq_neg_one := hcx
  apply_quaternionMul a v := by
    have := congrArg (fun L => L v) (hQ.infinitesimalAction_mul_quaternionMul_comm (InfinitesimalGaugeAlgebra.basisVector (.inr b)) a); simpa using this
  apply_infinitesimalAction ξ v := by
    have := congrArg (fun L => L v) (rho_mul_comm_of_act_mul_comm Q hQ _ hcomm ξ); simpa using this.symm

theorem chiralOperator_eq_apply_of_eventuallyEq_comp {Q : QuaternionicRepresentation r s W} {Jf : W →L[ℝ] W} (hJ : IsEquivariantComplexStructure Q Jf) (e : Frame) (A : GaugePotential r s) (f g : RealFourSpace → W)
    (x : RealFourSpace) (h : f =ᶠ[𝓝 x] fun y => Jf (g y)) : Q.chiralOperator e A f x = Jf (Q.chiralOperator e A g x) := by
  let Je : W ≃L[ℝ] W := ContinuousLinearEquiv.equivOfInverse Jf (-Jf)
    (fun v => by have := congrArg (fun L => L v) hJ.mul_self_eq_neg_one; simp at this; simp [this])
    (fun v => by have := congrArg (fun L => L v) hJ.mul_self_eq_neg_one; simp at this; simp [this])
  have hfd : fderiv ℝ f x = Jf ∘L fderiv ℝ g x := by
    rw [h.fderiv_eq]; exact Je.comp_fderiv (f := g)
  have hfx : f x = Jf (g x) := h.eq_of_nhds
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hfd, hfx, map_sum, QuaternionicRepresentation.symbol, QuaternionicRepresentation.positiveSpinorConnection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add, hJ.apply_quaternionMul, hJ.apply_infinitesimalAction]

theorem sum_gamma_rho_comm_complexStructure {Q : QuaternionicRepresentation r s W} {Jf : W →L[ℝ] W} (hJ : IsEquivariantComplexStructure Q Jf) (τ : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : W) :
    ∑ i, Q.symbol i (Q.infinitesimalAction (τ i) (Jf v)) = Jf (∑ i, Q.symbol i (Q.infinitesimalAction (τ i) v)) := by
  simp only [map_sum, QuaternionicRepresentation.symbol, hJ.apply_quaternionMul, hJ.apply_infinitesimalAction]
end
end MonopoleEquations.ChiralOperatorFiniteIndex
