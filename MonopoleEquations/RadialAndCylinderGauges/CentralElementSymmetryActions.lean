import MonopoleEquations.RadialAndCylinderGauges.CentralSignElementKernel
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CentralSignElements
open PlanarFieldEquations

section
variable (γ : GaugeAmbientAlgebra 2 2) (hc : ∀ g, γ * g = g * γ) (hs : star γ = γ) (hsq : γ * γ = 1)
include hc hsq

theorem self_mul_mul_mul_self (a b : GaugeAmbientAlgebra 2 2) : γ * a * (b * γ) = a * b := by
  rw [hc a, mul_assoc a γ, ← mul_assoc γ b γ, hc b, mul_assoc b γ γ, hsq, mul_one]

include hs

theorem adjointAction_mul_left (h : GaugeAmbientAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction (γ * h) = InfinitesimalGaugeAlgebra.adjointAction h := by
  ext1 ξ
  simp only [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    star_mul, hs]
  rw [mul_assoc γ h, self_mul_mul_mul_self γ hc hsq]

theorem adjointAction_eq_adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction γ = InfinitesimalGaugeAlgebra.adjointAction 1 := by
  have := adjointAction_mul_left γ hc hs hsq 1
  rwa [mul_one] at this
end

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem adjointAction_one_apply (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction 1 ξ = ξ := by
  simp only [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    star_one, one_mul, mul_one, ofGaugeAlgebra_toGaugeAlgebra]

theorem fieldSymmetryAction_central (γ : GaugeAmbientAlgebra 2 2) (hAd : InfinitesimalGaugeAlgebra.adjointAction γ = InfinitesimalGaugeAlgebra.adjointAction 1) (ha : bifundamentalDoubletFirstRep.groupAction γ = 1) :
    fieldSymmetryAction (1, 1, γ) = fieldSymmetryAction 1 := by
  simp only [fieldSymmetryAction, QuaternionicRepresentation.positiveAction, hAd, ha, Prod.fst_one, Prod.snd_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]

theorem equationSymmetryAction_central (γ : GaugeAmbientAlgebra 2 2) (hAd : InfinitesimalGaugeAlgebra.adjointAction γ = InfinitesimalGaugeAlgebra.adjointAction 1) (ha : bifundamentalDoubletFirstRep.groupAction γ = 1) :
    equationSymmetryAction (1, 1, γ) = equationSymmetryAction 1 := by
  simp only [equationSymmetryAction, QuaternionicRepresentation.negativeAction, hAd, ha, Prod.fst_one, Prod.snd_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]

theorem fderiv_const_mul_left (γ : GaugeAmbientAlgebra 2 2) (hγ : γ * γ = 1) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → GaugeAmbientAlgebra 2 2) (x : E) :
    fderiv ℝ (fun y => γ * f y) x = (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2) γ).comp (fderiv ℝ f x) := by
  let L : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2 := ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mul ℝ _ γ)
    (ContinuousLinearMap.mul ℝ _ γ) (fun y => by simp [← mul_assoc, hγ]) (fun y => by simp [← mul_assoc, hγ])
  exact L.comp_fderiv (f := f) (x := x)

theorem gaugeAction_central_mul (γ : GaugeAmbientAlgebra 2 2) (hc : ∀ g, γ * g = g * γ) (hs : star γ = γ) (hsq : γ * γ = 1)
    (ha : bifundamentalDoubletFirstRep.groupAction γ = 1) (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    planarGaugeAction m (fun x => γ * g x) c z = planarGaugeAction m g c z := by
  have h1 : gaugeTransform m.orthonormalFrame (fun x => γ * g (planeComplexCoord x)) (liftedPotential c) = gaugeTransform m.orthonormalFrame (fun x => g (planeComplexCoord x)) (liftedPotential c) := by
    funext x
    unfold gaugeTransform
    congr 1
    funext i
    rw [adjointAction_mul_left γ hc hs hsq, Frame.directionalDeriv, Frame.directionalDeriv, fderiv_const_mul_left γ hsq (fun y => g (planeComplexCoord y)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', star_mul, hs, self_mul_mul_mul_self γ hc hsq]
  have h2 : bifundamentalDoubletFirstRep.groupAction (γ * g z) = bifundamentalDoubletFirstRep.groupAction (g z) := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, ha, one_mul]
  unfold planarGaugeAction
  rw [h1, h2]

end CentralSignElements
end MonopoleEquations
