import MonopoleEquations.ProductDecompositionDegree.PassiveConfigActionLocalOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

section
variable {r s : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}
  {X₁ Xb : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]

set_option maxHeartbeats 1600000 in
theorem extendsLocalOperator_passiveEquationAction [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] (geo : 𝒟.IsGeometric 𝒮) (hP : P.IsQuaternionicUnitary) {κq : TransitionCocycle 𝒜 W}
    (σt : InnerProductScale κq.smoothSections) (Q : QuaternionicRepresentation r s W) (ρ' : V →L[ℝ] W) (hQ : ∀ g v, ρ' (P.groupAction g v) = Q.groupAction g (ρ' v))
    (Yb : 𝒮.equationScale.CompletedLevel 7 ≃L[ℝ] (X₁ × Xb × σt.CompletedLevel 7))
    (hsb : ∀ u, ∃ z, Yb (𝒮.equationScale.toCompletedLevel 7 z) = (0, 0, σt.toCompletedLevel 7 u))
    (hb3 : ExtendsFibreMap 𝒮.equationScale σt 7 7 (fun u : EquationFibre r s V => ρ' u.snd) fun z => (Yb z).2.2)
    (hB : 𝒮.algebraScale.IsBoundedBilinear 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep)
    (w : B.fibreAlgebraCocycle.smoothSections) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hw : ∀ b, ∀ x ∈ 𝒜.chartTarget b, w.1 b x = P.gaugeToFibreAlgebra (h b x)) :
    ExtendsLocalOperator σt σt 7 7 (fun u b x => Q.groupAction (h b x) (u b x))
      (fun x => (Yb (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep (𝒮.algebraScale.toCompletedLevel (7 + 2) w)
        (Yb.symm (0, 0, x)))).2.2) := by
  intro u
  obtain ⟨z, hz⟩ := hsb u
  have hsymm : Yb.symm (0, 0, σt.toCompletedLevel 7 u) = 𝒮.equationScale.toCompletedLevel 7 z := by
    rw [← hz, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨v₀, hv₀, hz0⟩ := hb3 z
  have hu : u = v₀ := by
    apply injective_toCompletedLevel σt 7
    rw [← hz0]
    show _ = (Yb (𝒮.equationScale.toCompletedLevel 7 z)).2.2
    rw [hz]
  obtain ⟨v, hv, hav⟩ := hb3 (𝒮.equationRep w z)
  refine ⟨v, fun b x hx => ?_, ?_⟩
  · rw [hv b hx]
    show ρ' ((𝒮.equationRep w z).1 b x).snd = Q.groupAction (h b x) (u.1 b x)
    rw [geo.equationRep_apply w z b x hx, hu, hv₀ b hx]
    show ρ' ((w.1 b x).negativePart (z.1 b x).snd) = Q.groupAction (h b x) (ρ' (z.1 b x).snd)
    rw [hw b x hx, toFibreAlgebra_negative_eq_groupAction hP, hQ]
  · have e2 := extendBilinear_apply_toCompletedLevel 𝒮.algebraScale 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep hB w z
    exact (congrArg (fun y => (Yb (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep
      (𝒮.algebraScale.toCompletedLevel (7 + 2) w) y)).2.2) hsymm).trans ((congrArg (fun y => (Yb y).2.2) e2).trans hav)

end
end PassiveActionComplexLinearity
end MonopoleEquations
