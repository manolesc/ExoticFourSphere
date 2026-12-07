import MonopoleEquations.ProductDecompositionDegree.PassiveBlockAction
import MonopoleEquations.ProductDecompositionDegree.PassiveEquationActionLocalOperator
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
theorem negativePassiveAction_commute [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] (geo : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) (hP : P.IsQuaternionicUnitary) {J : Set ℝ}
    {Γ : Type} [Group Γ] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) Γ)
    (val : Γ → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) {κq : TransitionCocycle 𝒜 W}
    (σt : InnerProductScale κq.smoothSections) (Q : QuaternionicRepresentation r s W) (ρ' : V →L[ℝ] W)
    (hQ : ∀ g v, ρ' (P.groupAction g v) = Q.groupAction g (ρ' v))
    (Yb : 𝒮.equationScale.CompletedLevel 7 ≃L[ℝ] (X₁ × Xb × σt.CompletedLevel 7))
    (hsb : ∀ u, ∃ z, Yb (𝒮.equationScale.toCompletedLevel 7 z) = (0, 0, σt.toCompletedLevel 7 u))
    (hb3 : ExtendsFibreMap 𝒮.equationScale σt 7 7 (fun u : EquationFibre r s V => ρ' u.snd) fun z => (Yb z).2.2)
    (e : InfinitesimalGaugeAlgebra r s) (hcomm : ∀ g, Q.groupAction g * Q.infinitesimalAction e = Q.infinitesimalAction e * Q.groupAction g)
    (Jop : σt.CompletedLevel 7 →L[ℝ] σt.CompletedLevel 7) (hJ : ExtendsFibreMap σt σt 7 7 (Q.infinitesimalAction e) Jop)
    (aT : Γ → σt.CompletedLevel 7 →L[ℝ] σt.CompletedLevel 7)
    (haT : ∀ g x, aT g x = (Yb (𝒢.equationAction g (Yb.symm (0, 0, x)))).2.2) (γ : Γ) :
    aT γ ∘L Jop = Jop ∘L aT γ := by
  have hB := (hV.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1
  have hloc : ∀ w ∈ 𝒮.gaugeGroup, ∃ h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ b, ∀ x ∈ 𝒜.chartTarget b, h b x ∈ unitary (GaugeAmbientAlgebra r s)) ∧
      ExtendsLocalOperator σt σt 7 7 (fun u b x => Q.groupAction (h b x) (u b x))
        (fun x => (Yb (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep (𝒮.algebraScale.toCompletedLevel (7 + 2) w)
          (Yb.symm (0, 0, x)))).2.2) := by
    intro w hw
    obtain ⟨h, hg, hwh⟩ := (geo.mem_gaugeGroup_iff w).1 hw
    exact ⟨h, hg.mem_unitary, extendsLocalOperator_passiveEquationAction geo hP σt Q ρ' hQ Yb hsb hb3 hB w h hwh⟩
  have haT' : ∀ x, aT γ x = (Yb (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (7 + 2) 7 7 𝒮.equationRep (val γ)
      (Yb.symm (0, 0, x)))).2.2 := fun x =>
    (haT γ x).trans (congrArg (fun z => (Yb z).2.2) (hR.equationAction_eq γ _))
  refine ContinuousLinearMap.ext fun x => ?_
  exact (haT' (Jop x)).trans ((passiveBlockAction_apply_comm σt 7 (𝒮.algebraScale.toCompletedLevel (7 + 2)) 𝒮.gaugeGroup val hR.range_eq_closure _ Yb Q e hcomm Jop hJ
      hloc γ x).trans (congrArg Jop (haT' x).symm))

end
end PassiveActionComplexLinearity
end MonopoleEquations
