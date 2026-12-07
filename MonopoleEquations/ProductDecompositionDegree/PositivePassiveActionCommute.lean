import MonopoleEquations.ProductDecompositionDegree.PassiveBlockAction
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
theorem positivePassiveAction_commute_and_bilin_eq [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] (geo : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) (hP : P.IsQuaternionicUnitary) {J : Set ℝ}
    {Γ : Type} [Group Γ] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) Γ)
    (val : Γ → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) {κq : TransitionCocycle 𝒜 W}
    (σs : InnerProductScale κq.smoothSections) (Q : QuaternionicRepresentation r s W) (hQV : Q.IsQuaternionicUnitary) (ρ' : V →L[ℝ] W)
    (hQ : ∀ g v, ρ' (P.groupAction g v) = Q.groupAction g (ρ' v))
    (Ya : 𝒮.configScale.CompletedLevel (7 + 1) ≃L[ℝ] (X₁ × Xb × σs.CompletedLevel (7 + 1)))
    (hsa : ∀ u, ∃ z, Ya (𝒮.configScale.toCompletedLevel (7 + 1) z) = (0, 0, σs.toCompletedLevel (7 + 1) u))
    (ha3 : ExtendsFibreMap 𝒮.configScale σs (7 + 1) (7 + 1) (fun u : ConfigurationFibre r s V => ρ' u.snd) fun z => (Ya z).2.2)
    (e : InfinitesimalGaugeAlgebra r s) (hcomm : ∀ g, Q.groupAction g * Q.infinitesimalAction e = Q.infinitesimalAction e * Q.groupAction g)
    (Jop : σs.CompletedLevel (7 + 1) →L[ℝ] σs.CompletedLevel (7 + 1)) (hJ : ExtendsFibreMap σs σs (7 + 1) (7 + 1) (Q.infinitesimalAction e) Jop)
    (G : OrthonormalFrameMetric 𝒜) (ip : σs.CompletedLevel (7 + 1) →L[ℝ] σs.CompletedLevel (7 + 1) →L[ℝ] ℝ) (hip : ExtendsScaledL2Inner G σs (7 + 1) (7 + 1) 1 ip)
    (aS : Γ → σs.CompletedLevel (7 + 1) →L[ℝ] σs.CompletedLevel (7 + 1))
    (haS : ∀ g x, aS g x = (Ya (𝒢.configurationAction g (Ya.symm (0, 0, x)))).2.2) (γ : Γ) :
    aS γ ∘L Jop = Jop ∘L aS γ ∧ ∀ x y, ip (aS γ x) (aS γ y) = ip x y := by
  have hB := (hV.configRep_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).1
  have hloc : ∀ w ∈ 𝒮.gaugeGroup, ∃ h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ b, ∀ x ∈ 𝒜.chartTarget b, h b x ∈ unitary (GaugeAmbientAlgebra r s)) ∧
      ExtendsLocalOperator σs σs (7 + 1) (7 + 1) (fun u b x => Q.groupAction (h b x) (u b x))
        (fun x => (Ya (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep (𝒮.algebraScale.toCompletedLevel (7 + 2) w)
          (Ya.symm (0, 0, x)))).2.2) := by
    intro w hw
    obtain ⟨h, hg, hwh⟩ := (geo.mem_gaugeGroup_iff w).1 hw
    exact ⟨h, hg.mem_unitary, extendsLocalOperator_passiveConfigAction geo hP σs Q ρ' hQ Ya hsa ha3 hB w h hwh⟩
  have haS' : ∀ x, aS γ x = (Ya (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep (val γ)
      (Ya.symm (0, 0, x)))).2.2 := fun x =>
    (haS γ x).trans (congrArg (fun z => (Ya z).2.2) (hR.configurationAction_eq γ _))
  refine ⟨ContinuousLinearMap.ext fun x => ?_, fun x y => ?_⟩
  · exact (haS' (Jop x)).trans ((passiveBlockAction_apply_comm σs (7 + 1) (𝒮.algebraScale.toCompletedLevel (7 + 2)) 𝒮.gaugeGroup val hR.range_eq_closure _ Ya Q e hcomm Jop hJ
      hloc γ x).trans (congrArg Jop (haS' x).symm))
  · exact (congrArg₂ (fun a b => ip a b) (haS' x) (haS' y)).trans
      (bilin_passiveBlockAction_apply σs (7 + 1) (𝒮.algebraScale.toCompletedLevel (7 + 2)) 𝒮.gaugeGroup val hR.range_eq_closure _ Ya Q hQV G ip hip hloc γ x y)

end
end PassiveActionComplexLinearity
end MonopoleEquations
