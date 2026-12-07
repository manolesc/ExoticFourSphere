import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricEquationFormulas
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem smoothSections_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem configuration_isSmoothConfiguration (hMet : HasSmoothOperations) (hCoc : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1) := by
  have hu : ((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle).IsSmoothSection u.1 := u.2.1
  have hf := (hCoc (𝒟.metric t).frameGeometry ((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle) (B.cotangentTensorCocycle B.adjointCocycle)).isSmoothSection_map
    (hCoc (𝒟.metric t).frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).hom_orthogonalSumFst hu
  have hs := (hCoc (𝒟.metric t).frameGeometry ((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle) B.positiveActionCocycle).isSmoothSection_map
    (hCoc (𝒟.metric t).frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).hom_orthogonalSumSnd hu
  exact ⟨(hMet (𝒟.metric t) (𝒟.coupling t) hP).isConnection_add_of_isSmoothSection (𝒟.isConnection_referencePotential t) hf, hs⟩

theorem exists_configuration_eqOn_of_isSmoothConfiguration (hMk : LocalOperatorsExist) (hK : BundleCocyclesOrthogonal) (hMet : HasSmoothOperations) (hCoc : HasSmoothSectionCalculus) (hP : P.IsQuaternionicUnitary) (t : ℝ)
    (c : Configuration 𝒜 r s V) (hc : (𝒟.metric t).IsSmoothConfiguration c) :
    ∃ u : B.configCocycle.smoothSections, 𝒜.EqOnTargets (𝒟.configuration t u.1).potential c.potential ∧ 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField c.matterField := by
  have h1 := (hMet (𝒟.metric t) (𝒟.coupling t) hP).isSmoothSection_sub_of_isConnection (𝒟.isConnection_referencePotential t) hc.isConnection
  have h2 := (hCoc (𝒟.metric t).frameGeometry (B.cotangentTensorCocycle B.adjointCocycle) B.positiveActionCocycle).isSmoothSection_pair h1 hc.isSmoothSection
  have hX : B.configCocycle.IsOrthogonalCocycle := (hK X 𝒜 r s V P hP B).1
  obtain ⟨u, hu⟩ := (hMk X 𝒜 _ B.configCocycle hX _ B.configCocycle hX).2.1 _ h2
  refine ⟨u, ?_, ?_⟩ <;> intro a x hx
  · show 𝒟.referencePotential t a x + (u.1 a x).fst = c.potential a x
    rw [hu a hx]; simp
  · show (u.1 a x).snd = c.matterField a x
    rw [hu a hx]; simp

theorem exists_mem_gaugeGroup_apply_eq_of_isGauge (hMk : LocalOperatorsExist) (hW : FibreAlgebraOperationsContinuousLinear) (hK : BundleCocyclesOrthogonal) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮)
    (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hg : B.IsGaugeTransformation g) :
    ∃ w ∈ 𝒮.gaugeGroup, ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x) := by
  have hKv := hK X 𝒜 r s V P hP B
  have hs : B.fibreAlgebraCocycle.IsSmoothSection fun a x => P.gaugeToFibreAlgebra (g a x) := by
    refine ⟨fun a => ?_, fun a b x hx => ?_⟩
    · exact ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.1).comp_contDiffOn (hg.smooth a)
    · show P.gaugeToFibreAlgebra (g a x) = B.fibreAlgebraCocycle a b x (P.gaugeToFibreAlgebra (g b (𝒜.transition a b x)))
      rw [hKv.2.2.2.2.2 a b x hx]
      exact (mul_gaugeToFibreAlgebra_mul_star hW hP (B.liftedTransition a b x) (B.liftedTransition_mem_unitary a b x hx) (g a x) (g b (𝒜.transition a b x))
        (hg.mul_gaugePart_eq a b x hx)).symm
  obtain ⟨w, hw⟩ := (hMk X 𝒜 _ B.fibreAlgebraCocycle hKv.2.2.2.1 _ B.fibreAlgebraCocycle hKv.2.2.2.1).2.1 _ hs
  have hw' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x) := fun a x hx => hw a hx
  exact ⟨w, (hG.mem_gaugeGroup_iff w).2 ⟨g, hg, hw'⟩, hw'⟩

theorem exists_mem_gaugeGroup_act_eq_iff_gaugeEq (hMk : LocalOperatorsExist) (hW : FibreAlgebraOperationsContinuousLinear) (hK : BundleCocyclesOrthogonal) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ)
    (u u' : B.configCocycle.smoothSections) :
    (∃ w ∈ 𝒮.gaugeGroup, 𝒮.gaugeAction t w u = u') ↔ (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t u.1) (𝒟.configuration t u'.1) := by
  constructor
  · rintro ⟨w, hwG, rfl⟩
    obtain ⟨g, hg, hwg⟩ := (hG.mem_gaugeGroup_iff w).1 hwG
    exact ⟨g, hg, fun a x hx => (configuration_gaugeAction_eq_gaugeTransform hW hP hG t g hg w hwg u a x hx).1,
      fun a x hx => (configuration_gaugeAction_eq_gaugeTransform hW hP hG t g hg w hwg u a x hx).2⟩
  · rintro ⟨g, hg, hA, hΦ⟩
    obtain ⟨w, hwG, hwg⟩ := exists_mem_gaugeGroup_apply_eq_of_isGauge hMk hW hK hP hG g hg
    refine ⟨w, hwG, smoothSections_ext fun a x hx => ?_⟩
    obtain ⟨h1, h2⟩ := configuration_gaugeAction_eq_gaugeTransform hW hP hG t g hg w hwg u a x hx
    have e1 : 𝒟.referencePotential t a x + ((𝒮.gaugeAction t w u).1 a x).fst = 𝒟.referencePotential t a x + (u'.1 a x).fst :=
      h1.trans (hA a hx).symm
    have e2 : ((𝒮.gaugeAction t w u).1 a x).snd = (u'.1 a x).snd := h2.trans (hΦ a hx).symm
    exact orthogonalSum_ext (add_left_cancel e1) e2

theorem equation_eq_zero_iff_isSolution (hMet : HasSmoothOperations) (hCoc : HasSmoothSectionCalculus) (hE : DeformationExpansion) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (t : ℝ)
    (u : B.configCocycle.smoothSections) : 𝒮.equation t u = 0 ↔ (𝒟.metric t).IsSolution (𝒟.coupling t) (𝒟.perturbation t) (𝒟.configuration t u.1) := by
  have hc := configuration_isSmoothConfiguration (𝒟 := 𝒟) hMet hCoc hP t u
  constructor
  · intro h
    refine ⟨hc, fun a => ⟨hc.isConnection.smooth a, hc.isSmoothSection.1 a, fun x hx => ?_, fun x hx => ?_⟩⟩
    · have := equation_apply_eq hE hP hG t u a x hx
      rw [h] at this
      have := congrArg WithLp.fst this
      simp only [Submodule.coe_zero, Pi.zero_apply, WithLp.zero_fst, WithLp.toLp_fst] at this
      exact (sub_eq_zero.mp this.symm)
    · have := equation_apply_eq hE hP hG t u a x hx
      rw [h] at this
      have := congrArg WithLp.snd this
      simp only [Submodule.coe_zero, Pi.zero_apply, WithLp.zero_snd, WithLp.toLp_snd] at this
      exact this.symm
  · intro hs
    refine smoothSections_ext fun a x hx => ?_
    rw [equation_apply_eq hE hP hG t u a x hx]
    simp only [Submodule.coe_zero, Pi.zero_apply]
    apply orthogonalSum_ext
    · simp only [WithLp.zero_fst, WithLp.toLp_fst]
      exact sub_eq_zero.mpr ((hs.isSolutionOn a).curvatureResidual_eq x hx)
    · simp only [WithLp.zero_snd, WithLp.toLp_snd]
      exact (hs.isSolutionOn a).chiralOperator_eq_zero x hx

end ConfigurationCorrespondence
end MonopoleEquations
