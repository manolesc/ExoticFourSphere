import MonopoleEquations.LinearizationLimits.DeformationGaugeActions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueGaugeNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h.1, congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h.2⟩

theorem gaugeTransform_congr_apply {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by simp only [gaugeTransform, h]

theorem transitionPotential_congr_of_eventuallyEq {e : Frame} {ψ : RealFourSpace → RealFourSpace} {k1 k2 : RealFourSpace → SpinGaugeMonoid r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : k1 =ᶠ[𝓝 x] k2) : transitionPotential e ψ k1 A x = transitionPotential e ψ k2 A x := by
  have hG : SpinGaugeMonoid.gaugePart k1 =ᶠ[𝓝 x] SpinGaugeMonoid.gaugePart k2 := h.mono fun y hy => by simp only [SpinGaugeMonoid.gaugePart, hy]
  have hO : SpinGaugeMonoid.frameChange k1 x = SpinGaugeMonoid.frameChange k2 x := by simp only [SpinGaugeMonoid.frameChange, h.eq_of_nhds]
  simp only [transitionPotential, gaugeTransform, pullbackPotential, Frame.directionalDeriv, hG.fderiv_eq, hG.eq_of_nhds, hO]

theorem liftedTransition_compat_of_mem_overlap [Fact AtlasPropertiesHold] {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : IsBundleIsomorphism B B' g)
    {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (B'.liftedTransition a b x).1 = (B.liftedTransition a b x).1 ∧ (B'.liftedTransition a b x).2.1 = (B.liftedTransition a b x).2.1 ∧
    (B.liftedTransition a b x).2.2 ∈ unitary (GaugeAmbientAlgebra r s) ∧ (B'.liftedTransition a b x).2.2 ∈ unitary (GaugeAmbientAlgebra r s) ∧
    g a x ∈ unitary (GaugeAmbientAlgebra r s) ∧ g b (𝒜.transition a b x) ∈ unitary (GaugeAmbientAlgebra r s) ∧
    g a x * (B.liftedTransition a b x).2.2 = (B'.liftedTransition a b x).2.2 * g b (𝒜.transition a b x) := by
  have AA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  exact ⟨(h a b x hx).1, (h a b x hx).2, snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx), snd_snd_mem_unitary (B'.liftedTransition_mem_unitary a b x hx),
    (hg.1 a).mem_unitary x (AA.overlap_subset a b hx),
    (hg.1 b).mem_unitary _ (AA.overlap_subset b a (AA.transition_mem_overlap a b x hx)), hg.2 a b x hx⟩

theorem isSmoothSection_positiveGaugeAction [Fact DeformationOperatorLocalCalculus] [Fact FieldEquationTransitionCovariance] [Fact AtlasPropertiesHold] (hP : P.IsQuaternionicUnitary) {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B')
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : IsBundleIsomorphism B B' g) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hu : B.positiveFieldCocycle.IsSmoothSection u) :
    B'.positiveFieldCocycle.IsSmoothSection fun a x => P.positiveGaugeAction (g a x) (u a x) := by
  have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
  beta_reduce at D
  obtain ⟨Gp, Gm, hGp, hGm, -, -, hGpe, hGme⟩ := D.2.2.2.2.2.2.2.1
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have e : (fun x => P.positiveGaugeAction (g a x) (u a x)) = fun x => Gp (g a x) (u a x) :=
      funext fun x => (hGpe _ _).symm
    beta_reduce; rw [e]
    exact (hGp.comp_contDiffOn (hg.1 a).contDiffOn).clm_apply (hu.1 a)
  · obtain ⟨h1, -, hk, hk', ha, hb, hm⟩ := liftedTransition_compat_of_mem_overlap h hg hx
    beta_reduce; rw [hu.2 a b x hx, positiveFieldCocycle_apply, positiveFieldCocycle_apply]
    exact positiveGaugeAction_deformationDomainAction hP h1 hk hk' ha hb hm _

theorem isSmoothSection_negativeGaugeAction [Fact DeformationOperatorLocalCalculus] [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] (hP : P.IsQuaternionicUnitary) {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B')
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : IsBundleIsomorphism B B' g) (u : 𝒜.LocalFamily (DeformationTargetFiber r s V)) (hu : B.negativeFieldCocycle.IsSmoothSection u) :
    B'.negativeFieldCocycle.IsSmoothSection fun a x => P.negativeGaugeAction (g a x) (u a x) := by
  have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
  beta_reduce at D
  obtain ⟨Gp, Gm, hGp, hGm, -, -, hGpe, hGme⟩ := D.2.2.2.2.2.2.2.1
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have e : (fun x => P.negativeGaugeAction (g a x) (u a x)) = fun x => Gm (g a x) (u a x) :=
      funext fun x => (hGme _ _).symm
    beta_reduce; rw [e]
    exact (hGm.comp_contDiffOn (hg.1 a).contDiffOn).clm_apply (hu.1 a)
  · obtain ⟨h1, h2, hk, hk', ha, hb, hm⟩ := liftedTransition_compat_of_mem_overlap h hg hx
    beta_reduce; rw [hu.2 a b x hx, negativeFieldCocycle_apply, negativeFieldCocycle_apply]
    exact negativeGaugeAction_deformationTargetAction hP h1 h2 hk hk' ha hb hm _

theorem isSmoothConfiguration_gaugeTransform [Fact TransitionGroupoidLaws] [Fact ConnectionTransitionCovariance] [Fact CurvatureGaugeCovariant] [Fact AtlasPropertiesHold] (hP : P.IsQuaternionicUnitary)
    {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : IsBundleIsomorphism B B' g)
    (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) : (M.ofSameSpinTransitions h).IsSmoothConfiguration (M.applyGauge g c) := by
  have AA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have TC : TransitionGroupoidLaws := Fact.out
  have TCv : ConnectionTransitionCovariance := Fact.out
  have GC := (Fact.out (p := CurvatureGaugeCovariant))
  refine ⟨⟨fun a => (GC r s (M.frame a) (𝒜.chartTarget a) (c.potential a) (g a) (M.frame_isSmoothOn a) (hc.isConnection.smooth a) (hg.1 a)).1,
    fun a b x hx => ?_⟩, ⟨fun a => ?_, fun a b x hx => ?_⟩⟩
  · have Tk := M.isTransition a b
    have Tk' : IsTransition (M.frame a) (𝒜.overlap a b) (M.frame b) (𝒜.chartTarget b) (𝒜.transition a b) (B'.liftedTransition a b) := (M.ofSameSpinTransitions h).isTransition a b
    have hov := AA.overlap_subset a b
    have ga := TCv.gaugeTransform_isTransition Tk.isLocalIsometry.source_smoothOn ((hg.1 a).contDiffOn.mono hov) fun y hy => (hg.1 a).mem_unitary y (hov hy)
    have gb := TCv.gaugeTransform_isTransition (M.frame_isSmoothOn b) (hg.1 b).contDiffOn (hg.1 b).mem_unitary
    have c1 := (TC.isTransition_comp_and_potential_comp ga.1 Tk).2 (c.potential b) x hx
    have c2 := (TC.isTransition_comp_and_potential_comp Tk' gb.1).2 (c.potential b) x hx
    have c3 : (fun y => ((1 : ℍ), (1 : ℍ), g a y) * B.liftedTransition a b (id y)) =ᶠ[𝓝 x]
        fun y => B'.liftedTransition a b y * ((1 : ℍ), (1 : ℍ), g b (𝒜.transition a b y)) := by
      filter_upwards [(AA.isOpen_overlap a b).mem_nhds hx] with y hy
      obtain ⟨h1, h2, -, -, -, -, hm⟩ := liftedTransition_compat_of_mem_overlap h hg hy
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [h1]
      · simp [h2]
      · simpa using hm
    show gaugeTransform (M.frame a) (g a) (c.potential a) x = transitionPotential (M.frame a) (𝒜.transition a b) (B'.liftedTransition a b)
      (gaugeTransform (M.frame b) (g b) (c.potential b)) x
    rw [← gb.2 (c.potential b), c2, gaugeTransform_congr_apply (hc.isConnection.eq_transitionPotential a b x hx), ← ga.2, c1]
    exact transitionPotential_congr_of_eventuallyEq _ c3
  · exact (hP.contDiff_groupAction.comp_contDiffOn (hg.1 a).contDiffOn).clm_apply (hc.isSmoothSection.1 a)
  · obtain ⟨h1, -, -, -, -, -, hm⟩ := liftedTransition_compat_of_mem_overlap h hg hx
    show P.groupAction (g a x) (c.matterField a x) = P.positiveAction (B'.liftedTransition a b x) (P.groupAction (g b (𝒜.transition a b x)) (c.matterField b (𝒜.transition a b x)))
    rw [hc.isSmoothSection.2 a b x hx]
    exact groupAction_positiveAction hP h1 hm _

end WordValueGaugeNaturality
end MonopoleEquations
