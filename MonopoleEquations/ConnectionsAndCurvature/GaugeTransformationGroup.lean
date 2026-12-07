import MonopoleEquations.ConnectionsAndCurvature.GaugeTransformationAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations.GaugeTransformation
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isGaugeTransformation_one : B.IsGaugeTransformation fun _ _ => (1 : GaugeAmbientAlgebra r s) :=
  ⟨fun _ => contDiffOn_const, fun _ _ _ => one_mem _, fun _ _ _ _ => by simp⟩

theorem isGaugeTransformation_mul {g g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (hg' : B.IsGaugeTransformation g') :
    B.IsGaugeTransformation fun a x => g a x * g' a x :=
  ⟨fun a => (hg.smooth a).mul (hg'.smooth a),
    fun a x hx => mul_mem (hg.mem_unitary a x hx) (hg'.mem_unitary a x hx),
    fun a b x hx => by rw [mul_assoc, hg'.mul_gaugePart_eq a b x hx, ← mul_assoc, hg.mul_gaugePart_eq a b x hx, mul_assoc]⟩

theorem isGaugeTransformation_star [Fact AtlasPropertiesHold] {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    B.IsGaugeTransformation fun a x => star (g a x) := by
  have hA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  refine ⟨fun a => (QuaternionStarNorm.starContinuousLinearMap).contDiff.comp_contDiffOn (hg.smooth a),
    fun a x hx => Unitary.star_mem (hg.mem_unitary a x hx), fun a b x hx => ?_⟩
  have hga := hg.mem_unitary a x (hA.overlap_subset a b hx)
  have hgb := hg.mem_unitary b (𝒜.transition a b x) (hA.overlap_subset b a (hA.transition_mem_overlap a b x hx))
  have h := hg.mul_gaugePart_eq a b x hx
  calc star (g a x) * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x
      = star (g a x) * (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * g b (𝒜.transition a b x)) * star (g b (𝒜.transition a b x)) := by
        simp only [mul_assoc, Unitary.mul_star_self_of_mem hgb, mul_one]
    _ = star (g a x) * (g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) * star (g b (𝒜.transition a b x)) := by rw [h]
    _ = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * star (g b (𝒜.transition a b x)) := by
        rw [← mul_assoc (star (g a x)), Unitary.star_mul_self_of_mem hga, one_mul]

theorem isGaugeTransformation_exp {ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)} (hξ : B.adjointCocycle.IsSmoothSection ξ) :
    B.IsGaugeTransformation fun a x => NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ a x)) := by
  refine ⟨fun a => contDiff_exp.comp_contDiffOn ((InfinitesimalGaugeAlgebra.toGaugeAlgebra).contDiff.comp_contDiffOn (hξ.1 a)),
    fun a x _ => exp_toGaugeAlgebra_mem_unitary _, fun a b x hx => ?_⟩
  have hK : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  have h := hξ.2 a b x hx
  simp only [LiftedPrincipalBundle.adjointCocycle] at h
  rw [h, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, exp_unitary_conj (K := SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) hK, mul_assoc, Unitary.star_mul_self_of_mem hK, mul_one]

theorem gaugeConfiguration_one (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : M.applyGauge (fun _ _ => 1) c = c := by
  cases c with
  | mk A Φ => simp only [CompatibleMetric.applyGauge, gaugeTransform_const_one, hP.groupAction_one, ContinuousLinearMap.one_apply]

theorem gaugeAction_mul [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    {g g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (hg' : B.IsGaugeTransformation g') (c : Configuration 𝒜 r s V) :
    𝒜.EqOnTargets (M.applyGauge (fun a x => g a x * g' a x) c).potential (M.applyGauge g (M.applyGauge g' c)).potential ∧
    𝒜.EqOnTargets (M.applyGauge (fun a x => g a x * g' a x) c).matterField (M.applyGauge g (M.applyGauge g' c)).matterField :=
  ⟨fun a _ hx => gaugePotential_mul (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a) (hg'.smooth a) (hg'.mem_unitary a)
      (c.potential a) hx,
    fun a x _ => by simp only [CompatibleMetric.applyGauge, hP.groupAction_mul, ContinuousLinearMap.mul_apply]⟩

theorem isGaugeEquivalent_equivalence [Fact AtlasPropertiesHold] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    Equivalence M.IsGaugeEquivalent := by
  have hA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  refine ⟨fun c => ⟨fun _ _ => 1, isGaugeTransformation_one, ?_, ?_⟩, fun {c c'} h => ?_, fun {c c' c''} h h' => ?_⟩
  · rw [gaugeConfiguration_one hP]; exact fun _ _ _ => rfl
  · rw [gaugeConfiguration_one hP]; exact fun _ _ _ => rfl
  · obtain ⟨g, hg, hAe, hΦe⟩ := h
    have hsg := isGaugeTransformation_star hg
    refine ⟨fun a x => star (g a x), hsg, fun a x hx => ?_, fun a x hx => ?_⟩
    · show c.potential a x = gaugeTransform (M.frame a) (fun y => star (g a y)) (c'.potential a) x
      rw [gaugeTransform_congr_potential (hAe a hx)]
      show c.potential a x = gaugeTransform (M.frame a) (fun y => star (g a y)) (gaugeTransform (M.frame a) (g a) (c.potential a)) x
      rw [← gaugePotential_mul (M.frame_isSmoothOn a) (hsg.smooth a) (hsg.mem_unitary a)
        (hg.smooth a) (hg.mem_unitary a) _ hx]
      rw [gaugeTransform_congr_eventuallyEq (g' := fun _ => 1) ?_, gaugeTransform_const_one]
      filter_upwards [(hA.isOpen_chartTarget a).mem_nhds hx] with y hy
      exact Unitary.star_mul_self_of_mem (hg.mem_unitary a y hy)
    · show c.matterField a x = P.groupAction (star (g a x)) (c'.matterField a x)
      rw [hΦe a hx]
      show _ = P.groupAction (star (g a x)) (P.groupAction (g a x) (c.matterField a x))
      rw [← ContinuousLinearMap.mul_apply, hP.groupAction_star_mul_self (hg.mem_unitary a x hx),
        ContinuousLinearMap.one_apply]
  · obtain ⟨g, hg, hAe, hΦe⟩ := h
    obtain ⟨h, hh, hAe', hΦe'⟩ := h'
    refine ⟨fun a x => h a x * g a x, isGaugeTransformation_mul hh hg, fun a x hx => ?_, fun a x hx => ?_⟩
    · show c''.potential a x = gaugeTransform (M.frame a) (fun y => h a y * g a y) (c.potential a) x
      rw [hAe' a hx, gaugePotential_mul (M.frame_isSmoothOn a) (hh.smooth a) (hh.mem_unitary a) (hg.smooth a) (hg.mem_unitary a) _ hx]
      exact gaugeTransform_congr_potential (hAe a hx)
    · show c''.matterField a x = P.groupAction (h a x * g a x) (c.matterField a x)
      rw [hΦe' a hx, hP.groupAction_mul, ContinuousLinearMap.mul_apply]
      show P.groupAction (h a x) (c'.matterField a x) = _
      rw [hΦe a hx]
      rfl

theorem isConnection_gaugeTransform [Fact AtlasPropertiesHold] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {A : Fin 𝒜.numCharts → GaugePotential r s} (hg : B.IsGaugeTransformation g) (hA' : M.IsConnection A) :
    M.IsConnection fun a => gaugeTransform (M.frame a) (g a) (A a) := by
  have hA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have TC := Fact.out (p := ConnectionTransitionCovariance)
  have TP := Fact.out (p := TransitionGroupoidLaws)
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · rw [← transitionPotential_gauge_eq_gaugeTransform (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a)]
    exact TC.contDiffOn_transitionPotential (isTransition_gauge (M.frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a)) (hA'.smooth a)
  · have hov := hA.isOpen_overlap a b
    have hsub := hA.overlap_subset a b
    have hea : (M.frame a).IsSmoothOn (𝒜.overlap a b) := (M.frame_isSmoothOn a).mono hov hsub
    have hga : ContDiffOn ℝ ∞ (g a) (𝒜.overlap a b) := (hg.smooth a).mono hsub
    have hua : ∀ y ∈ 𝒜.overlap a b, g a y ∈ unitary (GaugeAmbientAlgebra r s) := fun y hy => hg.mem_unitary a y (hsub hy)
    have hT1 := isTransition_gauge hea hga hua
    have hT2 := M.isTransition a b
    have hT3 := isTransition_gauge (M.frame_isSmoothOn b) (hg.smooth b) (hg.mem_unitary b)
    have c1 := (TP.isTransition_comp_and_potential_comp hT1 hT2).2 (A b) x hx
    have c2 := (TP.isTransition_comp_and_potential_comp hT2 hT3).2 (A b) x hx
    rw [transitionPotential_gauge_eq_gaugeTransform hea hga hua] at c1
    rw [transitionPotential_gauge_eq_gaugeTransform (M.frame_isSmoothOn b) (hg.smooth b) (hg.mem_unitary b)] at c2
    show gaugeTransform (M.frame a) (g a) (A a) x =
      transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (gaugeTransform (M.frame b) (g b) (A b)) x
    rw [gaugeTransform_congr_potential (hA'.eq_transitionPotential a b x hx), c1, c2]
    refine ((TP.transition_eq_of_isIneffectiveCentral hP (TP.isIneffectiveCentral_group hP).1 ?_ rfl).1 (A b)).symm
    filter_upwards [hov.mem_nhds hx] with y hy
    have h := hg.mul_gaugePart_eq a b y hy
    simp only [SpinGaugeMonoid.gaugePart] at h
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [h]

theorem isSmoothConfiguration_gaugeTransform [Fact AtlasPropertiesHold] [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {c : Configuration 𝒜 r s V} (hg : B.IsGaugeTransformation g) (hc : M.IsSmoothConfiguration c) :
    M.IsSmoothConfiguration (M.applyGauge g c) := by
  refine ⟨isConnection_gaugeTransform hP M hg hc.isConnection, fun a => ?_, fun a b x hx => ?_⟩
  · exact (hP.contDiff_groupAction.comp_contDiffOn (hg.smooth a)).clm_apply (hc.isSmoothSection.1 a)
  · have h := hg.mul_gaugePart_eq a b x hx
    simp only [SpinGaugeMonoid.gaugePart] at h
    have key : P.groupAction (g a x) * P.positiveAction (B.liftedTransition a b x) =
        P.positiveAction (B.liftedTransition a b x) * P.groupAction (g b (𝒜.transition a b x)) := by
      simp only [QuaternionicRepresentation.positiveAction]
      rw [← mul_assoc, hP.groupAction_commute_quaternionMul, mul_assoc, ← hP.groupAction_mul, h, hP.groupAction_mul, mul_assoc]
    show P.groupAction (g a x) (c.matterField a x) =
      P.positiveAction (B.liftedTransition a b x) (P.groupAction (g b (𝒜.transition a b x)) (c.matterField b (𝒜.transition a b x)))
    rw [hc.isSmoothSection.2 a b x hx]
    exact congrArg (fun L : V →L[ℝ] V => L (c.matterField b (𝒜.transition a b x))) key

end
end MonopoleEquations.GaugeTransformation
