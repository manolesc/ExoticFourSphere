import MonopoleEquations.BubblingCompactness.QuaternionTransitionPotential
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeGluingOnRefinement

variable {r s : ℕ}

theorem gaugeTransform_congr {e : Frame} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace}
    (hg : g =ᶠ[𝓝 x] g') (hA : A x = A' x) : gaugeTransform e g A x = gaugeTransform e g' A' x := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.fderiv_eq, hg.eq_of_nhds, hA]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 𝒜' : FiniteAtlas X} {τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}
  {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P 𝒜'} {uN un : Fin 𝒜'.numCharts → RealFourSpace → GaugeAmbientAlgebra r s}

theorem gaugeTransform_gluedGauge_eq_transitionPotential [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN)
    (hn : IsIsoFamily B B' τ un) (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) (M : CompatibleMetric B)
    {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c) (a : Fin 𝒜.numCharts) (j : Fin 𝒜'.numCharts) {x : RealFourSpace}
    (hx : x ∈ chartTargetInterSource 𝒜 𝒜' a j) :
    gaugeTransform (M.frame a) (gluedGauge B 𝒜' τ uN un a) (c.potential a) x = transitionPotential (M.frame a) (𝒜.transition a (τ j)) (B.liftedTransition a (τ j))
      (gaugeTransform (M.frame (τ j)) (chartGauge uN un j) (c.potential (τ j))) x := by
  have hWo : IsOpen (chartTargetInterSource 𝒜 𝒜' a j) := isOpen_chartTargetInterSource a j
  have hWov : chartTargetInterSource 𝒜 𝒜' a j ⊆ 𝒜.overlap a (τ j) := fun y hy => mem_overlap_of_mem_chartTargetInterSource hr hy
  have htr := M.isTransition a (τ j)
  have heW : (M.frame a).IsSmoothOn (chartTargetInterSource 𝒜 𝒜' a j) :=
    ⟨hWo, (M.frame_isSmoothOn a).contDiffOn.mono fun y hy => hy.1, fun y hy => (M.frame_isSmoothOn a).isInvertible y hy.1⟩
  have he' : (M.frame (τ j)).IsSmoothOn (𝒜'.chartTarget j) := ⟨isOpen_chartTarget 𝒜' j, (M.frame_isSmoothOn (τ j)).contDiffOn.mono (chartTarget_subset_of_refines hr j),
    fun y hy => (M.frame_isSmoothOn (τ j)).isInvertible y (chartTarget_subset_of_refines hr j hy)⟩
  have hAτ : ContDiffOn ℝ ∞ (c.potential (τ j)) (𝒜'.chartTarget j) := (hc.isConnection.smooth (τ j)).mono (chartTarget_subset_of_refines hr j)
  obtain ⟨hpull, -, -, hpg⟩ := (Fact.out : FieldStrengthPullbackNaturality) r s (M.frame a) (M.frame (τ j)) (chartTargetInterSource 𝒜 𝒜' a j) (𝒜'.chartTarget j)
    (𝒜.transition a (τ j)) (SpinGaugeMonoid.frameChange (B.liftedTransition a (τ j))) (c.potential (τ j)) heW he' ((hψ a (τ j)).mono hWov)
    (fun y hy => (transition_mem_chartTarget_and_symm_eq_of_mem hr hy).1) (fun y hy => htr.isLocalIsometry.fderiv_comp_frame_eq y (hWov hy)) hAτ
  have hK : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j))) (chartTargetInterSource 𝒜 𝒜' a j) :=
    ⟨(contDiffOn_gaugePart_liftedTransition B a (τ j)).mono hWov, fun y hy => gaugePart_liftedTransition_mem_unitary B (hWov hy)⟩
  have hv : IsSmoothUnitaryOn (chartGauge uN un j ∘ 𝒜.transition a (τ j)) (chartTargetInterSource 𝒜 𝒜' a j) :=
    ⟨(contDiffOn_chartGauge hN hn j).comp ((hψ a (τ j)).mono hWov) (fun y hy => (transition_mem_chartTarget_and_symm_eq_of_mem hr hy).1),
      fun y hy => chartGauge_mem_unitary hN hn (transition_mem_chartTarget_and_symm_eq_of_mem hr hy).1⟩
  have hF : IsSmoothUnitaryOn (gaugeViaChart B τ uN un a j) (chartTargetInterSource 𝒜 𝒜' a j) :=
    ⟨contDiffOn_gaugeViaChart hr hN hn hψ a j, fun y hy => gaugeViaChart_mem_unitary hr hN hn hy⟩
  have gc1 := ((Fact.out : CurvatureGaugeCovariant) r s (M.frame a) _ _ _ heW hpull hK).2.2.2.1 _ hF hx
  have gc2 := ((Fact.out : CurvatureGaugeCovariant) r s (M.frame a) _ _ _ heW hpull hv).2.2.2.1 _ hK hx
  have hWn : chartTargetInterSource 𝒜 𝒜' a j ∈ 𝓝 x := hWo.mem_nhds hx
  calc gaugeTransform (M.frame a) (gluedGauge B 𝒜' τ uN un a) (c.potential a) x
      = gaugeTransform (M.frame a) (gaugeViaChart B τ uN un a j) (gaugeTransform (M.frame a) (SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)))
          (pullbackPotential (c.potential (τ j)) (𝒜.transition a (τ j)) (SpinGaugeMonoid.frameChange (B.liftedTransition a (τ j))))) x :=
        gaugeTransform_congr (Filter.eventually_of_mem hWn fun y hy => gluedGauge_eq_gaugeViaChart hr hN hn hy)
          (hc.isConnection.eq_transitionPotential a (τ j) x (hWov hx))
    _ = gaugeTransform (M.frame a) (fun y => gaugeViaChart B τ uN un a j y * SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)) y)
          (pullbackPotential (c.potential (τ j)) (𝒜.transition a (τ j)) (SpinGaugeMonoid.frameChange (B.liftedTransition a (τ j)))) x := gc1
    _ = gaugeTransform (M.frame a) (fun y => SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)) y * (chartGauge uN un j ∘ 𝒜.transition a (τ j)) y)
          (pullbackPotential (c.potential (τ j)) (𝒜.transition a (τ j)) (SpinGaugeMonoid.frameChange (B.liftedTransition a (τ j)))) x :=
        gaugeTransform_congr (Filter.eventually_of_mem hWn fun y hy => by
          simp only [gaugeViaChart, Function.comp_apply]; exact mul_star_mul_cancel_of_mem_unitary (gaugePart_liftedTransition_mem_unitary B (hWov hy)) _) rfl
    _ = gaugeTransform (M.frame a) (SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j))) (gaugeTransform (M.frame a) (chartGauge uN un j ∘ 𝒜.transition a (τ j))
          (pullbackPotential (c.potential (τ j)) (𝒜.transition a (τ j)) (SpinGaugeMonoid.frameChange (B.liftedTransition a (τ j))))) x := gc2.symm
    _ = transitionPotential (M.frame a) (𝒜.transition a (τ j)) (B.liftedTransition a (τ j)) (gaugeTransform (M.frame (τ j)) (chartGauge uN un j) (c.potential (τ j))) x :=
        gaugeTransform_congr (Filter.EventuallyEq.refl _ _) (hpg _ (contDiffOn_chartGauge hN hn j) hx).symm

theorem groupAction_gluedGauge_eq_positiveAction (hP : P.IsQuaternionicUnitary) (hr : 𝒜'.Refines 𝒜 τ) (hN : IsIsoFamily B B' τ uN) (hn : IsIsoFamily B B' τ un)
    (M : CompatibleMetric B) {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c) (a : Fin 𝒜.numCharts) (j : Fin 𝒜'.numCharts) {x : RealFourSpace}
    (hx : x ∈ chartTargetInterSource 𝒜 𝒜' a j) :
    P.groupAction (gluedGauge B 𝒜' τ uN un a x) (c.matterField a x) = P.positiveAction (B.liftedTransition a (τ j) x)
      (P.groupAction (chartGauge uN un j (𝒜.transition a (τ j) x)) (c.matterField (τ j) (𝒜.transition a (τ j) x))) := by
  have hK := gaugePart_liftedTransition_mem_unitary B (mem_overlap_of_mem_chartTargetInterSource hr hx)
  have hq : ∀ (g : GaugeAmbientAlgebra r s) (q : ℍ) (w : V), P.groupAction g (P.quaternionMul q w) = P.quaternionMul q (P.groupAction g w) := fun g q w => by
    have := congrArg (fun T : V →L[ℝ] V => T w) (hP.groupAction_commute_quaternionMul g q); simpa using this
  have hm : ∀ (g h : GaugeAmbientAlgebra r s) (w : V), P.groupAction g (P.groupAction h w) = P.groupAction (g * h) w := fun g h w => by
    rw [hP.groupAction_mul]; rfl
  rw [gluedGauge_eq_gaugeViaChart hr hN hn hx, hc.isSmoothSection.2 a (τ j) x (mem_overlap_of_mem_chartTargetInterSource hr hx)]
  simp only [gaugeViaChart, LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
  rw [hq, hm, show (B.liftedTransition a (τ j) x).2.2 = SpinGaugeMonoid.gaugePart (B.liftedTransition a (τ j)) x from rfl, mul_star_mul_cancel_of_mem_unitary hK, ← hm]

end GaugeGluingOnRefinement
end MonopoleEquations
