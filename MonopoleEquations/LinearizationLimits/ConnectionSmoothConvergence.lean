import MonopoleEquations.LinearizationLimits.OperatorSmoothConvergenceBasic
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OperatorSmoothConvergence
open SmoothLocalConvergenceGaugeFields ConnectionConvergence

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure LocalSmoothConvergence (l : Filter ι) (U : Set RealFourSpace) (e : ι → Frame) (e' : Frame) (A : ι → GaugePotential r s) (A' : GaugePotential r s)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  frame_tendsto : TendstoSmoothLocally l U e e'
  frame_isSmoothOn : e'.IsSmoothOn U
  gaugeTransformed_tendsto : TendstoSmoothLocally l U (fun n => gaugeTransform (e n) (g n) (A n)) A'
  eventuallyUnitaryLocally : EventuallyUnitaryLocally l g U
  eventually_isSmoothOn : ∀ᶠ n in l, (e n).IsSmoothOn U ∧ ContDiffOn ℝ ∞ (A n) U

variable {e : ι → Frame} {e' : Frame} {A : ι → GaugePotential r s} {A' : GaugePotential r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem LocalSmoothConvergence.exists_ball_eventually_smooth (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g) {x : RealFourSpace} (hx : x ∈ U) :
    ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g n) (ball x ρ) ∧
      (e n).IsSmoothOn (ball x ρ) ∧ ContDiffOn ℝ ∞ (A n) (ball x ρ) := by
  obtain ⟨ρ, hρ, hev⟩ := h.eventuallyUnitaryLocally x hx
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 h.frame_tendsto.isOpen x hx
  have hs : ball x (min ρ δ) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  have hs' : ball x (min ρ δ) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hb
  refine ⟨min ρ δ, lt_min hρ hδ, hs', (hev.and h.eventually_isSmoothOn).mono fun n hn => ⟨⟨hn.1.contDiffOn.mono hs,
    fun y hy => hn.1.mem_unitary y (hs hy)⟩, frame_isSmoothOn_mono hn.2.1 isOpen_ball hs', hn.2.2.mono hs'⟩⟩

theorem LocalSmoothConvergence.tendstoSmoothLocally_connection_fieldStrength (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g) :
    (∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => P.domainFiberConnection (e n) (gaugeTransform (e n) (g n) (A n)) x i)
      (fun x => P.domainFiberConnection e' A' x i)) ∧
    (∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => P.targetFiberConnection (e n) (gaugeTransform (e n) (g n) (A n)) x i)
      (fun x => P.targetFiberConnection e' A' x i)) ∧
    TendstoSmoothLocally (l : Filter ι) U (fun n => fieldStrength (e n) (gaugeTransform (e n) (g n) (A n))) (fieldStrength e' A') := by
  have hc := connectionContinuousDependence_of_uniformContDiffBound r s V P 0 hV ι l U e e' _ A' h.frame_isSmoothOn h.frame_tendsto h.gaugeTransformed_tendsto
  have : FiniteDimensional ℝ (DeformationDomainFiber r s V) := inferInstance
  have : FiniteDimensional ℝ (DeformationTargetFiber r s V) := inferInstance
  have : FiniteDimensional ℝ (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) := inferInstance
  have : FiniteDimensional ℝ (DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V) := inferInstance
  have : FiniteDimensional ℝ (Fin 4 → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) := inferInstance
  have : FiniteDimensional ℝ (Fin 4 → DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V) := inferInstance
  exact ⟨fun i => (hc.2.1.continuousLinearMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) i)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl),
    fun i => (hc.2.2.1.continuousLinearMap (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V) i)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl), hc.2.2.2.1⟩

theorem isTransition_gauge_and_transform_eq [Fact ConnectionTransitionCovariance] {e : Frame} {O : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn O)
    (hg : IsSmoothUnitaryOn g O) : IsTransition e O e O id (fun x => ((1 : ℍ), (1 : ℍ), g x)) ∧
      ∀ A : GaugePotential r s, transitionPotential e id (fun x => ((1 : ℍ), (1 : ℍ), g x)) A = gaugeTransform e g A :=
  (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary

theorem tendstoSmoothLocally_selfDualCurvature [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary)
    (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n x)) (selfDualFieldStrength (e n) (A n) x)) (selfDualFieldStrength e' A') := by
  refine tendstoSmoothLocally_congr_of_eventuallyEqOn ((h.tendstoSmoothLocally_connection_fieldStrength P hV).2.2.continuousLinearMap (selfDualComponents (InfinitesimalGaugeAlgebra r s))) (fun _ _ => rfl) fun x hx => ?_
  obtain ⟨ρ, hρ, -, hev⟩ := h.exists_ball_eventually_smooth hx
  refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
  obtain ⟨htr, hga⟩ := isTransition_gauge_and_transform_eq hn.2.1 hn.1
  exact ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := gaugeTransform (e n) (g n) (A n)) htr hn.2.2
    (fun z _ => by rw [hga]) y hy).2.1.symm

theorem differentiableAt_gaugeAction [Fact DeformationOperatorLocalCalculus] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) {O : Set RealFourSpace} (hO : IsOpen O)
    {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g O) {x : RealFourSpace} (hx : x ∈ O) :
    (∀ u : RealFourSpace → DeformationDomainFiber r s V, DifferentiableAt ℝ u x → DifferentiableAt ℝ (fun y => P.positiveGaugeAction (g y) (u y)) x) ∧
    ∀ u : RealFourSpace → DeformationTargetFiber r s V, DifferentiableAt ℝ u x → DifferentiableAt ℝ (fun y => P.negativeGaugeAction (g y) (u y)) x := by
  obtain ⟨Gp, Gm, hGp, hGm, -, -, hGpe, hGme⟩ := ((Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hV).2.2.2.2.2.2.2.1
  have hgx : DifferentiableAt ℝ g x := (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have := ((hGp.differentiable (by simp)).differentiableAt.comp x hgx).clm_apply hu
    simpa [hGpe] using this
  · have := ((hGm.differentiable (by simp)).differentiableAt.comp x hgx).clm_apply hu
    simpa [hGme] using this

end OperatorSmoothConvergence
end MonopoleEquations
