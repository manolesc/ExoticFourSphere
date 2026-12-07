import MonopoleEquations.LinearizationLimits.ConnectionSmoothConvergence
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OperatorSmoothConvergence
open SmoothLocalConvergenceGaugeFields ConnectionConvergence

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : ι → Frame} {e' : Frame} {A : ι → GaugePotential r s} {A' : GaugePotential r s} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem tendstoSmoothLocally_plusOperator [Fact DeformationOperatorLocalCalculus] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g)
    {u : ι → RealFourSpace → DeformationDomainFiber r s V} {u' : RealFourSpace → DeformationDomainFiber r s V} (hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (u n) U)
    (hu : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.positiveGaugeAction (g n x) (u n x)) u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.negativeGaugeAction (g n x) (P.unperturbedDeformationOperator (e n) (A n) (u n) x)) (P.unperturbedDeformationOperator e' A' u') := by
  have hD := (Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hV
  have hU := h.frame_tendsto.isOpen
  refine tendstoSmoothLocally_congr_of_eventuallyEqOn (tendstoSmoothLocally_firstOrderOperator h.frame_tendsto (h.tendstoSmoothLocally_connection_fieldStrength P hV).1 P.deformationSymbol hu) (fun x hx => hD.1 e' A' u' x
    ((hu.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))) fun x hx => ?_
  obtain ⟨ρ, hρ, hsub, hev⟩ := h.exists_ball_eventually_smooth hx
  refine ⟨ρ, hρ, (hev.and hsm).mono fun n hn y hy => ?_⟩
  obtain ⟨⟨hg, he, hA⟩, hun⟩ := hn
  have hud : DifferentiableAt ℝ (u n) y :=
    (hun.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsub hy))
  dsimp only
  rw [← ((hD.2.2.2.2.2.2.2.2 (e n) (ball x ρ) (A n) (g n) he hA hg y hy).1 (u n) hud).1]
  exact hD.1 _ _ _ y ((differentiableAt_gaugeAction P hV isOpen_ball hg.contDiffOn hy).1 _ hud)

theorem tendstoSmoothLocally_minusOperator [Fact DeformationOperatorLocalCalculus] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g)
    {u : ι → RealFourSpace → DeformationTargetFiber r s V} {u' : RealFourSpace → DeformationTargetFiber r s V} (hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (u n) U)
    (hu : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.negativeGaugeAction (g n x) (u n x)) u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.positiveGaugeAction (g n x) (P.adjointChiralCodiffOperator (e n) (A n) (u n) x)) (P.adjointChiralCodiffOperator e' A' u') := by
  have hD := (Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hV
  have hU := h.frame_tendsto.isOpen
  refine tendstoSmoothLocally_congr_of_eventuallyEqOn (tendstoSmoothLocally_firstOrderOperator h.frame_tendsto (h.tendstoSmoothLocally_connection_fieldStrength P hV).2.1 P.adjointDeformationSymbol hu).neg (fun x hx => hD.2.1 e' A' u' x
    ((hu.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx))) fun x hx => ?_
  obtain ⟨ρ, hρ, hsub, hev⟩ := h.exists_ball_eventually_smooth hx
  refine ⟨ρ, hρ, (hev.and hsm).mono fun n hn y hy => ?_⟩
  obtain ⟨⟨hg, he, hA⟩, hun⟩ := hn
  have hud : DifferentiableAt ℝ (u n) y :=
    (hun.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsub hy))
  dsimp only
  rw [← (hD.2.2.2.2.2.2.2.2 (e n) (ball x ρ) (A n) (g n) he hA hg y hy).2 (u n) hud]
  exact hD.2.1 _ _ _ y ((differentiableAt_gaugeAction P hV isOpen_ball hg.contDiffOn hy).2 _ hud)

theorem tendstoSmoothLocally_norm_covariantDeriv_sq [Fact DeformationOperatorLocalCalculus] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g)
    {u : ι → RealFourSpace → DeformationDomainFiber r s V} {u' : RealFourSpace → DeformationDomainFiber r s V} (hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (u n) U)
    (hu : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.positiveGaugeAction (g n x) (u n x)) u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ‖covariantDeriv (e n) (P.domainFiberConnection (e n) (A n)) (u n) x‖ ^ 2)
      (fun x => ‖covariantDeriv e' (P.domainFiberConnection e' A') u' x‖ ^ 2) := by
  have hD := (Fact.out : DeformationOperatorLocalCalculus) r s V P 0 hV
  have hU := h.frame_tendsto.isOpen
  have hc : TendstoSmoothLocally (l : Filter ι) U (fun n => covariantDeriv (e n) (P.domainFiberConnection (e n) (gaugeTransform (e n) (g n) (A n)))
      (fun x => P.positiveGaugeAction (g n x) (u n x))) (covariantDeriv e' (P.domainFiberConnection e' A') u') :=
    TendstoSmoothLocally.piLp hU fun i => (tendstoSmoothLocally_covariantDerivAlong h.frame_tendsto (h.tendstoSmoothLocally_connection_fieldStrength P hV).1 i hu).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
  refine tendstoSmoothLocally_congr_of_eventuallyEqOn hc.norm_sq (fun _ _ => rfl) fun x hx => ?_
  obtain ⟨ρ, hρ, hsub, hev⟩ := h.exists_ball_eventually_smooth hx
  refine ⟨ρ, hρ, (hev.and hsm).mono fun n hn y hy => ?_⟩
  obtain ⟨⟨hg, he, hA⟩, hun⟩ := hn
  have hud : DifferentiableAt ℝ (u n) y :=
    (hun.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hsub hy))
  have hcv := ((hD.2.2.2.2.2.2.2.2 (e n) (ball x ρ) (A n) (g n) he hA hg y hy).1 (u n) hud).2
  have hn := (hD.2.2.2.2.2.2.1 (g n y) (hg.mem_unitary y hy)).1
  dsimp only
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ‖covariantDerivAlong (e n) (P.domainFiberConnection (e n) (A n)) i (u n) y‖ ^ 2 = ‖covariantDerivAlong (e n)
    (P.domainFiberConnection (e n) (gaugeTransform (e n) (g n) (A n))) i (fun x => P.positiveGaugeAction (g n x) (u n x)) y‖ ^ 2
  rw [hcv i, hn]

theorem tendstoSmoothLocally_spinorOperator_and_adjoint [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary)
    (h : LocalSmoothConvergence (l : Filter ι) U e e' A A' g) {u : ι → RealFourSpace → V} {u' : RealFourSpace → V}
    (hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (u n) U)
    (hu : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.groupAction (g n x) (u n x)) u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.groupAction (g n x) (P.chiralOperator (e n) (A n) (u n) x)) (P.chiralOperator e' A' u') ∧
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.groupAction (g n x) (P.chiralOperatorAdjoint (e n) (A n) (u n) x)) (P.chiralOperatorAdjoint e' A' u') := by
  have key : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x ρ,
      P.groupAction (g n y) (P.chiralOperator (e n) (A n) (u n) y) =
        P.chiralOperator (e n) (gaugeTransform (e n) (g n) (A n)) (fun z => P.groupAction (g n z) (u n z)) y ∧
      P.groupAction (g n y) (P.chiralOperatorAdjoint (e n) (A n) (u n) y) =
        P.chiralOperatorAdjoint (e n) (gaugeTransform (e n) (g n) (A n)) (fun z => P.groupAction (g n z) (u n z)) y := by
    intro x hx
    obtain ⟨ρ, hρ, hsub, hev⟩ := h.exists_ball_eventually_smooth hx
    refine ⟨ρ, hρ, (hev.and hsm).mono fun n hn y hy => ?_⟩
    obtain ⟨⟨hg, he, hA⟩, hun⟩ := hn
    obtain ⟨htr, hga⟩ := isTransition_gauge_and_transform_eq he hg
    have hq := (Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := gaugeTransform (e n) (g n) (A n))
      (Φ := fun z => P.groupAction (g n z) (u n z)) hV htr hA (hun.mono hsub) (fun z _ => by rw [hga])
    refine ⟨?_, ?_⟩
    · rw [(hq.1 (fun z _ => (positiveAction_one_one_mk P hV _ _).symm) y hy).1, negativeAction_one_one_mk P hV]; rfl
    · rw [hq.2 (fun z _ => (negativeAction_one_one_mk P hV _ _).symm) y hy, positiveAction_one_one_mk P hV]; rfl
  refine ⟨tendstoSmoothLocally_congr_of_eventuallyEqOn (tendstoSmoothLocally_chiralOperator P h.frame_tendsto h.frame_isSmoothOn h.gaugeTransformed_tendsto hu) (fun _ _ => rfl) fun x hx => ?_,
    tendstoSmoothLocally_congr_of_eventuallyEqOn (tendstoSmoothLocally_chiralOperatorAdjoint P h.frame_tendsto h.frame_isSmoothOn h.gaugeTransformed_tendsto hu) (fun _ _ => rfl) fun x hx => ?_⟩ <;>
  · obtain ⟨ρ, hρ, hev⟩ := key x hx
    exact ⟨ρ, hρ, hev.mono fun n hn y hy => by simp only [hn y hy]⟩

theorem tendstoSmoothLocally_adjoint_scaledMomentMap [Fact FieldEquationTransitionCovariance] (P : QuaternionicRepresentation r s V) (hV : P.IsQuaternionicUnitary) (hU : IsOpen U)
    (hg : EventuallyUnitaryLocally (l : Filter ι) g U) {τ : ι → GaugeFactor r s → ℝ} {τ' : GaugeFactor r s → ℝ}
    (hτ : Tendsto τ (l : Filter ι) (𝓝 τ')) {Ψ : ι → RealFourSpace → V} {Ψ' : RealFourSpace → V}
    (hΨ : TendstoSmoothLocally (l : Filter ι) U (fun n x => P.groupAction (g n x) (Ψ n x)) Ψ') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g n x)) (P.scaledMomentMap (τ n) (Ψ n x) (Ψ n x)))
      (fun x => P.scaledMomentMap τ' (Ψ' x) (Ψ' x)) := by
  refine tendstoSmoothLocally_congr_of_eventuallyEqOn (tendstoSmoothLocally_scaledMomentMap P hU hτ hΨ hΨ) (fun _ _ => rfl) fun x hx => ?_
  obtain ⟨ρ, hρ, hev⟩ := hg x hx
  refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
  have := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hV (mk_one_one_mem_unitary (hn.mem_unitary y hy))).2.2.2.2.2.2.2 (τ n) (Ψ n y) (Ψ n y)
  rw [positiveAction_one_one_mk P hV] at this
  exact this.symm

end OperatorSmoothConvergence
end MonopoleEquations
