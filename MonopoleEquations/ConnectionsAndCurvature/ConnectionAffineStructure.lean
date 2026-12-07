import MonopoleEquations.ConnectionsAndCurvature.QuaternionActionIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations.SmoothSectionOperators
open MonopoleEquations

section
variable {E W W' Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] {s : Set E}
theorem contDiffOn_orthogonalSum_mk {f : E → W} {g : E → W'} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (f x, g x) : OrthogonalSum W W')) s :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.contDiff.comp_contDiffOn (hf.prodMk hg)
theorem contDiffOn_bilinear_apply (β : W →L[ℝ] W' →L[ℝ] Z) {f : E → W} {g : E → W'} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ (fun x => β (f x) (g x)) s :=
  (β.contDiff.comp_contDiffOn hf).clm_apply hg
end

theorem fieldStrength_congr_of_eventuallyEq {r s : ℕ} {e : Frame} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A' =ᶠ[𝓝 x] A) :
    fieldStrength e A' x = fieldStrength e A x := by
  have hx : A' x = A x := h.eq_of_nhds
  have hj : ∀ j, (fun y => A' y j) =ᶠ[𝓝 x] fun y => A y j := fun j =>
    h.mono fun y hy => congrArg (fun B : CotangentTensor (InfinitesimalGaugeAlgebra r s) => B j) hy
  simp only [fieldStrength, hx, Frame.directionalDeriv_congr (hj _)]

theorem chiralOperator_congr {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {e : Frame} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {x : RealFourSpace} (hA : A' x = A x)
    (hΦ : Φ' =ᶠ[𝓝 x] Φ) : P.chiralOperator e A' Φ' x = P.chiralOperator e A Φ x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, hA, hΦ.eq_of_nhds, Frame.directionalDeriv_congr hΦ]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem isMetricConnection_positiveSpinorConnection (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hT : ConnectionTransitionCovariance) {A} (hA : M.IsConnection A) :
    B.positiveActionCocycle.IsMetricConnection M.frameGeometry fun a => P.positiveSpinorConnection (M.frame a) (A a) where
  isMetricOn a := (hG.connections_isMetricOn hP (M.frame_isSmoothOn a) (hA.smooth a)).2.1
  isParallel_pullback a b := (hT.isParallel_pullback_spinor_adjoint hP (M.isTransition a b) (hA.eq_transitionPotential a b)).1

theorem isMetricConnection_negativeSpinorConnection (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hT : ConnectionTransitionCovariance) {A} (hA : M.IsConnection A) :
    B.negativeActionCocycle.IsMetricConnection M.frameGeometry fun a => P.negativeSpinorConnection (M.frame a) (A a) where
  isMetricOn a := (hG.connections_isMetricOn hP (M.frame_isSmoothOn a) (hA.smooth a)).2.2
  isParallel_pullback a b := (hT.isParallel_pullback_spinor_adjoint hP (M.isTransition a b) (hA.eq_transitionPotential a b)).2.1

theorem isMetricConnection_adjointConnection (hP : P.IsQuaternionicUnitary) (hG : GaugeConnectionIdentities) (hT : ConnectionTransitionCovariance) {A} (hA : M.IsConnection A) :
    B.adjointCocycle.IsMetricConnection M.frameGeometry fun a => MonopoleEquations.adjointConnection (A a) where
  isMetricOn a := (hG.adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).1
  isParallel_pullback a b := (hT.isParallel_pullback_spinor_adjoint hP (M.isTransition a b) (hA.eq_transitionPotential a b)).2.2

theorem isSmoothSection_sub_of_isConnection (hTC : TransitionGroupoidLaws) {A A'} (hA : M.IsConnection A) (hA' : M.IsConnection A') :
    (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection fun a x => A' a x - A a x :=
  ⟨fun a => (hA'.smooth a).sub (hA.smooth a), fun a b x hx => by
    show A' a x - A a x = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))
      (A' b (𝒜.transition a b x) - A b (𝒜.transition a b x))
    rw [hA'.eq_transitionPotential a b x hx, hA.eq_transitionPotential a b x hx]
    exact hTC.transitionPotential_sub _ _ _ _ _ _⟩

theorem isConnection_add (hTC : TransitionGroupoidLaws) {A u} (hA : M.IsConnection A) (hu : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection u) :
    M.IsConnection fun a x => A a x + u a x :=
  ⟨fun a => (hA.smooth a).add (hu.1 a), fun a b x hx => by
    have h := hTC.transitionPotential_sub (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (fun y => A b y + u b y) (A b) x
    simp only [add_sub_cancel_left] at h
    show A a x + u a x = _
    rw [hA.eq_transitionPotential a b x hx, hu.2 a b x hx]
    show _ + pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) (u b (𝒜.transition a b x)) = _
    rw [← h]
    abel⟩

theorem isConnection_congr (hAt : 𝒜.IsAdmissible) {A A'} (hA : M.IsConnection A) (h : 𝒜.EqOnTargets A' A) : M.IsConnection A' :=
  ⟨fun a => (hA.smooth a).congr (h a), fun a b x hx => by
    rw [h a (hAt.overlap_subset a b hx), hA.eq_transitionPotential a b x hx]
    have hy : A' b (𝒜.transition a b x) = A b (𝒜.transition a b x) := h b ((M.isTransition a b).isLocalIsometry.mapsTo hx)
    simp only [transitionPotential, gaugeTransform, pullbackPotential, hy]⟩

end MonopoleEquations.SmoothSectionOperators
