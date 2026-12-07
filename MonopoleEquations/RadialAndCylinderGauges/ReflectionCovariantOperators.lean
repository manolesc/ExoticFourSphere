import MonopoleEquations.RadialAndCylinderGauges.ReflectionLiftGaugeCovariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReflectionSymmetryActions
open PlanarFieldEquations

theorem firstOrderOperator_eq_principalSymbol {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) : covariantFirstOrderOperator e Γ γ u x = principalSymbol γ (covariantDeriv e Γ u x) := by
  simp [covariantFirstOrderOperator, principalSymbol, covariantDeriv, ContinuousLinearMap.sum_apply]

theorem contDiffOn_adjointConnection {r s : ℕ} {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U :=
  contDiffOn_pi.2 fun i => (InfinitesimalGaugeAlgebra.bracket (r := r) (s := s)).contDiff.comp_contDiffOn
    (show ContDiffOn ℝ ∞ (fun x => piLpProj (InfinitesimalGaugeAlgebra r s) i (A x)) U from
      (piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA)

theorem fieldSymmetryAction_eq (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    fieldSymmetryAction k v = WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst,
      bifundamentalDoubletFirstRep.positiveAction k v.snd) := rfl

theorem infinitesimalActionDual_positiveAction_reflectionLift [Fact FrameChangeActionProperties] (Φ φ : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalActionDual (bifundamentalDoubletFirstRep.positiveAction reflectionLift Φ) (bifundamentalDoubletFirstRep.positiveAction reflectionLift φ) = InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ) := by
  have h := congrArg (fun w => w.fst.fst)
    ((Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant (P := bifundamentalDoubletFirstRep) (k := reflectionLift) 1 Φ 0 φ QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary reflectionLift_mem_unitary)
  simp only [map_zero] at h
  simpa [QuaternionicRepresentation.zerothOrderDeformation] using h

section
variable [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hU : ∀ z ∈ U, negConj z ∈ U)
    (hinv : ∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z)
include hm hU hinv

theorem codiffSelfDualOperator_fieldPullback_negConj {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace}
    (hx : x ∈ planeComplexCoord ⁻¹' U) :
    codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c))) (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) v)) x =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 ∘L orthogonalSumFst _ _) (selfDualTensorMap reflectionLift.1 (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2) ∘L orthogonalSumSnd _ _)
        (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (reflectionFrameChange x)) := by
  have hT := isTransition_reflectionFrameChange hm hU hinv
  have he := ((Fact.out : WarpedFrameFormulas) m U hm).1
  have hpar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary hT (fun x _ => liftedPotential_fieldPullback m.orthonormalFrame c x)).2.2
  have hten := ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap hT.isLocalIsometry hpar).1
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hT.isLocalIsometry hten (contDiffOn_cotangentTensor he (contDiffOn_adjointConnection (contDiffOn_liftedPotential hc)))
    (contDiffOn_liftedPotential hv) (u := liftedPotential (fieldPullback negConj (fun _ => reflectionLift) v))
    (fun y _ => by rw [liftedPotential_fieldPullback m.orthonormalFrame v y, transitionPotential_const]; rfl) x hx).1
  have hn := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary reflectionLift_mem_unitary
  have hd := ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2) hn.2.2.2.1 hn.2.2.2.2.1).1
  rw [codiffSelfDualOperator, codiffSelfDualOperator, firstOrderOperator_eq_principalSymbol, firstOrderOperator_eq_principalSymbol, hcov]
  exact congrArg (fun L => L (covariantDeriv m.orthonormalFrame ((adjointConnection (liftedPotential c)).cotangentTensor m.orthonormalFrame) (liftedPotential v) (reflectionFrameChange x))) hd

theorem deformationOperator_fieldPullback_negConj {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace}
    (hx : x ∈ planeComplexCoord ⁻¹' U) (t : GaugeFactor 2 2 → ℝ) :
    let W' := bifundamentalDoubletFirstRep.deformationOperator t m.orthonormalFrame (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c)) (liftedSpinor (fieldPullback negConj (fun _ => reflectionLift) c))
      (fun y => fieldPullback negConj (fun _ => reflectionLift) v (planeComplexCoord y)) x
    let W := bifundamentalDoubletFirstRep.deformationOperator t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun y => v (planeComplexCoord y)) (reflectionFrameChange x)
    W'.fst.fst = InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 W.fst.fst ∧ W'.fst.snd = selfDualTensorMap reflectionLift.1 (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2) W.fst.snd ∧
      W'.snd = bifundamentalDoubletFirstRep.negativeAction reflectionLift W.snd := by
  intro W' W
  have hT := isTransition_reflectionFrameChange hm hU hinv
  have hdδ := codiffSelfDualOperator_fieldPullback_negConj hm hU hinv hc hv hx
  have hD := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary hT (contDiffOn_liftedPotential hc) (contDiffOn_liftedSpinor hv)
    (fun y _ => liftedPotential_fieldPullback m.orthonormalFrame c y)).1 (fun y _ => liftedSpinor_fieldPullback v y) x hx
  have hZ := (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant t (liftedSpinor c (reflectionFrameChange x)) (liftedPotential v (reflectionFrameChange x)) (liftedSpinor v (reflectionFrameChange x))
    QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary reflectionLift_mem_unitary
  have hu : fieldPullback negConj (fun _ => reflectionLift) v (planeComplexCoord x) = WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star reflectionLift.1) (star reflectionLift.2.1))
      (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2) (liftedPotential v (reflectionFrameChange x)), bifundamentalDoubletFirstRep.positiveAction reflectionLift (liftedSpinor v (reflectionFrameChange x))) := by
    simp only [fieldPullback, fieldSymmetryAction_eq, liftedPotential, liftedSpinor, complexCoord_reflectionFrameChange]
  have hW' : W' = WithLp.toLp 2 (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c)))
      (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) v)) x,
      bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c)) (liftedSpinor (fieldPullback negConj (fun _ => reflectionLift) v)) x) +
      bifundamentalDoubletFirstRep.zerothOrderDeformation t (bifundamentalDoubletFirstRep.positiveAction reflectionLift (liftedSpinor c (reflectionFrameChange x))) (WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star reflectionLift.1) (star reflectionLift.2.1))
      (InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2) (liftedPotential v (reflectionFrameChange x)), bifundamentalDoubletFirstRep.positiveAction reflectionLift (liftedSpinor v (reflectionFrameChange x)))) := by
    simp only [W', QuaternionicRepresentation.deformationOperator, liftedSpinor_fieldPullback, ← hu]; rfl
  have hW : W = WithLp.toLp 2 (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (reflectionFrameChange x),
      bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor v) (reflectionFrameChange x)) +
      bifundamentalDoubletFirstRep.zerothOrderDeformation t (liftedSpinor c (reflectionFrameChange x)) (WithLp.toLp 2 (liftedPotential v (reflectionFrameChange x), liftedSpinor v (reflectionFrameChange x))) := rfl
  rw [hW', hW, hZ, hdδ, hD.1]
  refine ⟨?_, ?_, ?_⟩ <;> simp [orthogonalSumProd, map_add]

end

end ReflectionSymmetryActions
end MonopoleEquations
