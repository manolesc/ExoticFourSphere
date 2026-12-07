import MonopoleEquations.ThinTubeGluing.SliceOperator
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions

theorem orthonormalFrame_single (y : RealFourSpace) (b : Fin 4) :
    branchedCoverMetric.orthonormalFrame y (EuclideanSpace.single b 1) = (branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord y) b) • EuclideanSpace.single b (1 : ℝ) := by
  ext j; by_cases h : j = b
  · subst h; simp [WarpedMetric.orthonormalFrame]
  · simp [WarpedMetric.orthonormalFrame, h]

theorem uPlaneComplementProjection_single {b : Fin 4} (hb : b = 1 ∨ b = 3) :
    uPlaneComplementProjection (EuclideanSpace.single b 1) = EuclideanSpace.single b (1 : ℝ) := by
  have : uPlaneProjection (EuclideanSpace.single b (1 : ℝ)) = 0 := by
    ext i; rw [uPlaneProjection_apply]; split_ifs with h
    · rcases hb with rfl | rfl <;> rcases h with rfl | rfl <;> simp
    · simp
  rw [uPlaneComplementProjection_apply, this, sub_zero]

theorem positiveAction_spinFrameChange_infinitesimalAction_comm (u : ℂ) (ξ : GaugeAlgebra) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u)) (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) =
    bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u)) v) := by
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  simp only [QuaternionicRepresentation.positiveAction, spinFrameChange, rotationLift, Prod.snd_star, star_one, hv.groupAction_one, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.one_apply]
  exact (QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply hv ξ _ v).symm

theorem sliceOperator_potentialPart_eq_adjoint_covariantDeriv [Fact CoverCoordinateDeckProperties] {ρ δ : ℝ} {u₀ : ℂ} {c : RealFourSpace → FieldSpace} (hc : ContDiffOn ℝ ∞ c (tube ρ))
    (hN : IsRadialSliceGauge ρ δ u₀ c) {x : RealFourSpace} (hx : basePointShift (complexEmbedding u₀) x ∈ tube ρ) {b : Fin 4} (hb : b = 1 ∨ b = 3) :
    sliceOperator (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u₀)) (spinorPart c (basePointShift (complexEmbedding u₀) x))) (potentialPart c (basePointShift (complexEmbedding u₀) x) b) =
      ContinuousLinearMap.adjoint infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u₀))
        (covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) b (spinorPart c) (basePointShift (complexEmbedding u₀) x))) := by
  set w₀ := complexEmbedding u₀
  set y := basePointShift w₀ x
  set K := bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u₀))
  have hK : ∀ z v, toZetaFrame (basePointShift w₀ z) v = K v := fun z v => by
    show bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (PlanarFieldEquations.planeComplexCoord (basePointShift w₀ z)))) v = K v
    rw [show PlanarFieldEquations.planeComplexCoord (basePointShift w₀ z) = u₀ from complexCoord_basePointShift_complexEmbedding u₀ z]
  have h0 : ∀ z, ContinuousLinearMap.adjoint infinitesimalOrbitMap (K (spinorPart c (basePointShift w₀ z)) - firstRepBasePointAtOne) = 0 := by
    intro z
    rw [← hK z]
    have := (hN.mem_normalSlice_and_norm_le (z 1) (z 3)).1
    rw [← basePointShift_complexEmbedding] at this
    exact adjoint_infinitesimalOrbitMap_eq_zero_of_mem_normalSlice this
  have hΦ : ContDiffOn ℝ ∞ (spinorPart c) (tube ρ) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hd : DifferentiableAt ℝ (spinorPart c) y :=
    (hΦ.contDiffAt ((isOpen_tube ρ).mem_nhds hx)).differentiableAt (by simp)
  have hF : HasFDerivAt (fun z => ContinuousLinearMap.adjoint infinitesimalOrbitMap (K (spinorPart c (basePointShift w₀ z)) - firstRepBasePointAtOne))
      ((ContinuousLinearMap.adjoint infinitesimalOrbitMap).comp (K.comp ((fderiv ℝ (spinorPart c) y).comp uPlaneComplementProjection))) x := by
    have h1 := hd.hasFDerivAt.comp x (hasFDerivAt_basePointShift w₀ x)
    have h2 := (K.hasFDerivAt.comp x h1).sub_const firstRepBasePointAtOne
    exact (ContinuousLinearMap.adjoint infinitesimalOrbitMap).hasFDerivAt.comp x h2
  have hz : fderiv ℝ (fun z => ContinuousLinearMap.adjoint infinitesimalOrbitMap (K (spinorPart c (basePointShift w₀ z)) - firstRepBasePointAtOne)) x = 0 := by
    have : (fun z => ContinuousLinearMap.adjoint infinitesimalOrbitMap (K (spinorPart c (basePointShift w₀ z)) - firstRepBasePointAtOne)) = fun _ => 0 :=
      funext h0
    rw [this]; exact fderiv_const_apply _
  have h3 : ContinuousLinearMap.adjoint infinitesimalOrbitMap (K (fderiv ℝ (spinorPart c) y (EuclideanSpace.single b 1))) = 0 := by
    have := congrArg (fun L : RealFourSpace →L[ℝ] GaugeAlgebra => L (EuclideanSpace.single b 1)) (hF.fderiv.symm.trans hz)
    simpa [uPlaneComplementProjection_single hb] using this
  have h4 : covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) b (spinorPart c) y =
      (branchedCoverMetric.frameScales (PlanarFieldEquations.planeComplexCoord y) b) • fderiv ℝ (spinorPart c) y (EuclideanSpace.single b 1) +
        bifundamentalDoubletFirstRep.infinitesimalAction (potentialPart c y b) (spinorPart c y) := by
    simp only [covariantDerivAlong, QuaternionicRepresentation.gaugeConnection, Frame.directionalDeriv, Frame.basisVector, orthonormalFrame_single, map_smul]
  rw [h4, map_add, map_add, map_smul, map_smul, h3, smul_zero, zero_add, positiveAction_spinFrameChange_infinitesimalAction_comm]
  rfl

theorem uniformContDiffBound_of_sliceOperator_eq [Fact FreeActionNearOrbit] {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {k : ℕ} {δN : ℝ}
    (hδN : 0 < δN) (hlow : ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖)
    {ψ : ι → RealFourSpace → MatterSpace} {a β : ι → RealFourSpace → GaugeAlgebra} (hψ : UniformContDiffBound l (fun _ => U) k ψ)
    (hβ : UniformContDiffBound l (fun _ => U) k β)
    (hev : ∀ᶠ n in l, ∀ x ∈ U, ‖ψ n x - firstRepBasePointAtOne‖ ≤ sliceRadius δN ∧ sliceOperator (ψ n x) (a n x) = β n x) :
    UniformContDiffBound l (fun _ => U) k a := by
  have hs := sliceRadius_pos hδN
  obtain ⟨Cb, hCb⟩ := hβ
  have hpair : UniformContDiffBound l (fun _ => U) k fun n x => (ψ n x, β n x) :=
    ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace MatterSpace GaugeAlgebra GaugeAlgebra l (fun _ => U)).2.2.2.2.2.1 k ψ β hψ ⟨Cb, hCb⟩
  have hK : IsCompact (closedBall firstRepBasePointAtOne (sliceRadius δN) ×ˢ closedBall (0 : GaugeAlgebra) Cb) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKO : closedBall firstRepBasePointAtOne (sliceRadius δN) ×ˢ closedBall (0 : GaugeAlgebra) Cb ⊆ ball firstRepBasePointAtOne (2 * sliceRadius δN) ×ˢ univ :=
    fun p hp => ⟨closedBall_subset_ball (by linarith) hp.1, mem_univ _⟩
  have hO : IsOpen (ball firstRepBasePointAtOne (2 * sliceRadius δN) ×ˢ (univ : Set GaugeAlgebra)) := isOpen_ball.prod isOpen_univ
  have h := ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (MatterSpace × GaugeAlgebra) GaugeAlgebra l (fun _ => U) k
    (fun n x => (ψ n x, β n x))).2.1 _ _ sliceSolution hO hK hKO (contDiffOn_sliceSolution hδN hlow) hpair (by
      filter_upwards [hev, hCb] with n hn hb x hx
      exact ⟨by simpa [dist_eq_norm] using (hn x hx).1,
        by simpa using hb.2.2 0 (Nat.zero_le _) x hx⟩)
  refine uniformContDiffBound_congr h ?_
  filter_upwards [hev] with n hn x hx
  simp only
  rw [← (hn x hx).2, sliceSolution_sliceOperator_apply hδN hlow (by linarith [(hn x hx).1])]

end NormalFormSliceJets
end MonopoleEquations
