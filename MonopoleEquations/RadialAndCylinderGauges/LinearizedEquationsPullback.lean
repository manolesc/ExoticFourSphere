import MonopoleEquations.RadialAndCylinderGauges.PullbackGaugeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FieldPullbackCovariance
open PlanarFieldEquations

theorem liftedPotential_fieldPullback_eq_cotangentTensorMap (ψ : ℂ → ℂ) (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (x : RealFourSpace) :
    liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c) x =
      pullbackTensorMap (SpinGaugeMonoid.frameChange (frameChange α h) x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (frameChange α h) x)) (liftedPotential c (fiberwiseExtension ψ x)) := by
  simp [liftedPotential, fieldPullback, fieldSymmetryAction, complexCoord_fiberwiseExtension, frameChange, SpinGaugeMonoid.frameChange, SpinGaugeMonoid.gaugePart]

theorem firstOrderOperator_eq_principalSymbol_covariantDeriv {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W)
    (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) : covariantFirstOrderOperator e Γ γ u x = principalSymbol γ (covariantDeriv e Γ u x) := by
  simp [covariantFirstOrderOperator, principalSymbol, covariantDeriv]

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} {A : GaugePotential 2 2} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U :=
  contDiffOn_pi.2 fun i => (InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra).contDiff.comp_contDiffOn ((contDiffOn_piLp 2).1 hA i)

section
variable {U U' : Set ℂ} {m m' : WarpedMetric} {ψ : ℂ → ℂ} {α : ℂ → ℝ}

theorem codiffSelfDualOperator_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') (hv : ContDiffOn ℝ ∞ v U')
    {x : RealFourSpace} (hx : x ∈ planeComplexCoord ⁻¹' U) :
    codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c))) (liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) v)) x =
      orthogonalSumProd (InfinitesimalGaugeAlgebra.adjointAction h ∘L orthogonalSumFst _ _) (selfDualTensorMap (frameChange α h x).1 (InfinitesimalGaugeAlgebra.adjointAction h) ∘L orthogonalSumSnd _ _)
        (codiffSelfDualOperator m'.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (fiberwiseExtension ψ x)) := by
  have TK := isTransition_fiberwiseExtension hC hW hA hh
  have he' := (hW m' U' hC.isSmoothPositiveOn_target).1
  have hpot : ∀ x ∈ planeComplexCoord ⁻¹' U, liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c) x =
      transitionPotential m.orthonormalFrame (fiberwiseExtension ψ) (frameChange α h) (liftedPotential c) x := fun x _ => liftedPotential_fieldPullback ψ α h m c x
  have Hpar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint bifundamentalDoubletFirstRep_isQuaternionicUnitary TK hpot).2.2
  have Hten := ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap TK.isLocalIsometry Hpar).1
  have Hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel TK.isLocalIsometry Hten (contDiffOn_cotangentTensor he' (contDiffOn_adjointConnection (contDiffOn_liftedPotential hc)))
    (contDiffOn_liftedPotential hv) (fun x _ => liftedPotential_fieldPullback_eq_cotangentTensorMap ψ α h v x) x hx).1
  have hn := norm_quaternionExpJ_half hA (α (planeComplexCoord x))
  have Hd := congrArg (fun L => L (covariantDeriv m'.orthonormalFrame ((adjointConnection (liftedPotential c)).cotangentTensor m'.orthonormalFrame) (liftedPotential v) (fiberwiseExtension ψ x)))
    ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant (W := GaugeAlgebra) (W' := GaugeAlgebra) (p := (frameChange α h x).1) (q := (frameChange α h x).2.1)
      (InfinitesimalGaugeAlgebra.adjointAction h) hn.2 hn.1).1
  simp only [gaugePart_frameChange] at Hcov
  simp only [codiffSelfDualOperator, firstOrderOperator_eq_principalSymbol_covariantDeriv, Hcov]
  exact Hd

theorem chiralOperator_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') (hv : ContDiffOn ℝ ∞ v U')
    {x : RealFourSpace} (hx : x ∈ planeComplexCoord ⁻¹' U) :
    bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c)) (liftedSpinor (fieldPullback ψ (fun z => rotationLift (α z) h) v)) x =
      bifundamentalDoubletFirstRep.negativeAction (frameChange α h x) (bifundamentalDoubletFirstRep.chiralOperator m'.orthonormalFrame (liftedPotential c) (liftedSpinor v) (fiberwiseExtension ψ x)) :=
  (((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition bifundamentalDoubletFirstRep_isQuaternionicUnitary (isTransition_fiberwiseExtension hC hW hA hh) (contDiffOn_liftedPotential hc) (contDiffOn_liftedSpinor hv)
    (fun x _ => liftedPotential_fieldPullback ψ α h m c x)).1 (fun x _ => liftedSpinor_fieldPullback ψ α h v x) x hx).1

theorem deformationOperator_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') (hv : ContDiffOn ℝ ∞ v U')
    (t : GaugeFactor 2 2 → ℝ) {x : RealFourSpace} (hx : x ∈ planeComplexCoord ⁻¹' U) :
    bifundamentalDoubletFirstRep.deformationOperator t m.orthonormalFrame (liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c)) (liftedSpinor (fieldPullback ψ (fun z => rotationLift (α z) h) c))
      (fun y => fieldPullback ψ (fun z => rotationLift (α z) h) v (planeComplexCoord y)) x =
    WithLp.toLp 2 (WithLp.toLp 2 (InfinitesimalGaugeAlgebra.adjointAction h (bifundamentalDoubletFirstRep.deformationOperator t m'.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun y => v (planeComplexCoord y)) (fiberwiseExtension ψ x)).fst.fst,
      selfDualTensorMap (frameChange α h x).1 (InfinitesimalGaugeAlgebra.adjointAction h) (bifundamentalDoubletFirstRep.deformationOperator t m'.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun y => v (planeComplexCoord y)) (fiberwiseExtension ψ x)).fst.snd),
      bifundamentalDoubletFirstRep.negativeAction (frameChange α h x) (bifundamentalDoubletFirstRep.deformationOperator t m'.orthonormalFrame (liftedPotential c) (liftedSpinor c) (fun y => v (planeComplexCoord y)) (fiberwiseExtension ψ x)).snd) := by
  have e1 : (fun y => (fieldPullback ψ (fun z => rotationLift (α z) h) v (planeComplexCoord y)).fst) = liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) v) := rfl
  have e2 : (fun y => (fieldPullback ψ (fun z => rotationLift (α z) h) v (planeComplexCoord y)).snd) = liftedSpinor (fieldPullback ψ (fun z => rotationLift (α z) h) v) := rfl
  have e1' : (fun y => (v (planeComplexCoord y)).fst) = liftedPotential v := rfl
  have e2' : (fun y => (v (planeComplexCoord y)).snd) = liftedSpinor v := rfl
  have hu : fieldPullback ψ (fun z => rotationLift (α z) h) v (planeComplexCoord x) = WithLp.toLp 2
      (pullbackTensorMap (leftRightMulCLM (star (frameChange α h x).1) (star (frameChange α h x).2.1)) (InfinitesimalGaugeAlgebra.adjointAction (frameChange α h x).2.2) (v (planeComplexCoord (fiberwiseExtension ψ x))).fst,
        bifundamentalDoubletFirstRep.positiveAction (frameChange α h x) (v (planeComplexCoord (fiberwiseExtension ψ x))).snd) := by
    simp [fieldPullback, fieldSymmetryAction, complexCoord_fiberwiseExtension, frameChange]; rfl
  have Z := (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant (P := bifundamentalDoubletFirstRep) t (liftedSpinor c (fiberwiseExtension ψ x)) (v (planeComplexCoord (fiberwiseExtension ψ x))).fst
    (v (planeComplexCoord (fiberwiseExtension ψ x))).snd bifundamentalDoubletFirstRep_isQuaternionicUnitary (rotationLift_mem_unitary hA (α (planeComplexCoord x)) hh)
  simp only [QuaternionicRepresentation.deformationOperator, e1, e2, e1', e2']
  rw [codiffSelfDualOperator_fieldPullback hC hW hA hh hc hv hx, chiralOperator_fieldPullback hC hW hA hh hc hv hx, hu, liftedSpinor_fieldPullback]
  have eta : WithLp.toLp 2 ((v (planeComplexCoord (fiberwiseExtension ψ x))).fst, (v (planeComplexCoord (fiberwiseExtension ψ x))).snd) = v (planeComplexCoord (fiberwiseExtension ψ x)) := rfl
  rw [eta] at Z
  simp only [frameChange] at Z ⊢
  rw [Z]
  simp only [rotationLift]
  apply WithLp.ofLp_injective
  simp [map_add, orthogonalSumProd]
  rw [← WithLp.toLp_add, Prod.mk_add_mk]

theorem linearizedEquations_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') (hv : ContDiffOn ℝ ∞ v U')
    (t : GaugeFactor 2 2 → ℝ) {z : ℂ} (hz : z ∈ U) :
    linearizedEquations t m (fieldPullback ψ (fun z => rotationLift (α z) h) c) (fieldPullback ψ (fun z => rotationLift (α z) h) v) z =
      equationSymmetryAction (rotationLift (α z) h) (linearizedEquations t m' c v (ψ z)) := by
  simp only [linearizedEquations]
  rw [deformationOperator_fieldPullback hC hW hA hh hc hv t (complexEmbedding_mem_preimage hz), fiberwiseExtension_complexEmbedding, frameChange_complexEmbedding]
  rfl

theorem gaugeFixingCondition_fieldPullback_eq_adjointAction (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c v : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') (hv : ContDiffOn ℝ ∞ v U')
    (t : GaugeFactor 2 2 → ℝ) {z : ℂ} (hz : z ∈ U) :
    gaugeFixingCondition t m (fieldPullback ψ (fun z => rotationLift (α z) h) c) (fieldPullback ψ (fun z => rotationLift (α z) h) v) z =
      InfinitesimalGaugeAlgebra.adjointAction h (gaugeFixingCondition t m' c v (ψ z)) := by
  simp only [gaugeFixingCondition]
  rw [codiffSelfDualOperator_fieldPullback hC hW hA hh hc hv (complexEmbedding_mem_preimage hz), fiberwiseExtension_complexEmbedding, fieldPullback_snd, fieldPullback_snd]
  have hp := (norm_quaternionExpJ_half hA (α z)).2
  have hm := MonopoleEquations.SymbolEquivarianceCoefficients.infinitesimalActionDual_quaternionMul_groupAction (P := bifundamentalDoubletFirstRep) bifundamentalDoubletFirstRep_isQuaternionicUnitary hh hp (c (ψ z)).snd (v (ψ z)).snd
  have e : ∀ w, bifundamentalDoubletFirstRep.positiveAction (rotationLift (α z) h) w = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-α z / 2)) (bifundamentalDoubletFirstRep.groupAction h w) := fun w => rfl
  rw [e, e, hm, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
  simp [orthogonalSumProd, map_sub, map_smul]

end
end FieldPullbackCovariance
end MonopoleEquations
