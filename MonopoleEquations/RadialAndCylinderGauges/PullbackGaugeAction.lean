import MonopoleEquations.RadialAndCylinderGauges.FieldEquationsPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FieldPullbackCovariance
open PlanarFieldEquations

theorem rotationLift_mem_unitary (hA : FrameChangeActionProperties) (a : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    rotationLift a h ∈ unitary (SpinGaugeMonoid 2 2) := hA.2.2.2.2.1 _ _ hh

theorem norm_quaternionExpJ_half (hA : FrameChangeActionProperties) (a : ℝ) : ‖quaternionExpJ (a / 2)‖ = 1 ∧ ‖quaternionExpJ (-a / 2)‖ = 1 := by
  have H := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary (P := bifundamentalDoubletFirstRep) bifundamentalDoubletFirstRep_isQuaternionicUnitary (rotationLift_mem_unitary hA a (one_mem _)))
  exact ⟨H.2.2.2.2.1, H.2.2.2.1⟩

theorem norm_positiveAction_rotationLift (hA : FrameChangeActionProperties) (a : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.positiveAction (rotationLift a h) v‖ = ‖v‖ :=
  ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary (P := bifundamentalDoubletFirstRep) bifundamentalDoubletFirstRep_isQuaternionicUnitary (rotationLift_mem_unitary hA a hh)).1 v

theorem couplingWeightedNormSq_selfDualTensorMap (hA : FrameChangeActionProperties) (a : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (t₀ t' : ℝ)
    (η : SelfDualTensor GaugeAlgebra) : couplingWeightedNormSq (doubletCouplings t₀ t') (selfDualTensorMap (quaternionExpJ (a / 2)) (InfinitesimalGaugeAlgebra.adjointAction h) η) = couplingWeightedNormSq (doubletCouplings t₀ t') η := by
  have H := (hA.1 (rotationLift (-a) h) 1 (rotationLift_mem_unitary hA _ hh) (one_mem _)).2.2.2.2.2.2.2.1 t₀ t'
    (WithLp.toLp 2 (η, 0))
  simpa [equationWeightedNormSq, equationSymmetryAction, rotationLift, neg_neg] using H

theorem doubletFirstDefect_positiveAction_rotationLift (hA : FrameChangeActionProperties) (a : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (t₀ t' : ℝ)
    (v : MatterSpace) : doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.positiveAction (rotationLift a h) v) = doubletFirstDefect t₀ t' v :=
  (hA.1 (rotationLift a h) 1 (rotationLift_mem_unitary hA _ hh) (one_mem _)).2.2.2.2.2.2.2.2 t₀ t' v

theorem fieldPullback_snd (ψ : ℂ → ℂ) (α : ℂ → ℝ) (h : GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    (fieldPullback ψ (fun z => rotationLift (α z) h) c z).snd = bifundamentalDoubletFirstRep.positiveAction (rotationLift (α z) h) (c (ψ z)).snd := by
  simp [fieldPullback, fieldSymmetryAction]

theorem contDiffOn_positiveSpinorConnection {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential 2 2}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => e.selfDualConnectionForm x i) U := contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i
  have h2 : ContDiffOn ℝ ∞ (fun x => A x i) U := (contDiffOn_piLp 2).1 hA i
  exact (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn h1).add (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn h2)

section
variable {U U' : Set ℂ} {m m' : WarpedMetric} {ψ : ℂ → ℂ} {α : ℂ → ℝ}

theorem defectDensity_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U') {z : ℂ} (hz : z ∈ U)
    (t₀ t' : ℝ) : planarDefectDensity t₀ t' m (fieldPullback ψ (fun z => rotationLift (α z) h) c) z = planarDefectDensity t₀ t' m' c (ψ z) := by
  have TK := isTransition_fiberwiseExtension hC hW hA hh
  have hpot : ∀ x ∈ planeComplexCoord ⁻¹' U, liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c) x =
      transitionPotential m.orthonormalFrame (fiberwiseExtension ψ) (frameChange α h) (liftedPotential c) x := fun x _ => liftedPotential_fieldPullback ψ α h m c x
  have Hpar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint bifundamentalDoubletFirstRep_isQuaternionicUnitary TK hpot).1
  have Hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel TK.isLocalIsometry Hpar
    (contDiffOn_positiveSpinorConnection (hW m' U' hC.isSmoothPositiveOn_target).1 (contDiffOn_liftedPotential hc)) (contDiffOn_liftedSpinor hc)
    (fun x _ => liftedSpinor_fieldPullback ψ α h c x) (complexEmbedding z) (complexEmbedding_mem_preimage hz)).1
  have Hf := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition TK (contDiffOn_liftedPotential hc) hpot (complexEmbedding z) (complexEmbedding_mem_preimage hz)).2.2.1
  rw [fiberwiseExtension_complexEmbedding] at Hcov Hf
  have hn := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (O := SpinGaugeMonoid.frameChange (frameChange α h) (complexEmbedding z))
    (κ := bifundamentalDoubletFirstRep.positiveAction (frameChange α h (complexEmbedding z))) (fun v => norm_leftRightMulCLM_quaternionExpJ_half _ v)
    (fun v => by rw [frameChange_complexEmbedding]; exact norm_positiveAction_rotationLift hA _ hh v)).1
  simp only [planarDefectDensity, Hcov, hn, Hf, fieldPullback_snd, norm_positiveAction_rotationLift hA _ hh, doubletFirstDefect_positiveAction_rotationLift hA _ hh, scalarCurvature_eq_of_conformalCoordChange hC hW hz, gaugePart_frameChange]
  rw [frameChange_complexEmbedding]
  simp only [rotationLift, couplingWeightedNormSq_selfDualTensorMap hA _ hh]

theorem groupAction_conj_positiveAction_rotationLift {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (a : ℝ) (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (h * g * star h) (bifundamentalDoubletFirstRep.positiveAction (rotationLift a h) v) = bifundamentalDoubletFirstRep.positiveAction (rotationLift a h) (bifundamentalDoubletFirstRep.groupAction g v) := by
  have hq := congrArg (fun L => L (bifundamentalDoubletFirstRep.groupAction h v)) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul (h * g * star h) (quaternionExpJ (-a / 2)))
  have hm := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul (h * g * star h) h)
  have hm2 := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul h g)
  simp only [ContinuousLinearMap.mul_apply] at hq hm hm2
  simp only [QuaternionicRepresentation.positiveAction, rotationLift, ContinuousLinearMap.mul_apply]
  rw [hq, ← hm, ← hm2, mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem hh, mul_one]

theorem gaugeAction_fieldPullback (hC : ConformalCoordChange U m U' m' ψ α) (hW : WarpedFrameFormulas) (hA : FrameChangeActionProperties) (hL : InvariantUnderFiberTranslations) {h : GaugeAmbientAlgebra 2 2}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (c : ℂ → FieldSpace) {z : ℂ} (hz : z ∈ U) (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge U' g) :
    planarGaugeAction m (fun y => h * g (ψ y) * star h) (fieldPullback ψ (fun z => rotationLift (α z) h) c) z =
      fieldPullback ψ (fun z => rotationLift (α z) h) (planarGaugeAction m' g c) z := by
  have TK := isTransition_fiberwiseExtension hC hW hA hh
  have he := (hW m U hC.isSmoothPositiveOn_source).1
  have he' := (hW m' U' hC.isSmoothPositiveOn_target).1
  have hg1 : ContDiffOn ℝ ∞ (fun x => g (planeComplexCoord x)) (planeComplexCoord ⁻¹' U') :=
    hg.contDiffOn.comp contDiff_complexCoord.contDiffOn fun x hx => hx
  have hG1 : ContDiffOn ℝ ∞ (fun x => h * g (ψ (planeComplexCoord x)) * star h) (planeComplexCoord ⁻¹' U) :=
    (contDiffOn_const.mul (hg.contDiffOn.comp ((contDiffOn_of_conformalCoordChange hC).comp contDiff_complexCoord.contDiffOn fun x hx => hx)
      fun x hx => hC.mapsTo hx)).mul contDiffOn_const
  have Tg := ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he' hg1 fun x hx => hg.mem_unitary _ hx)
  have TG := ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hG1 fun x hx =>
    mul_mem (mul_mem hh (hg.mem_unitary _ (hC.mapsTo hx))) (Unitary.star_mem hh))
  have c1 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp TG.1 TK).2 (liftedPotential c) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
  have c2 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp TK Tg.1).2 (liftedPotential c) (complexEmbedding z) (complexEmbedding_mem_preimage hz)
  have hk : (fun x => ((1 : ℍ), (1 : ℍ), h * g (ψ (planeComplexCoord x)) * star h) * frameChange α h (id x)) =
      fun x => frameChange α h x * ((1 : ℍ), (1 : ℍ), g (planeComplexCoord (fiberwiseExtension ψ x))) := by
    funext x
    simp only [frameChange, rotationLift, Prod.mk_mul_mk, one_mul, mul_one, id, complexCoord_fiberwiseExtension]
    rw [mul_assoc, Unitary.star_mul_self_of_mem hh, mul_one]
  rw [hk] at c1
  have hpot : liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c) = transitionPotential m.orthonormalFrame (fiberwiseExtension ψ) (frameChange α h) (liftedPotential c) :=
    funext (liftedPotential_fieldPullback ψ α h m c)
  have hgc : liftedPotential (planarGaugeAction m' g c) = transitionPotential m'.orthonormalFrame id (fun x => (1, 1, g (planeComplexCoord x))) (liftedPotential c) := by
    rw [Tg.2]; exact ((hL m' (fun _ => 0) c c (fun _ => 0) 0).2.2.2.2.2.2.1 g).symm
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · have r1 : (fieldPullback ψ (fun z => rotationLift (α z) h) (planarGaugeAction m' g c) z).ofLp.1 =
        liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) (planarGaugeAction m' g c)) (complexEmbedding z) := by
      simp only [liftedPotential, complexCoord_complexEmbedding]; rfl
    rw [r1, liftedPotential_fieldPullback, hgc, c2]
    change gaugeTransform m.orthonormalFrame (fun x => h * g (ψ (planeComplexCoord x)) * star h) (liftedPotential (fieldPullback ψ (fun z => rotationLift (α z) h) c))
        (complexEmbedding z) = _
    rw [hpot, ← TG.2, c1]
    rfl
  · change bifundamentalDoubletFirstRep.groupAction (h * g (ψ z) * star h) (fieldPullback ψ (fun z => rotationLift (α z) h) c z).snd =
      (fieldPullback ψ (fun z => rotationLift (α z) h) (planarGaugeAction m' g c) z).snd
    rw [fieldPullback_snd, fieldPullback_snd]
    exact groupAction_conj_positiveAction_rotationLift hh _ _ _

end
end FieldPullbackCovariance
end MonopoleEquations
