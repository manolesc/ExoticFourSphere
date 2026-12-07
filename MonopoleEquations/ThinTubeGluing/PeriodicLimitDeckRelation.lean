import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicLimitSolution

def screwFrameRotation : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star (quaternionExpJ (-thirdTurnAngle / 2))) (star (quaternionExpJ (thirdTurnAngle / 2)))

theorem cotangentTensorMap_adjointAction (g : GaugeAmbientAlgebra 2 2) (w : CotangentTensor GaugeAlgebra) :
    pullbackTensorMap screwFrameRotation (InfinitesimalGaugeAlgebra.adjointAction g) w = pullbackTensorMap screwFrameRotation (ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction g (w i)) := by
  ext j
  simp [pullbackTensorMap]

theorem gaugeTransform_eqOn_of_eqOn (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : EqOn g g' U)
    (A : GaugePotential 2 2) : EqOn (gaugeTransform e g A) (gaugeTransform e g' A) U := by
  intro x hx
  have h1 : g =ᶠ[𝓝 x] g' := Filter.eventually_of_mem (hU.mem_nhds hx) hg
  simp only [gaugeTransform, Frame.directionalDeriv, h1.fderiv_eq, hg hx]

theorem gaugeTransform_apply_congr_right (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {A A' : GaugePotential 2 2} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by simp only [gaugeTransform, h]

theorem gaugeTransform_const_apply (e : Frame) (h : GaugeAmbientAlgebra 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) :
    gaugeTransform e (fun _ => h) A x = WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction h (A x i) := by
  simp [gaugeTransform, Frame.directionalDeriv]

theorem isSmoothUnitaryOn_comp {U : Set RealFourSpace} {G : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G U) {ψ : RealFourSpace → RealFourSpace}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hm : MapsTo ψ U U) : IsSmoothUnitaryOn (fun x => G (ψ x)) U :=
  ⟨hG.contDiffOn.comp hψ hm, fun x hx => hG.mem_unitary _ (hm hx)⟩

theorem potentialPart_eqOn_gaugeTransform_pullback {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} (hbg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hc : ContDiffOn ℝ ∞ c (tube ρ)) (hX : IsDeckEquivariantField L ρ h c) (hN : IsPeriodicNormalForm L ρ h c G a) :
    IsSmoothUnitaryOn a (tube ρ) ∧ EqOn (potentialPart (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c))
      (gaugeTransform branchedCoverMetric.orthonormalFrame a (pullbackPotential (potentialPart (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c)) L.screwMotion (fun _ => screwFrameRotation))) (tube ρ) := by
  have hGC : CurvatureGaugeCovariant := Fact.out
  have hPC : FieldStrengthPullbackNaturality := Fact.out
  have hI := hbg.isTransition_screw.isLocalIsometry
  have hU : IsOpen (tube ρ) := hI.source_smoothOn.isOpen
  have hmaps : MapsTo L.screwMotion (tube ρ) (tube ρ) := hI.mapsTo
  have hA : ContDiffOn ℝ ∞ (potentialPart c) (tube ρ) := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hGs := hN.isSmoothUnitaryOn
  have hGz : IsSmoothUnitaryOn (fun x => G (L.screwMotion x)) (tube ρ) := isSmoothUnitaryOn_comp hGs hI.contDiffOn hmaps
  have hcH : IsSmoothUnitaryOn (fun _ : RealFourSpace => h) (tube ρ) := ⟨contDiffOn_const, fun _ _ => hh⟩
  have hstar : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) := by
    have : (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) = fun g => GaugeAlgebraBracketFormulas.starCLM g := by funext g; rw [GaugeAlgebraBracketFormulas.starCLM_apply]
    rw [this]; exact GaugeAlgebraBracketFormulas.starCLM.contDiff
  have ha : IsSmoothUnitaryOn a (tube ρ) := by
    refine ⟨?_, ?_⟩
    · refine ContDiffOn.congr ?_ hN.transition_eq_mul_mul_star_screwMotion
      exact (hGs.contDiffOn.mul contDiffOn_const).mul (hstar.comp_contDiffOn hGz.contDiffOn)
    · intro x hx
      rw [hN.transition_eq_mul_mul_star_screwMotion x hx]
      exact mul_mem (mul_mem (hGs.mem_unitary x hx) hh) (Unitary.star_mem (hGz.mem_unitary x hx))
  refine ⟨ha, ?_⟩
  have heq : ∀ x ∈ tube ρ, fderiv ℝ L.screwMotion x ∘L branchedCoverMetric.orthonormalFrame x = branchedCoverMetric.orthonormalFrame (L.screwMotion x) ∘L (fun _ => screwFrameRotation) x := hI.fderiv_comp_frame_eq
  obtain ⟨hBsm, -, -, hpg⟩ := hPC 2 2 branchedCoverMetric.orthonormalFrame branchedCoverMetric.orthonormalFrame (tube ρ) (tube ρ) L.screwMotion (fun _ => screwFrameRotation) (potentialPart c) hI.source_smoothOn hI.target_smoothOn
    hI.contDiffOn hmaps heq hA
  set B := pullbackPotential (potentialPart c) L.screwMotion (fun _ => screwFrameRotation) with hB
  obtain ⟨-, -, -, hcompB, -⟩ := hGC 2 2 branchedCoverMetric.orthonormalFrame (tube ρ) B (fun x => G (L.screwMotion x)) hI.source_smoothOn hBsm hGz
  obtain ⟨-, -, -, hcompB', -⟩ := hGC 2 2 branchedCoverMetric.orthonormalFrame (tube ρ) B (fun _ => h) hI.source_smoothOn hBsm hcH
  have hGB : ContDiffOn ℝ ∞ (gaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => h) B) (tube ρ) := (hGC 2 2 branchedCoverMetric.orthonormalFrame (tube ρ) B _ hI.source_smoothOn hBsm hcH).1
  intro x hx
  have s1 : ∀ y ∈ tube ρ, potentialPart c y = pullbackPotential (gaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => h) (potentialPart c)) L.screwMotion (fun _ => screwFrameRotation) y := by
    intro y hy
    have e1 := congrArg WithLp.fst (hX y hy).1
    show (c y).fst = _
    rw [e1]
    show pullbackTensorMap screwFrameRotation (InfinitesimalGaugeAlgebra.adjointAction h) (c (L.screwMotion y)).fst = pullbackTensorMap screwFrameRotation (ContinuousLinearMap.id ℝ _) _
    rw [cotangentTensorMap_adjointAction, gaugeTransform_const_apply]
    rfl
  have s2 := hpg (fun _ => h) contDiffOn_const hx
  have s3 := hpg G hGs.contDiffOn hx
  have s4 := hcompB a ha hx
  have hprod : EqOn (fun y => a y * G (L.screwMotion y)) (fun y => G y * h) (tube ρ) := by
    intro y hy
    simp only
    rw [hN.transition_eq_mul_mul_star_screwMotion y hy, mul_assoc, Unitary.star_mul_self_of_mem (hGz.mem_unitary y hy), mul_one]
  have s5 := gaugeTransform_eqOn_of_eqOn branchedCoverMetric.orthonormalFrame hU hprod B hx
  have hcomp_symm := (hcompB' G hGs hx).symm
  have s7 : gaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => h) B x = potentialPart c x := by
    rw [s1 x hx]; exact s2.symm
  show gaugeTransform branchedCoverMetric.orthonormalFrame G (potentialPart c) x = gaugeTransform branchedCoverMetric.orthonormalFrame a (pullbackPotential (gaugeTransform branchedCoverMetric.orthonormalFrame G (potentialPart c)) L.screwMotion fun _ => screwFrameRotation) x
  calc gaugeTransform branchedCoverMetric.orthonormalFrame G (potentialPart c) x = gaugeTransform branchedCoverMetric.orthonormalFrame G (gaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => h) B) x :=
        gaugeTransform_apply_congr_right branchedCoverMetric.orthonormalFrame G s7.symm
    _ = gaugeTransform branchedCoverMetric.orthonormalFrame (fun x => G x * h) B x := hcomp_symm.symm
    _ = gaugeTransform branchedCoverMetric.orthonormalFrame (fun y => a y * G (L.screwMotion y)) B x := s5.symm
    _ = gaugeTransform branchedCoverMetric.orthonormalFrame a (gaugeTransform branchedCoverMetric.orthonormalFrame (fun x => G (L.screwMotion x)) B) x := s4.symm
    _ = _ := gaugeTransform_apply_congr_right branchedCoverMetric.orthonormalFrame a s3.symm

theorem snd_fieldGaugeTransform_eq_rotation_screwMotion {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} (hbg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) (hX : IsDeckEquivariantField L ρ h c) (hN : IsPeriodicNormalForm L ρ h c G a)
    (x : RealFourSpace) (hx : x ∈ tube ρ) :
    (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x).snd = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (a x)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c (L.screwMotion x)).snd := by
  have hv : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  have hmaps : MapsTo L.screwMotion (tube ρ) (tube ρ) := hbg.isTransition_screw.isLocalIsometry.mapsTo
  have hu := hN.isSmoothUnitaryOn.mem_unitary _ (hmaps hx)
  have e1 := congrArg WithLp.snd (hX x hx).1
  show bifundamentalDoubletFirstRep.groupAction (G x) (c x).snd =
    bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-thirdTurnAngle / 2)) (bifundamentalDoubletFirstRep.groupAction (a x) (bifundamentalDoubletFirstRep.groupAction (G (L.screwMotion x)) (c (L.screwMotion x)).snd))
  rw [e1]
  show bifundamentalDoubletFirstRep.groupAction (G x) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-thirdTurnAngle / 2)) (bifundamentalDoubletFirstRep.groupAction h (c (L.screwMotion x)).snd)) = _
  have hprod : a x * G (L.screwMotion x) = G x * h := by
    rw [hN.transition_eq_mul_mul_star_screwMotion x hx, mul_assoc, Unitary.star_mul_self_of_mem hu, mul_one]
  rw [← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction (a x)), ← hv.groupAction_mul, hprod, hv.groupAction_mul,
    ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction (G x)), hv.groupAction_commute_quaternionMul,
    ContinuousLinearMap.mul_apply]

def deckRelationRightSide (e : Frame) (x : RealFourSpace) (p : GaugeAmbientAlgebra 2 2 × FieldSpace × (RealFourSpace →L[ℝ] GaugeAmbientAlgebra 2 2)) : FieldSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i => InfinitesimalGaugeAlgebra.adjointAction p.1 (pullbackTensorMap screwFrameRotation (ContinuousLinearMap.id ℝ GaugeAlgebra) p.2.1.fst i) -
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (p.2.2 (e.basisVector i x) * star p.1)), bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle p.1) p.2.1.snd)

theorem fieldGaugeTransform_eq_deckRelationRightSide {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    {G a : RealFourSpace → GaugeAmbientAlgebra 2 2} (hbg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hc : ContDiffOn ℝ ∞ c (tube ρ)) (hX : IsDeckEquivariantField L ρ h c) (hN : IsPeriodicNormalForm L ρ h c G a) (x : RealFourSpace) (hx : x ∈ tube ρ) :
    fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c x = deckRelationRightSide branchedCoverMetric.orthonormalFrame x (a x, fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c (L.screwMotion x), fderiv ℝ a x) := by
  obtain ⟨-, hpot⟩ := potentialPart_eqOn_gaugeTransform_pullback hbg hh hc hX hN
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · exact hpot hx
  · exact snd_fieldGaugeTransform_eq_rotation_screwMotion hbg hX hN x hx

theorem continuous_deckRelationRightSide (e : Frame) (x : RealFourSpace) : Continuous (deckRelationRightSide e x) := by
  have hv : BifundamentalDoubletFirstRepIsQuaternionicUnitary := Fact.out
  unfold deckRelationRightSide
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ ?_)
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Continuous.sub ?_ ?_
    · exact (InfinitesimalGaugeAlgebra.contDiff_adjointAction.continuous.comp continuous_fst).clm_apply
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
          ((pullbackTensorMap screwFrameRotation (ContinuousLinearMap.id ℝ GaugeAlgebra)).continuous.comp
            ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp (continuous_fst.comp continuous_snd)))))
    · exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.comp (((continuous_snd.comp continuous_snd).clm_apply continuous_const).mul
        (continuous_star.comp continuous_fst))
  · have hq : Continuous fun p : GaugeAmbientAlgebra 2 2 × FieldSpace × (RealFourSpace →L[ℝ] GaugeAmbientAlgebra 2 2) => bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle p.1) := by
      show Continuous fun p : GaugeAmbientAlgebra 2 2 × FieldSpace × (RealFourSpace →L[ℝ] GaugeAmbientAlgebra 2 2) => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-thirdTurnAngle / 2)) * bifundamentalDoubletFirstRep.groupAction p.1
      exact continuous_const.mul (hv.contDiff_groupAction.continuous.comp continuous_fst)
    exact hq.clm_apply ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp (continuous_fst.comp continuous_snd))

theorem deckRelationRightSide_zero (e : Frame) (x : RealFourSpace) (g : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : deckRelationRightSide e x (g, v, 0) = fieldSymmetryAction (rotationLift thirdTurnAngle g) v := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)
  show _ = pullbackTensorMap screwFrameRotation (InfinitesimalGaugeAlgebra.adjointAction g) v.fst
  rw [cotangentTensorMap_adjointAction]
  ext i
  simp [pullbackTensorMap]

end PeriodicLimitSolution
end MonopoleEquations
