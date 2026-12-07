import MonopoleEquations.RadialAndCylinderGauges.ReflectionPullbackEquations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReflectionSymmetryActions
open PlanarFieldEquations

theorem reflectionLift_snd_snd_mem_unitary [Fact FrameChangeActionProperties] : reflectionLift.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary reflectionLift_mem_unitary).2.2.2.2.2.1

theorem mul_reflectionLift_eq_reflectionLift_mul [Fact FrameChangeActionProperties] (w : GaugeAmbientAlgebra 2 2) :
    ((1 : ℍ), (1 : ℍ), reflectionLift.2.2 * w * star reflectionLift.2.2) * reflectionLift = reflectionLift * ((1 : ℍ), (1 : ℍ), w) := by
  have h : star reflectionLift.2.2 * reflectionLift.2.2 = 1 := reflectionLift_snd_snd_mem_unitary.1
  refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
  simp only [Prod.snd_mul, mul_one]
  rw [mul_assoc (reflectionLift.2.2 * w), h, mul_one]

theorem groupAction_eq_positiveAction (h : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.groupAction h = bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), h) := by
  simp [QuaternionicRepresentation.positiveAction, QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]

theorem gaugeTransform_congr {r s : ℕ} (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A B : GaugePotential r s} {x : RealFourSpace} (h : A x = B x) :
    gaugeTransform e g A x = gaugeTransform e g B x := by
  simp only [gaugeTransform, h]

theorem groupAction_conj_positiveAction [Fact FrameChangeActionProperties] (w : GaugeAmbientAlgebra 2 2) (φ : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (reflectionLift.2.2 * w * star reflectionLift.2.2) (bifundamentalDoubletFirstRep.positiveAction reflectionLift φ) = bifundamentalDoubletFirstRep.positiveAction reflectionLift (bifundamentalDoubletFirstRep.groupAction w φ) := by
  have hM := ((Fact.out : TransitionGroupoidLaws).action_mul QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2
  rw [groupAction_eq_positiveAction, groupAction_eq_positiveAction, ← ContinuousLinearMap.mul_apply, ← (hM _ _).1, mul_reflectionLift_eq_reflectionLift_mul, (hM _ _).1,
    ContinuousLinearMap.mul_apply]

section
variable [Fact WarpedFrameFormulas] [Fact FrameChangeActionProperties] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hU : ∀ z ∈ U, negConj z ∈ U)
    (hinv : ∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z)
include hm hU hinv

theorem gaugeAction_conj_fieldPullback {c : ℂ → FieldSpace} {z : ℂ} (hz : z ∈ U) {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) :
    planarGaugeAction m (fun y => reflectionLift.2.2 * g (negConj y) * star reflectionLift.2.2) (fieldPullback negConj (fun _ => reflectionLift) c) z =
      fieldPullback negConj (fun _ => reflectionLift) (planarGaugeAction m g c) z := by
  set G : ℂ → GaugeAmbientAlgebra 2 2 := fun y => reflectionLift.2.2 * g (negConj y) * star reflectionLift.2.2 with hGdef
  have hT := isTransition_reflectionFrameChange hm hU hinv
  have he := ((Fact.out : WarpedFrameFormulas) m U hm).1
  have hTC := (Fact.out : ConnectionTransitionCovariance)
  have hGsm : ContDiffOn ℝ ∞ (fun x => G (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) :=
    contDiffOn_comp_complexCoord ((contDiffOn_const.mul (hg.contDiffOn.comp contDiff_negConj.contDiffOn hU)).mul contDiffOn_const)
  have hGun : ∀ x ∈ planeComplexCoord ⁻¹' U, G (planeComplexCoord x) ∈ unitary (GaugeAmbientAlgebra 2 2) := fun x hx =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ reflectionLift_snd_snd_mem_unitary (hg.mem_unitary _ (hU _ hx))) (Unitary.star_mem reflectionLift_snd_snd_mem_unitary)
  have hgsm : ContDiffOn ℝ ∞ (fun x => g (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) := contDiffOn_comp_complexCoord hg.contDiffOn
  have hgun : ∀ x ∈ planeComplexCoord ⁻¹' U, g (planeComplexCoord x) ∈ unitary (GaugeAmbientAlgebra 2 2) := fun x hx => hg.mem_unitary _ hx
  obtain ⟨hTG, hAG⟩ := hTC.gaugeTransform_isTransition he hGsm hGun
  obtain ⟨hTg, hAg⟩ := hTC.gaugeTransform_isTransition he hgsm hgun
  have hx := complexEmbedding_mem_preimage hz
  have h1 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp hTG hT).2 (liftedPotential c) (complexEmbedding z) hx
  have h2 := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp hT hTg).2 (liftedPotential c) (complexEmbedding z) hx
  have hk : (fun x => ((1 : ℍ), (1 : ℍ), G (planeComplexCoord x)) * (fun _ : RealFourSpace => reflectionLift) (id x)) =
      fun x => (fun _ : RealFourSpace => reflectionLift) x * (fun y => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord y))) (reflectionFrameChange x) :=
    funext fun x => by simp only [complexCoord_reflectionFrameChange]; exact mul_reflectionLift_eq_reflectionLift_mul _
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · show gaugeTransform m.orthonormalFrame (fun x => G (planeComplexCoord x)) (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c)) (complexEmbedding z) =
      (fieldSymmetryAction reflectionLift (planarGaugeAction m g c (negConj z))).fst
    calc gaugeTransform m.orthonormalFrame (fun x => G (planeComplexCoord x)) (liftedPotential (fieldPullback negConj (fun _ => reflectionLift) c)) (complexEmbedding z)
        = gaugeTransform m.orthonormalFrame (fun x => G (planeComplexCoord x)) (transitionPotential m.orthonormalFrame reflectionFrameChange (fun _ => reflectionLift) (liftedPotential c)) (complexEmbedding z) :=
          gaugeTransform_congr _ _ (liftedPotential_fieldPullback m.orthonormalFrame c (complexEmbedding z))
      _ = transitionPotential m.orthonormalFrame id (fun x => ((1 : ℍ), (1 : ℍ), G (planeComplexCoord x)))
          (transitionPotential m.orthonormalFrame reflectionFrameChange (fun _ => reflectionLift) (liftedPotential c)) (complexEmbedding z) := by rw [hAG]
      _ = _ := h1
      _ = transitionPotential m.orthonormalFrame (id ∘ reflectionFrameChange) (fun x => (fun _ : RealFourSpace => reflectionLift) x *
          (fun y => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord y))) (reflectionFrameChange x)) (liftedPotential c) (complexEmbedding z) := by rw [hk]; rfl
      _ = transitionPotential m.orthonormalFrame reflectionFrameChange (fun _ => reflectionLift) (transitionPotential m.orthonormalFrame id (fun y => ((1 : ℍ), (1 : ℍ), g (planeComplexCoord y)))
          (liftedPotential c)) (complexEmbedding z) := h2.symm
      _ = _ := by rw [hAg, transitionPotential_const, reflectionFrameChange_complexEmbedding]; rfl
  · show bifundamentalDoubletFirstRep.groupAction (G z) (fieldPullback negConj (fun _ => reflectionLift) c z).snd = (fieldSymmetryAction reflectionLift (planarGaugeAction m g c (negConj z))).snd
    simp only [fieldPullback, fieldSymmetryAction_snd, hGdef]
    exact groupAction_conj_positiveAction _ _

end

end ReflectionSymmetryActions
end MonopoleEquations
