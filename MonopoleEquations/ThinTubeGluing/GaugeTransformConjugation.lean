import MonopoleEquations.ThinTubeGluing.FieldsRelatedByTransition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem quaternion_star_real_smul (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨quaternion_star_real_smul⟩

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff

theorem gaugeTransform_apply_eq_of_apply_eq (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {A A' : GaugePotential 2 2} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

theorem transitionPotential_gaugeTransform {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}
    (hT : IsTransition e U e' U' ψ k) {g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg' : ContDiffOn ℝ ∞ g' U')
    (hgu : ∀ y ∈ U', g' y ∈ unitary (GaugeAmbientAlgebra 2 2)) {G : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hG : ∀ y ∈ U, G y = (k y).2.2 * g' (ψ y) * star (k y).2.2) (A' : GaugePotential 2 2) {x : RealFourSpace} (hx : x ∈ U) :
    transitionPotential e ψ k (gaugeTransform e' g' A') x = gaugeTransform e G (transitionPotential e ψ k A') x := by
  have T1 := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition hT.isLocalIsometry.target_smoothOn hg' hgu
  have hk3 : ∀ y ∈ U, (k y).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := fun y hy => (norm_transition_components_eq_one hT hy).2.2.1
  have hGs : ContDiffOn ℝ ∞ G U := by
    have h3 : ContDiffOn ℝ ∞ (fun y => (k y).2.2) U :=
      (ContinuousLinearMap.snd ℝ ℍ (GaugeAmbientAlgebra 2 2)).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.snd ℝ ℍ (ℍ × GaugeAmbientAlgebra 2 2)).contDiff.comp_contDiffOn hT.contDiffOn)
    have hg : ContDiffOn ℝ ∞ (fun y => g' (ψ y)) U := hg'.comp hT.isLocalIsometry.contDiffOn hT.isLocalIsometry.mapsTo
    refine ContDiffOn.congr ((h3.mul hg).mul (contDiff_star.comp_contDiffOn h3)) fun y hy => ?_
    rw [hG y hy]; rfl
  have hGu : ∀ y ∈ U, G y ∈ unitary (GaugeAmbientAlgebra 2 2) := fun y hy => by
    rw [hG y hy]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hk3 y hy) (hgu _ (hT.isLocalIsometry.mapsTo hy)))
      (Unitary.star_mem (hk3 y hy))
  have T2 := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition hT.isLocalIsometry.source_smoothOn hGs hGu
  have C1 := (Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp hT T1.1
  have C2 := (Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T2.1 hT
  rw [← T1.2 A', C1.2 A' x hx, ← T2.2, C2.2 A' x hx]
  refine (transitionPotential_congr_map _ _ _ rfl).trans (transitionPotential_congr_of_eventuallyEq _ _ _ ?_)
  filter_upwards [hT.isLocalIsometry.source_smoothOn.isOpen.mem_nhds hx] with y hy
  simp only [id]
  refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
  simp only [Prod.snd_mul, one_mul, mul_one]
  rw [hG y hy, mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem (hk3 y hy), mul_one]

theorem groupAction_conj_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (g : GaugeAmbientAlgebra 2 2) (Φ : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (k.2.2 * g * star k.2.2) (bifundamentalDoubletFirstRep.positiveAction k Φ) = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.groupAction g Φ) := by
  have h3 : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid hk).2.2.2.2.2.1
  have hq := bifundamentalDoubletFirstRep_valid.groupAction_commute_quaternionMul (k.2.2 * g * star k.2.2) k.1
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.mul_apply, hq, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction _),
    ← bifundamentalDoubletFirstRep_valid.groupAction_mul, ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction _), ← bifundamentalDoubletFirstRep_valid.groupAction_mul, mul_assoc,
    Unitary.star_mul_self_of_mem h3, mul_one]

end MonopoleEquations.TransitionSymmetryActions
