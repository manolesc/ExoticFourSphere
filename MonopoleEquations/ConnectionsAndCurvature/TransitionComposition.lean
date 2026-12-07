import MonopoleEquations.ConnectionsAndCurvature.TransitionInverse
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionComposition
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem directionalDeriv_const_mul (e : Frame) (c : GaugeAmbientAlgebra r s) (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace)
    (i : Fin 4) : e.directionalDeriv i (fun y => c * g y) x = c * e.directionalDeriv i g x := by
  by_cases hd : DifferentiableAt ℝ g x
  · exact Frame.directionalDeriv_continuousLinearMap (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) c) hd i
  · have hd' : ¬ DifferentiableAt ℝ (fun y => c * g y) x := by
      intro h'
      apply hd
      have h2 : DifferentiableAt ℝ (fun y => star c * (c * g y)) x :=
        (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s) (star c)).differentiableAt.comp x h'
      have h3 : star c * c = 1 := (Unitary.mem_iff.1 hc).1
      simpa [← mul_assoc, h3] using h2
    simp [Frame.directionalDeriv, fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hd']

variable [Fact LeftRightMulIsDoubleCover]

theorem transition_invariant_of_isIneffectiveCentral_mul {e : Frame} {ψ ψ' : RealFourSpace → RealFourSpace} {k k' : RealFourSpace → SpinGaugeMonoid r s} {z : SpinGaugeMonoid r s} {x : RealFourSpace}
    (hP : P.IsQuaternionicUnitary) (hz : P.IsIneffectiveCentral z) (hk : ∀ᶠ y in 𝓝 x, k' y = z * k y) (hψ : ψ' x = ψ x) :
    (∀ A, transitionPotential e ψ' k' A x = transitionPotential e ψ k A x) ∧ P.positiveAction (k' x) = P.positiveAction (k x) ∧
    P.negativeAction (k' x) = P.negativeAction (k x) ∧ SpinGaugeMonoid.frameChange k' x = SpinGaugeMonoid.frameChange k x ∧
    InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k' x) = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) ∧ ((k' x).1 = (k x).1 ∨ (k' x).1 = -(k x).1) ∧
    ((k' x).2.1 = (k x).2.1 ∨ (k' x).2.1 = -(k x).2.1) := by
  have hkx : k' x = z * k x := hk.self_of_nhds
  have hc := gaugePart_commute_of_isIneffectiveCentral hz
  have hz2 : z.2.2 * star z.2.2 = 1 := (Unitary.mem_iff.1 (gaugePart_mem_unitary hz.1)).2
  have hAdz : InfinitesimalGaugeAlgebra.adjointAction z.2.2 = 1 := ContinuousLinearMap.ext fun ξ => InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective (by
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hc, mul_assoc, hz2, mul_one]; rfl)
  have hgx : SpinGaugeMonoid.gaugePart k' x = z.2.2 * SpinGaugeMonoid.gaugePart k x := by simp [SpinGaugeMonoid.gaugePart, hkx]
  have hAd : InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k' x) = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) := by
    rw [hgx, InfinitesimalGaugeAlgebra.adjointAction_mul, hAdz, one_mul]
  have hO : SpinGaugeMonoid.frameChange k' x = SpinGaugeMonoid.frameChange k x := by
    unfold SpinGaugeMonoid.frameChange
    rw [hkx]
    simp only [Prod.fst_mul, Prod.snd_mul, star_mul]
    rw [leftRightMulCLM_mul, leftRightMulCLM_star_of_isIneffectiveCentral hz, mul_one]
  have hpm := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (norm_fst_eq_one_of_mem_unitary hz.1) (norm_snd_eq_one_of_mem_unitary hz.1)).2.2 hz.2.2.1
  refine ⟨fun A => ?_, ?_, ?_, hO, hAd, ?_, ?_⟩
  · have hD : ∀ i, e.directionalDeriv i (SpinGaugeMonoid.gaugePart k') x * star (SpinGaugeMonoid.gaugePart k' x) = e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x) := by
      intro i
      have hev : SpinGaugeMonoid.gaugePart k' =ᶠ[𝓝 x] fun y => z.2.2 * SpinGaugeMonoid.gaugePart k y := hk.mono fun y hy => by simp [SpinGaugeMonoid.gaugePart, hy]
      rw [Frame.directionalDeriv_congr hev, directionalDeriv_const_mul e _ (gaugePart_mem_unitary hz.1), hgx, star_mul]
      set D := e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x
      set G := SpinGaugeMonoid.gaugePart k x
      rw [hc D, mul_assoc D z.2.2, ← mul_assoc z.2.2 (star G), hc (star G)]
      simp only [mul_assoc]
      rw [hz2, mul_one]
    rw [transitionPotential_apply, transitionPotential_apply, hψ, hO, hAd]
    simp only [hD]
  · rw [hkx, positiveAction_mul hP, hz.2.2.2.1, one_mul]
  · rw [hkx, negativeAction_mul hP, hz.2.2.2.2, one_mul]
  · rw [hkx, Prod.fst_mul]
    rcases hpm with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; rw [h1, one_mul]
    · right; rw [h1, neg_one_mul]
  · rw [hkx, Prod.snd_mul, Prod.fst_mul]
    rcases hpm with ⟨-, h1⟩ | ⟨-, h1⟩
    · left; rw [h1, one_mul]
    · right; rw [h1, neg_one_mul]

theorem isIneffectiveCentral_one_mul_star (hP : P.IsQuaternionicUnitary) :
    P.IsIneffectiveCentral 1 ∧ (∀ z z', P.IsIneffectiveCentral z → P.IsIneffectiveCentral z' → P.IsIneffectiveCentral (z * z')) ∧ ∀ z, P.IsIneffectiveCentral z → P.IsIneffectiveCentral (star z) := by
  refine ⟨⟨one_mem _, fun k => by rw [one_mul, mul_one], ?_, positiveAction_one hP, negativeAction_one hP⟩,
    fun z z' hz hz' => ⟨mul_mem hz.1 hz'.1, fun k => ?_, ?_, ?_, ?_⟩,
    fun z hz => ⟨Unitary.star_mem hz.1, fun k => ?_, ?_, ?_, ?_⟩⟩
  · exact leftRightMulCLM_one
  · rw [mul_assoc, hz'.2.1 k, ← mul_assoc, hz.2.1 k, mul_assoc]
  · rw [Prod.fst_mul, Prod.snd_mul, Prod.fst_mul, leftRightMulCLM_mul, hz.2.2.1, hz'.2.2.1, mul_one]
  · rw [positiveAction_mul hP, hz.2.2.2.1, hz'.2.2.2.1, mul_one]
  · rw [negativeAction_mul hP, hz.2.2.2.2, hz'.2.2.2.2, mul_one]
  · have h1 := congrArg star (hz.2.1 (star k))
    simp only [star_mul, star_star] at h1
    exact h1.symm
  · exact leftRightMulCLM_star_of_isIneffectiveCentral hz
  · have h1 := positiveAction_mul hP z (star z)
    rw [(Unitary.mem_iff.1 hz.1).2, positiveAction_one hP, hz.2.2.2.1, one_mul] at h1
    exact h1.symm
  · have h1 := negativeAction_mul hP z (star z)
    rw [(Unitary.mem_iff.1 hz.1).2, negativeAction_one hP, hz.2.2.2.2, one_mul] at h1
    exact h1.symm

end TransitionComposition

open TransitionComposition in
theorem transitionComposition_holds [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] : TransitionGroupoidLaws where
  isTransition_of_subset := fun h hU hs => isTransition_mono h hU hs
  isTransition_comp_and_potential_comp := fun h h' => ⟨isTransition_comp h h', fun A'' x hx => transitionPotential_comp h h' A'' hx⟩
  isTransition_inv := fun h hχ hm hid => isTransition_inverse h hχ hm hid
  transition_eq_of_isIneffectiveCentral := fun hP hz hk hψ => transition_invariant_of_isIneffectiveCentral_mul hP hz hk hψ
  isIneffectiveCentral_group := fun hP => isIneffectiveCentral_one_mul_star hP
  action_mul := fun hP => ⟨positiveAction_one hP, negativeAction_one hP, fun k k' => ⟨positiveAction_mul hP k k', negativeAction_mul hP k k'⟩⟩
  transitionPotential_sub := fun e ψ k A A' x => by
    rw [transitionPotential_apply, transitionPotential_apply, sub_sub_sub_cancel_right, map_sub]

instance instFactTransitionComposition [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] : Fact TransitionGroupoidLaws :=
  ⟨transitionComposition_holds⟩

end MonopoleEquations
