import MonopoleEquations.ThinTubeGluing.TubeChartPullback
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem quaternionExpJ_mul_star_imaginaryUnits_one (a : ℝ) : quaternionExpJ a * star (imaginaryUnits 1) = quaternionExpJ (a - Real.pi / 2) := by
  ext <;> simp [quaternionExpJ, imaginaryUnits, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

theorem screwMotionLift_eq : screwMotionLift = ((fun _ => quaternionExpJ (-thirdTurnAngle / 2)), 1) := by
  have e1 : quaternionExpJ (Real.pi * 6⁻¹) * star (imaginaryUnits 1) = quaternionExpJ (-thirdTurnAngle / 2) := by
    rw [quaternionExpJ_mul_star_imaginaryUnits_one]; congr 1; simp only [thirdTurnAngle]; ring
  simp only [screwMotionLift, typeIsotropy, torusExp, imaginaryUnitGauge, baseType]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [Prod.fst_mul, Prod.snd_mul, e1]

theorem screwMotionLift_mem_unitary [Fact FrameChangeActionProperties] : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have A := (Fact.out : FrameChangeActionProperties)
  have h1 : torusExp baseType Real.pi ∈ unitary (GaugeAmbientAlgebra 2 2) := A.2.2.2.2.2.2.2.2.2.1 baseType Real.pi
  have h2 : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := A.2.2.2.2.2.2.2.2.1
  simp only [screwMotionLift, typeIsotropy]
  exact Submonoid.mul_mem _ h1 (Unitary.star_mem h2)

theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.1 α h hh

theorem rotationLift_mul_diagonalGaugeElement (p q : ℍ) :
    rotationLift thirdTurnAngle screwMotionLift * diagonalGaugeElement p q = diagonalGaugeElement (quaternionExpJ (-thirdTurnAngle / 2) * p) (quaternionExpJ (thirdTurnAngle / 2) * q) := by
  rw [screwMotionLift_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_))
  · fin_cases i <;> simp [rotationLift, diagonalGaugeElement]
  · simp [rotationLift, diagonalGaugeElement]

theorem isSmoothOn_mono {e : Frame} {U U₁ : Set RealFourSpace} (h : e.IsSmoothOn U) (ho : IsOpen U₁) (hs : U₁ ⊆ U) :
    e.IsSmoothOn U₁ := ⟨ho, h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem isTransition_restrict {r s : ℕ} {e e' : Frame} {U U₁ U' U'' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (ho : IsOpen U₁) (hs : U₁ ⊆ U) (ho'' : IsOpen U'') (hs'' : U'' ⊆ U')
    (hm : MapsTo ψ U₁ U'') : IsTransition e U₁ e' U'' ψ k :=
  ⟨⟨isSmoothOn_mono h.isLocalIsometry.source_smoothOn ho hs, isSmoothOn_mono h.isLocalIsometry.target_smoothOn ho'' hs'', h.isLocalIsometry.contDiffOn.mono hs, hm,
    fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hs hx), fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hs hx)⟩,
    h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

theorem isTransition_congr_map {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (hψ : ∀ x ∈ U, ψ x = ψ' x) : IsTransition e U e' U' ψ' k := by
  refine ⟨⟨h.isLocalIsometry.source_smoothOn, h.isLocalIsometry.target_smoothOn, h.isLocalIsometry.contDiffOn.congr fun x hx => (hψ x hx).symm, ?_,
    h.isLocalIsometry.norm_frameChange_apply, fun x hx => ?_⟩, h.contDiffOn, h.mem_unitary⟩
  · intro x hx; rw [← hψ x hx]; exact h.isLocalIsometry.mapsTo hx
  · have hd : fderiv ℝ ψ x = fderiv ℝ ψ' x :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (h.isLocalIsometry.source_smoothOn.isOpen.mem_nhds hx) hψ)
    rw [← hd, ← hψ x hx]; exact h.isLocalIsometry.fderiv_comp_frame_eq x hx

theorem isTransition_const_of_mem_unitary {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {p q : ℍ} {h h' : GaugeAmbientAlgebra 2 2}
    (H : IsTransition e U e' U' ψ (fun _ => ((p, q, h) : SpinGaugeMonoid 2 2)))
    (hu : ((p, q, h') : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2)) :
    IsTransition e U e' U' ψ (fun _ => ((p, q, h') : SpinGaugeMonoid 2 2)) :=
  ⟨H.isLocalIsometry, contDiffOn_const, fun _ _ => hu⟩

theorem transitionPotential_congr_map {r s : ℕ} (e : Frame) {ψ ψ' : RealFourSpace → RealFourSpace} (k : RealFourSpace → SpinGaugeMonoid r s) (A : GaugePotential r s) {x : RealFourSpace}
    (h : ψ x = ψ' x) : transitionPotential e ψ k A x = transitionPotential e ψ' k A x := by
  simp only [transitionPotential, gaugeTransform, pullbackPotential, h]

theorem transitionPotential_congr_of_eventuallyEq {r s : ℕ} (e : Frame) (ψ : RealFourSpace → RealFourSpace) {k k' : RealFourSpace → SpinGaugeMonoid r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : k =ᶠ[𝓝 x] k') : transitionPotential e ψ k A x = transitionPotential e ψ k' A x := by
  have hg : SpinGaugeMonoid.gaugePart k =ᶠ[𝓝 x] SpinGaugeMonoid.gaugePart k' := h.mono fun y hy => by simp only [SpinGaugeMonoid.gaugePart, hy]
  have hd : fderiv ℝ (SpinGaugeMonoid.gaugePart k) x = fderiv ℝ (SpinGaugeMonoid.gaugePart k') x := hg.fderiv_eq
  have hx : k x = k' x := h.eq_of_nhds
  simp only [transitionPotential, gaugeTransform, pullbackPotential, Frame.directionalDeriv, hd, SpinGaugeMonoid.frameChange, SpinGaugeMonoid.gaugePart, hx]

theorem transitionPotential_const {r s : ℕ} (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : SpinGaugeMonoid r s) (A : GaugePotential r s) (x : RealFourSpace) :
    transitionPotential e ψ (fun _ => k) A x = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (A (ψ x)) := by
  have hd : ∀ i, e.directionalDeriv i (SpinGaugeMonoid.gaugePart (fun _ : RealFourSpace => k)) x = 0 := fun i => by
    have : SpinGaugeMonoid.gaugePart (fun _ : RealFourSpace => k) = fun _ => k.2.2 := rfl
    rw [Frame.directionalDeriv, this]; simp
  ext i
  simp only [transitionPotential, gaugeTransform, pullbackPotential, hd, zero_mul, map_zero, sub_zero, SpinGaugeMonoid.frameChange, SpinGaugeMonoid.gaugePart, pullbackTensorMap, piLpCLM_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, piLpProj_apply, ContinuousLinearMap.id_apply,
    map_sum, map_smul]

end MonopoleEquations.TransitionSymmetryActions
