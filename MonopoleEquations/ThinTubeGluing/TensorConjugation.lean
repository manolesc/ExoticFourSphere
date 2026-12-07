import MonopoleEquations.ThinTubeGluing.SeedOrbitUnitaryInvolution
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations.SeedOrbitConjugation
open PlanarFieldEquations DeckPeriodicTubeSolutions

def tensorConj : CotangentTensor (InfinitesimalGaugeAlgebra 2 2) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra 2 2) := pullbackTensorMap 1 infinitesimalInvolution

theorem cotangentTensor_ext {u w : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)} (h : ∀ i, u i = w i) : u = w := (WithLp.ext_iff 2).2 (funext h)

theorem tensorConj_apply (w : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) (i : Fin 4) : tensorConj w i = infinitesimalInvolution (w i) := by
  simp [tensorConj, pullbackTensorMap, ite_smul]

theorem directionalDeriv_prodStarSnd (e : Frame) (i : Fin 4) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (x : RealFourSpace) :
    e.directionalDeriv i (fun y => prodStarSnd (g y)) x = prodStarSnd (e.directionalDeriv i g x) := by
  show fderiv ℝ (prodStarSndEquiv ∘ g) x (e.basisVector i x) = prodStarSndEquiv (fderiv ℝ g x (e.basisVector i x))
  rw [ContinuousLinearEquiv.comp_fderiv]; rfl

theorem tensorConj_gaugeTransform (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) :
    tensorConj (gaugeTransform e g A x) = gaugeTransform e (fun y => prodStarSnd (g y)) (fun y => tensorConj (A y)) x := by
  refine cotangentTensor_ext fun i => ?_
  rw [tensorConj_apply]
  simp only [gaugeTransform, PiLp.toLp_apply]
  rw [map_sub, infinitesimalInvolution_adjointAction, infinitesimalInvolution_ofGaugeAlgebra, involution_mul, involution_star, directionalDeriv_prodStarSnd, tensorConj_apply]

theorem gaugeTransform_congr (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} {P P' : GaugePotential 2 2} {x : RealFourSpace} (hg : g' =ᶠ[𝓝 x] g)
    (hP : P' x = P x) : gaugeTransform e g' P' x = gaugeTransform e g P x := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.fderiv_eq, hg.eq_of_nhds, hP]

theorem tensorConj_pullbackPotential (A : GaugePotential 2 2) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) :
    tensorConj (pullbackPotential A ψ O x) = pullbackPotential (fun y => tensorConj (A y)) ψ O x := by
  refine cotangentTensor_ext fun i => ?_
  simp [pullbackPotential, tensorConj_apply, pullbackTensorMap, map_sum, map_smul]

theorem tensorConj_transitionPotential (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) (A : GaugePotential 2 2) (x : RealFourSpace)
    (hk : ∀ᶠ y in 𝓝 x, prodStarSnd (SpinGaugeMonoid.gaugePart k y) = SpinGaugeMonoid.gaugePart k y) :
    tensorConj (transitionPotential e ψ k A x) = transitionPotential e ψ k (fun y => tensorConj (A y)) x := by
  rw [transitionPotential, tensorConj_gaugeTransform, transitionPotential]
  exact gaugeTransform_congr e hk (tensorConj_pullbackPotential A ψ _ x)

theorem tensorConj_seedPotential (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) : tensorConj (seedPotential e f x) = seedPotential e f x := by
  refine cotangentTensor_ext fun i => ?_
  simp only [tensorConj_apply, seedPotential, PiLp.toLp_apply, map_smul, infinitesimalInvolution_diagonalImagUnit]

theorem gaugeTransform_one (e : Frame) (A : GaugePotential 2 2) (x : RealFourSpace) : gaugeTransform e (fun _ => 1) A x = A x := by
  refine cotangentTensor_ext fun i => ?_
  simp [gaugeTransform, Frame.directionalDeriv, InfinitesimalGaugeAlgebra.adjointAction_one]

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    (fieldSymmetryAction k v).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl

theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2) (w : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]

theorem negLastTwoCoords_smul (c : ℝ) (y : Fin 4 → ℝ) : negLastTwoCoords (c • y) = c • negLastTwoCoords y := by
  funext i; fin_cases i <;> simp [negLastTwoCoords]

theorem infinitesimalInvolution_hyperbolicProductSeed_fst (z : ℂ) (j : Fin 4) : infinitesimalInvolution ((hyperbolicProductSeed z).fst j) = (hyperbolicProductSeed z).fst j := by
  fin_cases j <;> simp [hyperbolicProductSeed, infinitesimalInvolution_diagonalBasisSum]

theorem toBranchedFrame_negLastTwoCoords_fst (y : Fin 4 → ℝ) (u : ℂ) : (toBranchedFrame (negLastTwoCoords y) hyperbolicProductSeed u).fst = tensorConj (toBranchedFrame y hyperbolicProductSeed u).fst := by
  have iota_neg : ∀ y : Fin 4 → ℝ, negLastTwoCoords (-y) = -negLastTwoCoords y := by
    intro y
    funext i; fin_cases i <;> simp [negLastTwoCoords]
  refine cotangentTensor_ext fun i => ?_
  rw [tensorConj_apply]
  simp only [toBranchedFrame, toBranchedFrameVariation, branchedFrameChange, rotationLift, WithLp.add_fst, fieldSymmetryAction_fst, PiLp.add_apply, map_add, cotangentTensorMap_apply, map_sum,
    map_smul, infinitesimalInvolution_adjointAction, infinitesimalInvolution_hyperbolicProductSeed_fst, involution_torusExp, iota_neg, negLastTwoCoords_smul]
  congr 1
  fin_cases i <;> simp [infinitesimalInvolution_torusVector, negLastTwoCoords_smul]

end MonopoleEquations.SeedOrbitConjugation
