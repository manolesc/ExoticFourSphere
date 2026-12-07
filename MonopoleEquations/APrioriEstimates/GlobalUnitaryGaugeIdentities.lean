import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpProj]

theorem cotangentTensorMap_one_apply (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ w i = κ (w i) := by
  rw [cotangentTensorMap_apply]
  simp [EuclideanSpace.single_apply]

theorem cotangentTensorMap_one_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : CotangentTensor W) :
    pullbackTensorMap 1 κ (pullbackTensorMap O κ' w) = pullbackTensorMap O (κ ∘L κ') w := by
  ext i
  rw [cotangentTensorMap_one_apply, cotangentTensorMap_apply, cotangentTensorMap_apply]
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply]

theorem cotangentTensorMap_cotangentTensorMap_one (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : CotangentTensor W) :
    pullbackTensorMap O κ (pullbackTensorMap 1 κ' w) = pullbackTensorMap O (κ ∘L κ') w := by
  ext i
  rw [cotangentTensorMap_apply, cotangentTensorMap_apply]
  simp only [cotangentTensorMap_one_apply, ContinuousLinearMap.comp_apply]

theorem cotangentTensorMap_one_one (w : CotangentTensor W) : pullbackTensorMap 1 (1 : W →L[ℝ] W) w = w := by
  ext i; rw [cotangentTensorMap_one_apply]; rfl

variable {r s : ℕ}

theorem gaugeTransform_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    gaugeTransform e g A x i = InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) := rfl

theorem gaugeTransform_apply_congr (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  ext i; simp only [gaugeTransform_apply, h]

theorem gaugeTransform_sub (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A A' : GaugePotential r s) (x : RealFourSpace) :
    gaugeTransform e g A x - gaugeTransform e g A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (g x)) (A x - A' x) := by
  ext i
  simp only [PiLp.sub_apply, gaugeTransform_apply, cotangentTensorMap_one_apply, map_sub]
  abel

theorem transitionPotential_apply_congr (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) {A A' : GaugePotential r s} {x : RealFourSpace}
    (h : A (ψ x) = A' (ψ x)) : transitionPotential e ψ k A x = transitionPotential e ψ k A' x := by
  ext i; simp only [transitionPotential, gaugeTransform_apply, pullbackPotential, h]

theorem adjointAction_star_mul_self {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : InfinitesimalGaugeAlgebra.adjointAction (star g) * InfinitesimalGaugeAlgebra.adjointAction g = 1 := by
  rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.star_mul_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]

theorem adjointAction_mul_star_self {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction (star g) = 1 := by
  rw [← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]

section
variable (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
include hV

theorem groupAction_star_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← ContinuousLinearMap.mul_apply, ← hV.groupAction_mul, Unitary.star_mul_self_of_mem hg, hV.groupAction_one]; rfl

theorem groupAction_groupAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction (star g) v) = v := by
  rw [← ContinuousLinearMap.mul_apply, ← hV.groupAction_mul, Unitary.mul_star_self_of_mem hg, hV.groupAction_one]; rfl

theorem groupAction_star_eq_of_mem_slice {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {u₁ u₂ : GaugeAmbientAlgebra 2 2}
    (h₁ : u₁ ∈ unitary (GaugeAmbientAlgebra 2 2)) (h₂ : u₂ ∈ unitary (GaugeAmbientAlgebra 2 2)) {Φ φ : RepresentationSpace}
    (e₁ : bifundamentalDoubletFirstRep.groupAction u₁ Φ = firstRepBasePointAtOne + φ) (e₂ : bifundamentalDoubletFirstRep.groupAction u₂ Φ = firstRepBasePointAtOne + φ) (hs : φ ∈ normalSlice) (hn : ‖φ‖ < δ₀) :
    bifundamentalDoubletFirstRep.groupAction (star u₁) = bifundamentalDoubletFirstRep.groupAction (star u₂) ∧ InfinitesimalGaugeAlgebra.adjointAction (star u₁) = InfinitesimalGaugeAlgebra.adjointAction (star u₂) := by
  set w := u₂ * star u₁ with hw
  have hwu : w ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ h₂ (Unitary.star_mem h₁)
  have hΦ : Φ = bifundamentalDoubletFirstRep.groupAction (star u₁) (firstRepBasePointAtOne + φ) := by rw [← e₁, groupAction_star_groupAction hV h₁]
  have hw1 : bifundamentalDoubletFirstRep.groupAction w (firstRepBasePointAtOne + φ) = firstRepBasePointAtOne + φ := by
    rw [hw, hV.groupAction_mul, ContinuousLinearMap.mul_apply, ← hΦ, e₂]
  obtain ⟨-, hact, hAd, -⟩ := hT.eq_of_groupAction_seed_add_eq w hwu φ hs φ hs hn hn hw1
  have hsw : star u₂ = star u₁ * star w := by
    rw [hw, star_mul, star_star, ← mul_assoc, Unitary.star_mul_self_of_mem h₁, one_mul]
  have hsw1 : bifundamentalDoubletFirstRep.groupAction (star w) = 1 := by
    have : bifundamentalDoubletFirstRep.groupAction (star w) * bifundamentalDoubletFirstRep.groupAction w = 1 := by
      rw [← hV.groupAction_mul, Unitary.star_mul_self_of_mem hwu, hV.groupAction_one]
    rwa [hact, mul_one] at this
  have hsw2 : InfinitesimalGaugeAlgebra.adjointAction (star w) = 1 := by
    have := adjointAction_star_mul_self hwu
    rwa [hAd, mul_one] at this
  refine ⟨?_, ?_⟩
  · rw [hsw, hV.groupAction_mul, hsw1, mul_one]
  · rw [hsw, InfinitesimalGaugeAlgebra.adjointAction_mul, hsw2, mul_one]

theorem groupAction_conj_transition (k : SpinGaugeMonoid 2 2) (hk : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2)) (g : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction (k.2.2 * g * star k.2.2) (bifundamentalDoubletFirstRep.positiveAction k v) = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.groupAction g v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction _), hV.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction _) (bifundamentalDoubletFirstRep.groupAction _), ← hV.groupAction_mul, mul_assoc,
    Unitary.star_mul_self_of_mem hk, mul_one, hV.groupAction_mul, ContinuousLinearMap.mul_apply]

end

end GlobalUnitaryGauge
end MonopoleEquations
