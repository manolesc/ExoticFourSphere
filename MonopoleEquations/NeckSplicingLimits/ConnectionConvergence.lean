import MonopoleEquations.NeckSplicingLimits.ConnectionFrameBounds
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConnectionConvergence
open SmoothLocalConvergenceGaugeFields

variable {r s : ℕ} {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_coordinatePotential {e : ι → Frame} {e' : Frame} (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    {A : ι → GaugePotential r s} {A' : GaugePotential r s} (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => coordinatePotential (e n) (A n)) (coordinatePotential e' A') := by
  have hU := he.isOpen
  have hco : ∀ i j, TendstoSmoothLocally (l : Filter ι) U (fun n x => (e n).coframe x (EuclideanSpace.single i 1) j)
      (fun x => e'.coframe x (EuclideanSpace.single i 1) j) := fun i j =>
    ((tendstoSmoothLocally_coframe he he').continuousLinearMap (EuclideanSpace.proj j ∘L
      ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))).congr_of_forall_eq
      (fun _ _ => by simp) (fun _ => by simp)
  exact TendstoSmoothLocally.piLp hU fun i =>
    (TendstoSmoothLocally.sum (f := fun j n x => (e n).coframe x (EuclideanSpace.single i 1) j • A n x j)
      (g := fun j x => e'.coframe x (EuclideanSpace.single i 1) j • A' x j) Finset.univ hU
      fun j _ => (hco i j).smul (tendstoSmoothLocally_potential_apply hA j)).congr_of_forall_eq
      (fun _ _ => by simp [coordinatePotential, pullbackPotential, pullbackTensorMap, piLpCLM]) (fun _ => by simp [coordinatePotential, pullbackPotential, pullbackTensorMap, piLpCLM])

end ConnectionConvergence

open ConnectionConvergence SmoothLocalConvergenceGaugeFields in
theorem connectionContinuousDependence_of_uniformContDiffBound [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : ConnectionContinuousDependence := by
  intro r s V _ _ _ P τ _ ι l U e e' A A' he' he hA
  have hU := he.isOpen
  refine ⟨tendstoSmoothLocally_pi hU (tendstoSmoothLocally_negativeSpinorConnection P he he' hA), tendstoSmoothLocally_pi hU ?_, tendstoSmoothLocally_pi hU ?_, tendstoSmoothLocally_fieldStrength he he' hA,
    tendstoSmoothLocally_coordinatePotential he he' hA, exists_ball_uniformlyBoundedFrames he' he⟩
  · exact tendstoSmoothLocally_orthogonalSum (tendstoSmoothLocally_positiveSpinorConnection P he he' hA)
      (tendstoSmoothLocally_orthogonalSum (tendstoSmoothLocally_adjointConnection hA) (tendstoSmoothLocally_selfDualCovariantDeriv (sp := fun n => (e n).selfDualConnectionForm) hU (tendstoSmoothLocally_adjointConnection hA) (tendstoSmoothLocally_selfDualConnectionForm he he')))
  · exact tendstoSmoothLocally_orthogonalSum (tendstoSmoothLocally_negativeSpinorConnection P he he' hA) (tendstoSmoothLocally_connectionTensor he he' (tendstoSmoothLocally_adjointConnection hA))

instance instFactConnectionConvergence [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] :
    Fact ConnectionContinuousDependence := ⟨connectionContinuousDependence_of_uniformContDiffBound⟩

end MonopoleEquations
