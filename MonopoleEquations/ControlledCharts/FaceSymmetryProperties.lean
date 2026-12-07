import MonopoleEquations.ControlledCharts.PantsLogDensitySymmetry
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace NegInversionSymmetryInvariance
open BubbleGluing

lemma tubeChart_tubeDomain_faceChart_eq_baseFace (k : Parameters) (D : FourManifoldQuotient.TubeFace) : BubbleGluing.tubeChart k D = BubbleGluing.faceSymmetry D ∘ BubbleGluing.tubeChart k (baseFace D) ∧ tubeDomain k D = tubeDomain k (baseFace D) ∧
    faceChart D = BubbleGluing.faceSymmetry D ∘ faceChart (baseFace D) := by
  cases D <;> exact ⟨rfl, rfl, rfl⟩

lemma ne_zero_and_ne_one_of_mem_tubeDomain {k : Parameters} {D : FourManifoldQuotient.TubeFace} {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  cases D <;> exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩

variable [Fact LogAbsDetFDerivPullbackProperties] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

lemma tubeLogDensityRatio_eq_baseFace {k : Parameters} (hk : TubeAtlas k) (D : FourManifoldQuotient.TubeFace) {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) :
    tubeLogDensityRatio k D p = tubeLogDensityRatio k (baseFace D) p := by
  obtain ⟨e1, e2, _⟩ := tubeChart_tubeDomain_faceChart_eq_baseFace k D
  have hp' : p ∈ tubeDomain k (baseFace D) := e2 ▸ hp
  have LJ : LogAbsDetFDerivPullbackProperties := Fact.out
  have hq : BubbleGluing.tubeChart k (baseFace D) p ∈ genericLocus := (hk.tubesAreOpenCharts (baseFace D)).2.1 hp'
  have hloc := (hk.tubesAreOpenCharts (baseFace D)).2.2.2 p hp'
  obtain ⟨_, hol, hpb⟩ := isHolomorphicVolumePreserving_faceSymmetry D _ hq
  have c := (LJ.logAbsDetFDeriv_comp (BubbleGluing.faceSymmetry D) (BubbleGluing.tubeChart k (baseFace D)) p hloc (LJ.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 _ hol).1).1
  simp only [tubeLogDensityRatio]
  rw [e1, c, Function.comp_apply]
  have : logVolumeDensity (BubbleGluing.faceSymmetry D (BubbleGluing.tubeChart k (baseFace D) p)) + logAbsDetFDeriv (BubbleGluing.faceSymmetry D) (BubbleGluing.tubeChart k (baseFace D) p) = logVolumeDensity (BubbleGluing.tubeChart k (baseFace D) p) :=
    hpb
  linarith

lemma isSmoothNear_tubeLogDensityRatio {k : Parameters} (hk : TubeAtlas k) (D : FourManifoldQuotient.TubeFace) {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) : IsSmoothNear (tubeLogDensityRatio k D) p := by
  have LJ : LogAbsDetFDerivPullbackProperties := Fact.out
  refine Filter.eventually_of_mem (((hk.tubesAreOpenCharts D).1).mem_nhds hp) fun y hy => ?_
  obtain ⟨h1, h2, h3⟩ := ne_zero_and_ne_one_of_mem_tubeDomain hy
  have hloc := (hk.tubesAreOpenCharts D).2.2.2 y hy
  have hq : BubbleGluing.tubeChart k D y ∈ genericLocus := (hk.tubesAreOpenCharts D).2.1 hy
  have a1 : ContDiffAt ℝ ∞ (fun p => logVolumeDensity (BubbleGluing.tubeChart k D p)) y := (contDiffAt_logVolumeDensity hq).comp y hloc.contMDiffAt.contDiffAt
  have a2 : ContDiffAt ℝ ∞ (logAbsDetFDeriv (BubbleGluing.tubeChart k D)) y := (LJ.isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ hloc).1.self_of_nhds
  have a3 : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => logNorm p.1) y :=
    (contDiffAt_fst.norm ℝ h1).log (norm_ne_zero_iff.mpr h1)
  have a4 : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => pantsLogDensity p.2) y := (contDiffAt_pantsLogDensity h2 h3).comp y contDiffAt_snd
  exact ((a1.add a2).add (contDiffAt_const.mul a3)).sub a4

end NegInversionSymmetryInvariance

namespace BubbleGluing
open NegInversionSymmetryInvariance

theorem faceSymmetryProperties [Fact LogAbsDetFDerivPullbackProperties] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] : FaceSymmetryProperties where
  faceSymmetry_holomorphic_invariant := fun D u hu => ⟨(isHolomorphicVolumePreserving_faceSymmetry D u hu).1, (isHolomorphicVolumePreserving_faceSymmetry D u hu).2.1, (isHolomorphicVolumePreserving_faceSymmetry D u hu).2.2, complexSecondDeriv_logSumSqTwoForms_comp_eq (isHolomorphicVolumePreserving_faceSymmetry D) hu⟩
  tubeChart_eq_faceSymmetry_comp := tubeChart_tubeDomain_faceChart_eq_baseFace
  tubeLogDensityRatio_eq_baseFace := fun _ hk D _ hp => ⟨tubeLogDensityRatio_eq_baseFace hk D hp, isSmoothNear_tubeLogDensityRatio hk D hp⟩
  isOpen_genericLocus_and_potentials_smooth := ⟨isOpen_genericLocus, fun _ hu => ⟨isSmoothNear_logSumSqTwoForms hu, isSmoothNear_logVolumeDensity hu, complexSecondDeriv_logVolumeDensity_eq hu, complexSecondDeriv_logSumSqTwoForms_mem_posDef hu⟩⟩
  planePotential_invariant_strictSubharmonic := fun _ h0 h1 => ⟨isSmoothNear_pantsLogDensity h0 h1, pantsLogDensity_conj _, pantsLogDensity_one_sub _, pantsLogDensity_inv_sub_logNorm h0 h1, sum_second_deriv_pantsLogDensity_pos h0 h1⟩

instance instFactFaceSymmetryProperties
    [Fact LogAbsDetFDerivPullbackProperties] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] : Fact FaceSymmetryProperties := ⟨faceSymmetryProperties⟩

end BubbleGluing
end MonopoleEquations
