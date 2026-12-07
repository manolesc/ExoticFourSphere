import MonopoleEquations.RoundFourSphere.LinearizedGaugeFixingEvalAtInfinity
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GluedChartAtlas

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem contDiff_roundPotentials {r s : ℕ} {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (a : Fin 2) : ContDiff ℝ ∞ (v.roundPotentials a) := by
  fin_cases a
  · exact contDiff_roundConformalFactor.smul hv.contDiff_potential
  · exact contDiff_roundConformalFactor.smul hv.contDiff_potentialAtInfinity

end GluedChartAtlas
open GluedChartAtlas

theorem antiSelfDualGaugeSystemExists_holds [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact ExistsLevelCompletion] : AntiSelfDualGaugeSystemExists := by
  intro X _ _ _ _ _ _ _ T r s v hv
  have hP := zeroRepresentation_isQuaternionicUnitary r s
  obtain ⟨⟨S⟩, -, -, hS⟩ := (Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 hP X T v hv
  have hpot : S.metric.IsConnection v.roundPotentials := (hS S).1 v hv rfl
  let 𝒟 : DeformationPath S.bundle :=
    { metric := fun _ => S.metric
      coupling := fun _ => 0
      perturbation := fun _ _ _ => 0
      referencePotential := fun _ => v.roundPotentials
      isSmoothFamily_metric := fun a => (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2
      contDiff_coupling := contDiff_const
      contDiffOn_perturbation := fun _ => contDiffOn_const
      isSmoothSection_perturbation := fun _ => ⟨fun _ => contDiffOn_const, fun a b x _ => by simp⟩
      adjointAction_perturbation_eq := fun _ _ _ _ _ => map_zero _
      contDiffOn_referencePotential := fun a => ((contDiff_roundPotentials hv a).comp contDiff_snd).contDiffOn
      isConnection_referencePotential := fun _ => hpot }
  obtain ⟨𝒮, hg⟩ := (Fact.out : GeometricSystemExists) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP S.bundle 𝒟
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP S.bundle 𝒟 𝒮 hg
  obtain ⟨G, _, 𝒢, val, hR⟩ := (Fact.out : ExistsLevelCompletion) _ _ _ _ _ 𝒮 hV 7 le_rfl univ
  exact ⟨AntiSelfDualGaugeSystem.mk S 𝒟 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 𝒮 hg
    ⟨G, 𝒢, val, hR⟩⟩

instance instFactGaugeSystemExists
    [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact ExistsLevelCompletion] : Fact AntiSelfDualGaugeSystemExists := ⟨antiSelfDualGaugeSystemExists_holds⟩

end MonopoleEquations
