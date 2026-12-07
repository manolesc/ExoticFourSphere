import MonopoleEquations.ConnectionsAndCurvature.ExtensionChargeIntegrality
import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeStatements
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open PotentialExtensionOffFinset

theorem topologicalChargeDiffIsInteger_holds [Fact ExistsConnectionVanishingNearFinset] [Fact FlatChargeIntegrality] [Fact ExistsConnection] [Fact TopologicalChargeIndepConnection]
    [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance]
    [Fact TransitionGroupoidLaws] [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeDensityFormulas] : TopologicalChargeDiffIsInteger := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B B' M h hP f
  obtain ⟨S, g, hgs, hgc⟩ := h.2
  have h𝒜 : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  obtain ⟨ρ, A, hρ, hA, hball, hdisj⟩ := (Fact.out (p := ExistsConnectionVanishingNearFinset)) M S hP
  obtain ⟨A1, hA1⟩ := (Fact.out (p := ExistsConnection)) (M.ofSameSpinTransitions h.1) hP
  have hD : SeparatedChartBalls 𝒜 S ρ := ⟨hρ, fun p hp => (hball p hp).1, hdisj⟩
  have hb1 : ∀ p, ∃ σ : 𝒜.LocalFamily ℝ, p ∈ S → IsChartBump 𝒜 p ρ (3 * ρ / 2) σ := fun p => by
    by_cases hp : p ∈ S
    · obtain ⟨σ, hσ⟩ := exists_isChartBump (r1 := ρ) (r2 := 3 * ρ / 2) M.frameGeometry p hρ (by linarith)
        (hD.closedBall_subset_of_le hp (by linarith))
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  have hb2 : ∀ p, ∃ σ : 𝒜.LocalFamily ℝ, p ∈ S → IsChartBump 𝒜 p (3 * ρ / 2) (7 * ρ / 4) σ := fun p => by
    by_cases hp : p ∈ S
    · obtain ⟨σ, hσ⟩ := exists_isChartBump (r1 := 3 * ρ / 2) (r2 := 7 * ρ / 4) M.frameGeometry p (by linarith)
        (by linarith)
        (hD.closedBall_subset_of_le hp (by linarith))
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose σ1 hσ1 using hb1
  choose σ2 hσ2 using hb2
  have C : ExtensionHypotheses M h.1 S g ρ A A1 σ1 σ2 :=
    ⟨h𝒜, hP, ⟨fun a => (hgs a).1, fun a => (hgs a).2, hgc⟩, hD, hA, fun p hp => (hball p hp).2,
      hA1, hσ1, hσ2⟩
  obtain ⟨n, hn, hlev⟩ := C.exists_int_topologicalCharge_eq_add f
  refine ⟨n, hn, fun A₁ A₁' hA₁ hA₁' => ?_⟩
  rw [(Fact.out (p := TopologicalChargeIndepConnection)) (M.ofSameSpinTransitions h.1) hP hA₁' C.isConnection_shiftedPotential f,
    (Fact.out (p := TopologicalChargeIndepConnection)) M hP hA₁ hA f]
  exact hlev

instance instFactTopologicalChargeDiffIsInteger
    [Fact ExistsConnectionVanishingNearFinset] [Fact FlatChargeIntegrality] [Fact ExistsConnection] [Fact TopologicalChargeIndepConnection]
    [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance]
    [Fact TransitionGroupoidLaws] [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeDensityFormulas] : Fact TopologicalChargeDiffIsInteger := ⟨topologicalChargeDiffIsInteger_holds⟩

end MonopoleEquations
