import MonopoleEquations.BubblingCompactness.LocalLimitDerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

set_option maxHeartbeats 1600000 in
theorem finite_concentrationSet_and_jet_bounds [Fact FieldSpinorLocalCompactness] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V}
    {κ : ℝ} {n : ℕ} {wd : Fin n → OperatorWord 𝒜 r s V}
    {actN : GaugeAmbientAlgebra r s → PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V}
    {ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V}
    (hactN : IsSmoothOrthogonalAction actN ρN) (hρN : IsSkewAdjointRepresentation ρN) {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite}
    {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} (hLp : ∀ ξ, Lp ξ = P.infinitesimalActionDomain ξ)
    (hD : IsDiagonalOnCovariantJets Lp ρN) (hTL : HasLocalCurvatureEstimates 𝒟 p κ wd ρN) (hz : ∀ᶠ i in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn i) (z i))
    (b0 : Fin n) (hb0 : wd b0 = .field) (t' : ℝ)
    (hfr : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun i => (𝒟.metric (z i).time).frame a) ((𝒟.metric t').frame a)) (a : Fin 𝒜.numCharts) :
    (∀ K ⊆ 𝒜.chartTarget a, IsCompact K → (K ∩ concentrationSet l (fun i => (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq) (𝒜.chartTarget a)).Finite) ∧
    EventuallyJetBoundedLocally P l (localConfigurationSeq 𝒟 p z a) (𝒜.chartTarget a \ concentrationSet l (fun i => (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq) (𝒜.chartTarget a)) ∧
    (∀ x ∈ 𝒜.chartTarget a \ concentrationSet l (fun i => (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq) (𝒜.chartTarget a), ∃ R > 0, ∀ k, ∃ M, ∀ᶠ i in (l : Filter ι),
      ∀ y ∈ ball x R, fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) k y ≤ M) ∧
    EventuallyJetBoundedPunctured P l (localConfigurationSeq 𝒟 p z a) (𝒜.chartTarget a) ∧
    ∀ x ∈ 𝒜.chartTarget a, ∃ R > 0, ball x R ⊆ 𝒜.chartTarget a ∧
      (∀ k, ∃ M, ∀ y ∈ ball x R \ {x}, ∀ᶠ i in (l : Filter ι),
        fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) k y ≤ M) ∧
      ∃ κ E, BoundedEnergyOnBall l (localConfigurationSeq 𝒟 p z a) x R ((𝒟.metric t').frame a) κ E :=
  (Fact.out : FieldSpinorLocalCompactness) r s V P (fun _ => 0) hP ι l (localConfigurationSeq 𝒟 p z a) (𝒜.chartTarget a) ((𝒟.metric t').frame a) _ actN ρN
    (wordValuesSeq 𝒟 p wd Bn z a) hactN hρN ((𝒟.metric t').frame_isSmoothOn a) (hfr a) (exists_ball_eventually_differentialInequalities hLp hD hTL hz b0 hb0 a)

end LocalConfigurationLimit
end MonopoleEquations
