import MonopoleEquations.BubblingCompactness.LocalConfigurationSequences
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

set_option maxHeartbeats 1600000 in
theorem hasLocalCurvatureEstimates_of_localDifferentialInequalitySystem [Fact LocalDifferentialInequalitySystem] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (κ : ℝ)
    (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P) {Lp Lm Gp Sp Sneg} (hW : DeformationConnectionSplitting P Lp Lm Gp Sp Sneg) {n : ℕ}
    (wd : Fin n → OperatorWord 𝒜 r s V)
    (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V)
    (h1 : IsSkewAdjointRepresentation ρN) (h2 : ∀ ξ v b, ρN ξ v b = Lp ξ (v b))
    (h3 : ∀ w, w ∈ range wd ↔ w = .field ∨ ∃ i, w ∈ (p.word i).subwords) : HasLocalCurvatureEstimates 𝒟 p κ wd ρN :=
  (Fact.out : LocalDifferentialInequalitySystem) r s V X P 𝒜 B 𝒟 hP p κ hp hpx Lp Lm Gp Sp Sneg hW n wd ρN h1 h2 h3

end LocalConfigurationLimit
end MonopoleEquations
