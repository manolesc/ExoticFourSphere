import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedDegreeSignCount
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedDegree

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}

theorem hasPerturbedDegree_properties [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact RealizationSignProperties] [Fact DegreeWellDefined] [Fact DegreeExcisionAdditivity] [Fact SignedZeroCountEqSumSigns]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (hN : IsEquivariantPointwisePerturbation B N) (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (ht : t ∈ J) :
    (∀ m n, ℛ.HasPerturbedDegree N O t m → ℛ.HasPerturbedDegree N O t n → m = n) ∧ (𝒟.IsCompactModuloGauge N O {t} → ∃ n, ℛ.HasPerturbedDegree N O t n) ∧
    ((∀ u, ¬ 𝒟.IsSolutionInDomain N O (t, u)) → ℛ.HasPerturbedDegree N O t 0) ∧
    (∀ t' n, uIcc t t' ⊆ J → 𝒟.IsCompactModuloGauge N O (uIcc t t') → ℛ.HasPerturbedDegree N O t n → ℛ.HasPerturbedDegree N O t' n) ∧
    (∀ (n : ℕ) (u : Fin n → B.configCocycle.smoothSections), (∀ i, 𝒟.IsSolutionInDomain N O (t, u i) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t (u i).1) ∧
        (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t (u i).1)) →
      (∀ i j, (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t (u i).1) (𝒟.configuration t (u j).1) → i = j) →
      (∀ v, 𝒟.IsSolutionInDomain N O (t, v) → ∃ i, (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t (u i).1) (𝒟.configuration t v.1)) →
      ℛ.HasPerturbedDegree N O t (∑ i, ℛ.configurationSign N t (u i))) ∧
    ∀ O₁ O₂ n₁ n₂, 𝒟.IsAdmissibleDomain O₁ → 𝒟.IsAdmissibleDomain O₂ → O₁ ⊆ O → O₂ ⊆ O →
      ((∀ u, 𝒟.IsSolutionInDomain N O (t, u) → (t, u) ∈ O₁) → (ℛ.HasPerturbedDegree N O t n₁ ↔ ℛ.HasPerturbedDegree N O₁ t n₁)) ∧
      (Disjoint O₁ O₂ → (∀ u, 𝒟.IsSolutionInDomain N O (t, u) → (t, u) ∈ O₁ ∪ O₂) → ℛ.HasPerturbedDegree N O₁ t n₁ →
        ℛ.HasPerturbedDegree N O₂ t n₂ → ℛ.HasPerturbedDegree N O t (n₁ + n₂)) := by
  have hG := perturbedSystem_good ℛ hP hN O hO
  have hDB := (Fact.out : DegreeWellDefined) _ _ _ _ _ (ℛ.perturbedSystem N O) ℛ.referenceOperator hG t
  have hZ := (Fact.out : RealizationZerosProperties) X 𝒜 r s V P hP B 𝒟 J ℛ N hN O hO
  refine ⟨hDB.2.2.1, fun hc => hDB.2.2.2.1.mp ?_, hasPerturbedDegree_zero_of_forall_not_solution ℛ hP hN O hO t, ?_,
    hasPerturbedDegree_sum_signs_of_regular ℛ hP hN O hO t ht, fun O₁ O₂ n₁ n₂ hO₁ hO₂ hs₁ hs₂ =>
      hasPerturbedDegree_excision_add ℛ hP hN O hO t O₁ O₂ n₁ n₂ hO₁ hO₂ hs₁ hs₂⟩
  · exact hZ.2.2.2 {t} (singleton_subset_iff.mpr ht) isCompact_singleton hc
  · intro t' n hJ hc hd
    exact hDB.2.2.2.2.1 t' n (hZ.2.2.2 _ hJ isCompact_uIcc hc) hd

end PerturbedDegree

theorem exists_gaugeTheoreticDegree [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact RealizationSignProperties] [Fact DegreeWellDefined] [Fact DegreeExcisionAdditivity]
    [Fact SignedZeroCountEqSumSigns] : GaugeDegreeProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 J ℛ N hN O hO t ht
  exact PerturbedDegree.hasPerturbedDegree_properties ℛ hP hN O hO t ht

instance instFactGaugeDegreeProperties
    [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact RealizationSignProperties] [Fact DegreeWellDefined] [Fact DegreeExcisionAdditivity] [Fact SignedZeroCountEqSumSigns] :
    Fact GaugeDegreeProperties := ⟨exists_gaugeTheoreticDegree⟩

end MonopoleEquations
