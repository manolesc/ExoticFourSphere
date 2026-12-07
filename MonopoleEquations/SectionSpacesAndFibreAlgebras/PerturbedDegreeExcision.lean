import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedSystemZeros
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedDegree

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))

variable (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) {N} (hN : IsEquivariantPointwisePerturbation B N)
include hP hN

theorem mem_completedDomain_of_action_eq [Fact RealizationPerturbationAdmissible] (O O' : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O) (hO' : 𝒟.IsAdmissibleDomain O')
    (z : ℝ × ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) (γ : ℛ.gaugeGroup) (u : B.configCocycle.smoothSections) (hu : ℛ.gaugeSystem.action z.1 γ z.2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)
    (h : (z.1, u) ∈ O') : z ∈ ℛ.completedDomain O' := by
  have hP' := ((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O' hO'
  have h1 : (z.1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.completedDomain O' := (hP'.2.1 z.1 u).mpr h
  have h2 : (z.1, ℛ.gaugeSystem.action z.1 γ⁻¹ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)) ∈ ℛ.completedDomain O' := hP'.1.2 z.1 _ γ⁻¹ h1
  have h3 : ℛ.gaugeSystem.action z.1 γ⁻¹ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = z.2 := by
    rw [← hu]; exact action_inv_action ℛ hP hN O hO z.1 γ z.2
  exact (congrArg (fun x => (z.1, x) ∈ ℛ.completedDomain O') h3).mp h2

theorem perturbedSystem_opInv_completedDomain [Fact RealizationPerturbationAdmissible] (O O' : Set (ℝ × B.configCocycle.smoothSections)) (hO' : 𝒟.IsAdmissibleDomain O') :
    (ℛ.perturbedSystem N O).IsOpenInvariant (ℛ.completedDomain O') :=
  (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O' hO').1

theorem hasPerturbedDegree_zero_of_forall_not_solution [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact DegreeWellDefined] (O : Set (ℝ × B.configCocycle.smoothSections))
    (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (h : ∀ u, ¬ 𝒟.IsSolutionInDomain N O (t, u)) : ℛ.HasPerturbedDegree N O t 0 := by
  have hDB := (Fact.out : DegreeWellDefined) _ _ _ _ _ (ℛ.perturbedSystem N O) ℛ.referenceOperator (perturbedSystem_good ℛ hP hN O hO) t
  refine hDB.2.1 ?_
  ext ⟨t₁, x⟩
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hz, hz1⟩
  obtain rfl := mem_singleton_iff.mp hz1
  obtain ⟨γ, u, -, -, hzero⟩ := exists_action_eq_toCompletedLevel_of_mem_zeros ℛ hP hN O hO _ hz
  exact h u hzero

theorem hasPerturbedDegree_excision_add [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact DegreeExcisionAdditivity] (O : Set (ℝ × B.configCocycle.smoothSections))
    (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (O₁ O₂ : Set (ℝ × B.configCocycle.smoothSections)) (n₁ n₂ : ℤ) (hO₁ : 𝒟.IsAdmissibleDomain O₁) (hO₂ : 𝒟.IsAdmissibleDomain O₂)
    (hs₁ : O₁ ⊆ O) (hs₂ : O₂ ⊆ O) :
    ((∀ u, 𝒟.IsSolutionInDomain N O (t, u) → (t, u) ∈ O₁) → (ℛ.HasPerturbedDegree N O t n₁ ↔ ℛ.HasPerturbedDegree N O₁ t n₁)) ∧
    (Disjoint O₁ O₂ → (∀ u, 𝒟.IsSolutionInDomain N O (t, u) → (t, u) ∈ O₁ ∪ O₂) → ℛ.HasPerturbedDegree N O₁ t n₁ →
      ℛ.HasPerturbedDegree N O₂ t n₂ → ℛ.HasPerturbedDegree N O t (n₁ + n₂)) := by
  have hA := (Fact.out : DegreeExcisionAdditivity) _ _ _ _ _ (ℛ.perturbedSystem N O) ℛ.referenceOperator (perturbedSystem_good ℛ hP hN O hO) t (ℛ.completedDomain O₁) (ℛ.completedDomain O₂)
    n₁ n₂ (perturbedSystem_opInv_completedDomain ℛ hP hN O O₁ hO₁) (perturbedSystem_opInv_completedDomain ℛ hP hN O O₂ hO₂)
  have e₁ := congrArg (fun 𝒢 => 𝒢.HasDegree ℛ.referenceOperator t n₁) (perturbedSystem_restrict_completedDomain ℛ N hs₁)
  have e₂ := congrArg (fun 𝒢 => 𝒢.HasDegree ℛ.referenceOperator t n₂) (perturbedSystem_restrict_completedDomain ℛ N hs₂)
  refine ⟨fun h => ?_, fun hd hcov h1 h2 => ?_⟩
  · have hsub : (ℛ.perturbedSystem N O).zeroSetOn {t} ⊆ ℛ.completedDomain O₁ := by
      rintro ⟨t₁, x⟩ ⟨hz, hz1⟩
      obtain rfl := mem_singleton_iff.mp hz1
      obtain ⟨γ, u, hu, -, hzero⟩ := exists_action_eq_toCompletedLevel_of_mem_zeros ℛ hP hN O hO _ hz
      exact mem_completedDomain_of_action_eq ℛ hP hN O O₁ hO hO₁ _ γ u hu (h u hzero)
    exact (hA.1 hsub).trans (Iff.of_eq e₁)
  · have hsub : (ℛ.perturbedSystem N O).zeroSetOn {t} ⊆ ℛ.completedDomain O₁ ∪ ℛ.completedDomain O₂ := by
      rintro ⟨t₁, x⟩ ⟨hz, hz1⟩
      obtain rfl := mem_singleton_iff.mp hz1
      obtain ⟨γ, u, hu, -, hzero⟩ := exists_action_eq_toCompletedLevel_of_mem_zeros ℛ hP hN O hO _ hz
      rcases hcov u hzero with h' | h'
      · exact Or.inl (mem_completedDomain_of_action_eq ℛ hP hN O O₁ hO hO₁ _ γ u hu h')
      · exact Or.inr (mem_completedDomain_of_action_eq ℛ hP hN O O₂ hO hO₂ _ γ u hu h')
    exact hA.2 (disjoint_completedDomain ℛ hd) hsub ((Iff.of_eq e₁).mpr h1) ((Iff.of_eq e₂).mpr h2)

end PerturbedDegree
end MonopoleEquations
