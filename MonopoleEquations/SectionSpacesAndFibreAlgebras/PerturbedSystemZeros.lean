import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedSystemCompletedDomain
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedDegree

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))

theorem surjective_of_prod_isInvertible {E F L' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup L'] [NormedSpace ℝ L'] (A : E →L[ℝ] F) (C : E →L[ℝ] L')
    (h : (A.prod C).IsInvertible) : Function.Surjective A := by
  obtain ⟨e, he⟩ := h
  intro y
  refine ⟨e.symm (y, 0), ?_⟩
  have h1 : (A.prod C) (e.symm (y, 0)) = (y, 0) := by rw [← he]; simp
  exact congrArg Prod.fst h1

variable (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) {N} (hN : IsEquivariantPointwisePerturbation B N)
include hP hN

theorem perturbedSystem_good [Fact RealizationPerturbationAdmissible] (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O) : (ℛ.perturbedSystem N O).IsOrientedIndexZero ℛ.referenceOperator :=
  (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.2

theorem exists_action_eq_toCompletedLevel_of_mem_zeros [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O)
    (z : ℝ × ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) (hz : z ∈ (ℛ.perturbedSystem N O).zeroSet) :
    ∃ γ u, ℛ.gaugeSystem.action z.1 γ z.2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u ∧ z.1 ∈ J ∧ 𝒟.IsSolutionInDomain N O (z.1, u) := by
  have hZ := (Fact.out : RealizationZerosProperties) X 𝒜 r s V P hP B 𝒟 J ℛ N hN O hO
  obtain ⟨γ, u, hu⟩ := hZ.2.1 z hz
  have hv := (perturbedSystem_good ℛ hP hN O hO).isAdmissible
  have h1 : (z.1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N O).zeroSet := by
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun x => (z.1, x) ∈ (ℛ.perturbedSystem N O).domain) hu).mp (hv.act_mem_domain z.1 z.2 γ hz.1)
    · have h3 := hv.equation_act z.1 z.2 γ hz.1
      have h4 : (ℛ.perturbedSystem N O).equationAction γ ((ℛ.perturbedSystem N O).fieldEquation z.1 z.2) = 0 := by
        rw [hz.2, map_zero]
      exact (congrArg (fun x => (ℛ.perturbedSystem N O).fieldEquation z.1 x = 0) hu).mp (h3.trans h4)
  obtain ⟨hJ, hzero, -⟩ := (hZ.1 z.1 u).mp h1
  exact ⟨γ, u, hu, hJ, hzero⟩

theorem action_inv_action [Fact RealizationPerturbationAdmissible] (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (γ : ℛ.gaugeGroup)
    (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) : ℛ.gaugeSystem.action t γ⁻¹ (ℛ.gaugeSystem.action t γ x) = x := by
  have hv := (perturbedSystem_good ℛ hP hN O hO).isAdmissible
  have h1 : ℛ.gaugeSystem.action t (γ⁻¹ * γ) x = ℛ.gaugeSystem.action t γ⁻¹ (ℛ.gaugeSystem.action t γ x) := hv.act_mul t γ⁻¹ γ x
  have h2 : ℛ.gaugeSystem.action t 1 x = x := hv.act_one t x
  rw [← h1, inv_mul_cancel, h2]

end PerturbedDegree
end MonopoleEquations
