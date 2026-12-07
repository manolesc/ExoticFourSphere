import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedDegreeExcision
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

theorem hasPerturbedDegree_sum_signs_of_regular [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact RealizationSignProperties] [Fact DegreeWellDefined] [Fact SignedZeroCountEqSumSigns]
    (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (ht : t ∈ J) (n : ℕ) (u : Fin n → B.configCocycle.smoothSections)
    (hu : ∀ i, 𝒟.IsSolutionInDomain N O (t, u i) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t (u i).1) ∧
      (𝒟.metric t).IsRegular (𝒟.coupling t) (N t) (𝒟.configuration t (u i).1))
    (hinj : ∀ i j, (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t (u i).1) (𝒟.configuration t (u j).1) → i = j)
    (hcov : ∀ v, 𝒟.IsSolutionInDomain N O (t, v) → ∃ i, (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t (u i).1) (𝒟.configuration t v.1)) :
    ℛ.HasPerturbedDegree N O t (∑ i, ℛ.configurationSign N t (u i)) := by
  have hG := perturbedSystem_good ℛ hP hN O hO
  have hv := hG.isAdmissible
  have hDB := (Fact.out : DegreeWellDefined) _ _ _ _ _ (ℛ.perturbedSystem N O) ℛ.referenceOperator hG t
  have hZ := (Fact.out : RealizationZerosProperties) X 𝒜 r s V P hP B 𝒟 J ℛ N hN O hO
  have hSg := (Fact.out : RealizationSignProperties) X 𝒜 r s V P hP B 𝒟 J ℛ N hN t ht
  have hs := ((Fact.out : SignedZeroCountEqSumSigns) _ _ _ _ _ (ℛ.perturbedSystem N O) ℛ.referenceOperator hG t).2 n
    (fun i => ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u i)) ?_ ?_ ?_
  · have e : ∑ i, ℛ.configurationSign N t (u i) = (ℛ.perturbedSystem N O).signedZeroCount ℛ.referenceOperator t := by rw [hs.2]; rfl
    show (ℛ.perturbedSystem N O).HasDegree ℛ.referenceOperator t _
    rw [e]
    exact hDB.1 hs.1
  · intro i
    refine ⟨(hZ.1 t (u i)).mpr ⟨ht, (hu i).1, (hu i).2.1⟩, ?_⟩
    exact surjective_of_prod_isInvertible ((ℛ.perturbedSystem N O).linearizedEquation t _) ((ℛ.perturbedSystem N O).gaugeFixing t _) ((hSg (u i)).1.mp (hu i).2.2)
  · intro i j g h
    exact hinj i j ((hZ.2.2.1 t (u i) (u j)).mp ⟨g, h.symm⟩)
  · intro y hy
    obtain ⟨γ, v, hγ, -, hzero⟩ := exists_action_eq_toCompletedLevel_of_mem_zeros ℛ hP hN O hO (t, y) hy
    obtain ⟨i, hi⟩ := hcov v hzero
    obtain ⟨γ', hγ'⟩ := (hZ.2.2.1 t (u i) v).mpr hi
    refine ⟨i, γ⁻¹ * γ', ?_⟩
    have h1 : ℛ.gaugeSystem.action t (γ⁻¹ * γ') (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u i)) =
        ℛ.gaugeSystem.action t γ⁻¹ (ℛ.gaugeSystem.action t γ' (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u i))) := hv.act_mul t γ⁻¹ γ' _
    have h2 : ℛ.gaugeSystem.action t γ⁻¹ (ℛ.gaugeSystem.action t γ y) = y := action_inv_action ℛ hP hN O hO t γ y
    show y = ℛ.gaugeSystem.action t (γ⁻¹ * γ') (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u i))
    rw [h1, hγ', ← hγ, h2]

end PerturbedDegree
end MonopoleEquations
