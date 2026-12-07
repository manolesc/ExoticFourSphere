import MonopoleEquations.SectionSpacesAndFibreAlgebras.RealizationIsomorphismCongruence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationIsomorphism

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {𝒟 𝒟' : DeformationPath B} {J J' : Set ℝ}

theorem mem_domain_toCompletedLevel_iff (hV : ScaledSystemValid) (hSG : LevelCompletionGaugeRegularity) (hI : GeometricIrreducibleIff) (hRP : RealizationPerturbationAdmissible) (hP : P.IsQuaternionicUnitary)
    (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) {O : Set (ℝ × B.configCocycle.smoothSections)} (hO : 𝒟.IsAdmissibleDomain O)
    (t : ℝ) (u : B.configCocycle.smoothSections) : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N O).domain ↔
      (t ∈ J ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1)) ∧ (t, u) ∈ O := by
  have h1 := (hSG _ _ _ _ _ ℛ.scaledSystem (hV X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric) 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2 t u
  have h2 := ((hRP X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.1 t u
  have h3 := hI X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t u
  exact and_congr (h1.trans (and_congr Iff.rfl h3)) h2

theorem apply_mem_domain_of_mem_zeroSet (hV : ScaledSystemValid) (hSG : LevelCompletionGaugeRegularity) (hI : GeometricIrreducibleIff) (hRP : RealizationPerturbationAdmissible) (hZ : RealizationZerosProperties)
    (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (ℛ' : OrientedCompletedRealization 𝒟' J') {N N' : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N)
    (hN' : IsEquivariantPointwisePerturbation B N') {O O' : Set (ℝ × B.configCocycle.smoothSections)} (hO : 𝒟.IsAdmissibleDomain O) (hO' : 𝒟'.IsAdmissibleDomain O') {t t' : ℝ}
    (ht' : t' ∈ J') (φ : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) → ℛ'.scaledSystem.configScale.CompletedLevel (7 + 1))
    (hφ : ∀ u : B.configCocycle.smoothSections, ∃ u' : B.configCocycle.smoothSections, φ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u' ∧
      ((𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1) → (𝒟'.metric t').HasTrivialStabilizer (𝒟'.configuration t' u'.1)) ∧ ((t, u) ∈ O → (t', u') ∈ O'))
    (fwd : ∀ γ, ∃ γ', ∀ x, ℛ'.gaugeSystem.action t' γ' (φ x) = φ (ℛ.gaugeSystem.action t γ x))
    (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) (hx : (t, x) ∈ (ℛ.perturbedSystem N O).zeroSet) : (t', φ x) ∈ (ℛ'.perturbedSystem N' O').domain := by
  have g := ((hRP X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.2.isAdmissible
  have g' := ((hRP X 𝒜 r s V P hP B 𝒟' J' ℛ' N' hN').2 O' hO').2.2.isAdmissible
  obtain ⟨γ, u, hu⟩ := (hZ X 𝒜 r s V P hP B 𝒟 J ℛ N hN O hO).2.1 _ hx
  have hu' : ℛ.gaugeSystem.action t γ x = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u := hu
  have h1 : (t, ℛ.gaugeSystem.action t γ x) ∈ (ℛ.perturbedSystem N O).domain := g.act_mem_domain t x γ hx.1
  have h2 := (mem_domain_toCompletedLevel_iff hV hSG hI hRP hP ℛ hN hO t u).1 (hu' ▸ h1)
  obtain ⟨u', e1, e2, e3⟩ := hφ u
  have h3 := (mem_domain_toCompletedLevel_iff hV hSG hI hRP hP ℛ' hN' hO' t' u').2 ⟨⟨ht', e2 h2.1.2⟩, e3 h2.2⟩
  obtain ⟨γ', hγ'⟩ := fwd γ
  have e4 : (ℛ'.perturbedSystem N' O').action t' γ' (φ x) = ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u' :=
    (hγ' x).trans ((congrArg φ hu').trans e1)
  have h4 := g'.act_mem_domain t' _ γ'⁻¹ h3
  have e5 : (ℛ'.perturbedSystem N' O').action t' γ'⁻¹ (ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u') = φ x := by
    refine (congrArg _ e4.symm).trans ((g'.act_mul t' γ'⁻¹ γ' (φ x)).symm.trans ?_)
    exact (congrArg (fun k => (ℛ'.perturbedSystem N' O').action t' k (φ x)) (inv_mul_cancel γ')).trans (g'.act_one t' _)
  exact e5 ▸ h4
end RealizationIsomorphism
end MonopoleEquations
