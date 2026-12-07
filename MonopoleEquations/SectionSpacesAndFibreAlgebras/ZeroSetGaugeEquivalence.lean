import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartTransitionSmoothSections
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace ZeroSetRegularity

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {J : Set ℝ} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}

lemma scaledSystem_isAdmissible [Fact ScaledSystemValid] (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) : ℛ.scaledSystem.IsAdmissible :=
  (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric

lemma perturbation_toCompletedLevel_eq_neg [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties] (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J)
    (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (u : B.configCocycle.smoothSections) (u' : B.equationCocycle.smoothSections)
    (hu' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = N t a x (u.1 a x).snd) :
    ℛ.perturbationTerm N t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = -ℛ.scaledSystem.equationScale.toCompletedLevel 7 u' := by
  have hK := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have h := ((Fact.out : SmoothCompositionDifferentiable) X 𝒜 (ConfigurationFibre r s V) B.configCocycle hK.1 (EquationFibre r s V) B.equationCocycle hK.2.1 ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale
    ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ (isFibrewise_perturbation_comp_snd hN) (7 + 1) le_rfl).1.2 t u u' hu'
  show -ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7 (superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y w => N t a y w.snd) t
    (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)) = _
  rw [h, inclusion_toCompletedLevel _ (Nat.le_succ 7)]

variable [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity]

lemma exists_action_eq_iff_isGaugeEquivalent (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ) (u u' : B.configCocycle.smoothSections) :
    (∃ γ, ℛ.gaugeSystem.action t γ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u') ↔
      (𝒟.metric t).IsGaugeEquivalent (𝒟.configuration t u.1) (𝒟.configuration t u'.1) := by
  have hV := scaledSystem_isAdmissible hP ℛ
  have hG := (Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hVal := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hD := (Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨g, hg, -, hgu⟩ := hG.1 t γ u u' hγ
    exact (hD.2.2.2.2.1 u u').1 ⟨g, hg, hgu⟩
  · intro h
    obtain ⟨w, hw, hwu⟩ := (hD.2.2.2.2.1 u u').2 h
    obtain ⟨γ, hγ⟩ := hVal.1 w hw
    exact ⟨γ, by rw [(hVal.2.1 w γ hγ).2.1 t u, hwu]⟩

variable [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties] [Fact GeometricIrreducibleIff] [Fact RealizationPerturbationAdmissible]

lemma mem_zeroSet_iff (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (hN : IsEquivariantPointwisePerturbation B N) (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O)
    (t : ℝ) (u : B.configCocycle.smoothSections) :
    (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N O).zeroSet ↔
      t ∈ J ∧ 𝒟.IsSolutionInDomain N O (t, u) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1) := by
  obtain ⟨u', hu'⟩ := exists_smoothSection_perturbation_comp hN t u
  have hV := scaledSystem_isAdmissible hP ℛ
  have hΩ := ((Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2 t u
  have hIrr := (Fact.out : GeometricIrreducibleIff) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t u
  have hdom := (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.1 t u
  have hF := (((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2.2.2.2 t u).1
  have hD := (Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t
  have hsol : ℛ.gaugeSystem.fieldEquation t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) + ℛ.perturbationTerm N t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = 0 ↔
      (𝒟.metric t).IsPerturbedSolution (𝒟.coupling t) (𝒟.perturbation t) (N t) (𝒟.configuration t u.1) := by
    rw [hF, perturbation_toCompletedLevel_eq_neg hP ℛ hN t u u' hu', ← sub_eq_add_neg, ← map_sub,
      map_eq_zero_iff _ (toCompletedLevel_injective _ _), sub_eq_zero]
    constructor
    · intro h
      refine ⟨hD.1 u, fun a x hx => ?_⟩
      have e := congrArg (fun v : B.equationCocycle.smoothSections => v.1 a x) h
      rw [(hD.2.2.2.2.2.2 u a x hx).1] at e
      rw [e, hu' a x hx]
      rfl
    · rintro ⟨-, h⟩
      apply smoothSections_ext
      intro a x hx
      rw [(hD.2.2.2.2.2.2 u a x hx).1, hu' a x hx, h a x hx]
      rfl
  show ((t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.gaugeSystem.domain ∩ ℛ.completedDomain O ∧
    ℛ.gaugeSystem.fieldEquation t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) + ℛ.perturbationTerm N t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = 0) ↔ _
  constructor
  · rintro ⟨⟨hΩ', hd⟩, hs⟩
    obtain ⟨h1, h2⟩ := hΩ.1 hΩ'
    exact ⟨h1, ⟨hdom.1 hd, hsol.1 hs⟩, hIrr.1 h2⟩
  · rintro ⟨h1, ⟨h3, h4⟩, h2⟩
    exact ⟨⟨hΩ.2 ⟨h1, hIrr.2 h2⟩, hdom.2 h3⟩, hsol.2 h4⟩

end ZeroSetRegularity
end MonopoleEquations
