import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedLevelLift

lemma smoothExtensionInto_toCompletedLevel {S A : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (σ : InnerProductScale S) (κ : ℝ → S → A) (h : σ.HasSmoothExtensionsInto κ) (m : ℕ) (hm : 8 ≤ m) (t : ℝ) (u : S) :
    σ.smoothExtensionInto m κ t (σ.toCompletedLevel m u) = κ t u := by
  have hex : ∃ f, σ.IsSmoothExtensionInto m κ f := h m hm
  have e : σ.smoothExtensionInto m κ = hex.choose := dif_pos hex
  rw [e]
  exact hex.choose_spec.2 t u

end CompletedLevelLift
open CompletedLevelLift

set_option maxHeartbeats 1600000 in
theorem extendedEquationZeroRealization_holds [Fact ConstraintExtensionIsAdmissible] [Fact CompletedPerturbationIsAdmissible] [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible] [Fact ExtendedEquationZeroIffSolution] [Fact GeometricIrreducibleIff]
    [Fact ScaledSystemValid] [Fact ScaledSystemAdmissible] [Fact LevelCompletionGaugeRegularity] [Fact DegreeWellDefined] [Fact ContinuousExtensionProperties] : OrientedCompletionRealizationZeroSet := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 E J ℛ hE
  have hV : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  obtain ⟨hok, hsol⟩ := ((Fact.out : ExtendedEquationZeroIffSolution) X 𝒜 r s V P hP B 𝒟 E hE).2 ℛ.scaledSystem ℛ.isGeometric ℛ.extensionTerm ℛ.constraintMap ℛ.isGeometricExtension
  obtain ⟨hPert, hκs, hκi, hFι, hgauge⟩ := (Fact.out : CompletedPerturbationIsAdmissible) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem
    ℛ.groupToAlgebra ℛ.isLevelCompletion E.numConstraints ℛ.extensionTerm ℛ.constraintMap hok
  obtain ⟨hAdm, hVal⟩ := (Fact.out : ScaledSystemAdmissible) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.groupToAlgebra ℛ.isLevelCompletion
  have hGV := hVal ℛ.isOpen_parameters
  have hDom := ((Fact.out : ExtensionDomainsAdmissible) X 𝒜 r s V P hP B 𝒟 E hE).1
  obtain ⟨hOI, hmem⟩ := (Fact.out : CompletedDomainOpenInvariant) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.groupToAlgebra ℛ.isLevelCompletion
    (𝒟.extensionDomain E) hDom
  have hX := (Fact.out : ConstraintExtensionIsAdmissible) _ _ _ _ _ ℛ.gaugeSystem hGV E.numConstraints (ThickeningData.completedPerturbation ℛ.scaledSystem 7 ℛ.extensionTerm)
    (ℛ.scaledSystem.configScale.smoothExtensionInto (7 + 1) ℛ.constraintMap) (ℛ.scaledSystem.configScale.completedDomain (7 + 1) (𝒟.extensionDomain E)) hOI
    ⟨hPert.contDiffOn.mono (subset_univ _), fun t x g _ => hPert.apply_action_eq t x g (mem_univ _),
      fun t x _ => hPert.isFiniteRankLimit_fderiv t x (mem_univ _)⟩ hκs.contDiffOn (fun t x g _ => hκi t x g)
  have hGood : ℛ.extendedSystem.IsOrientedIndexZero (augmentedLinearMap ℛ.stabilizedLinearization) := ⟨hX.1, hX.2.1 hAdm, hX.2.2.1 _ ℛ.orientation⟩
  have hZ : ∀ t u, (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.extendedSystem.zeroSet ↔ t ∈ J ∧ (t, u) ∈ 𝒟.extensionDomain E ∧
      E.IsSolution (𝒟.metric t) (𝒟.coupling t) (𝒟.perturbation t) (𝒟.configuration t u.1) ∧ (𝒟.metric t).HasTrivialStabilizer (𝒟.configuration t u.1) := by
    intro t u
    have hΩ := ((Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.groupToAlgebra ℛ.isLevelCompletion).2 t u
    have hIrr := (Fact.out : GeometricIrreducibleIff) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t u
    have hinj : Function.Injective (ℛ.scaledSystem.equationScale.toCompletedLevel 7) :=
      ((Fact.out : ContinuousExtensionProperties) _ ℛ.scaledSystem.equationScale _ ℛ.scaledSystem.equationScale 7 7).2.2.2.1
    have hκ := smoothExtensionInto_toCompletedLevel ℛ.scaledSystem.configScale ℛ.constraintMap hok.constraint_extendsSmoothly (7 + 1) le_rfl t u
    have hF : ℛ.gaugeSystem.fieldEquation t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) + ThickeningData.completedPerturbation ℛ.scaledSystem 7 ℛ.extensionTerm t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = 0 ↔
        ℛ.scaledSystem.equation t u + ℛ.extensionTerm t u = 0 := by
      rw [hFι t u]
      exact map_eq_zero_iff _ hinj
    show ((t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.gaugeSystem.domain ∩ ℛ.scaledSystem.configScale.completedDomain (7 + 1) (𝒟.extensionDomain E) ∧
      (ℛ.gaugeSystem.fieldEquation t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) + ThickeningData.completedPerturbation ℛ.scaledSystem 7 ℛ.extensionTerm t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u),
        ℛ.scaledSystem.configScale.smoothExtensionInto (7 + 1) ℛ.constraintMap t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)) = 0) ↔ _
    rw [Prod.mk_eq_zero, hF, hκ, hsol t u]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨h4, h5⟩ := hΩ.1 h1
      exact ⟨h4, (hmem t u).1 h2, h3, hIrr.1 h5⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨hΩ.2 ⟨h1, hIrr.2 h4⟩, (hmem t u).2 h2⟩, h3⟩
  have hgz : ∀ z ∈ ℛ.extendedSystem.zeroSet, ∃ γ u, ℛ.gaugeSystem.action z.1 γ z.2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u := fun z hz =>
    hgauge z.1 z.2 hz.1.1 (congrArg Prod.fst hz.2)
  refine ⟨hGood, hZ, hgz, ?_⟩
  intro t hno n
  have hDB := (Fact.out : DegreeWellDefined) _ _ _ _ _ ℛ.extendedSystem (augmentedLinearMap ℛ.stabilizedLinearization) hGood t
  have hempty : ℛ.extendedSystem.zeroSetOn {t} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨t', x⟩ ⟨hz, ht⟩
    obtain rfl : t' = t := ht
    obtain ⟨γ, u, hγ⟩ := hgz _ hz
    have hz' : (t', ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.extendedSystem.zeroSet := by
      have e : ℛ.extendedSystem.action t' γ x = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u := hγ
      rw [← e]
      have hXv : ℛ.extendedSystem.IsAdmissible := hX.1
      refine ⟨hXv.act_mem_domain t' x γ hz.1, ?_⟩
      show ℛ.extendedSystem.fieldEquation t' (ℛ.extendedSystem.action t' γ x) = 0
      rw [hXv.equation_act t' x γ hz.1, show ℛ.extendedSystem.fieldEquation t' x = 0 from hz.2, map_zero]
    obtain ⟨-, h2, h3, -⟩ := (hZ t' u).1 hz'
    exact hno _ h3 h2
  have h0 := hDB.2.1 hempty
  exact ⟨fun h => hDB.2.2.1 _ _ h h0, fun h => h ▸ h0⟩

instance instFactExtendedRealizationZeros
    [Fact ConstraintExtensionIsAdmissible] [Fact CompletedPerturbationIsAdmissible] [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible] [Fact ExtendedEquationZeroIffSolution] [Fact GeometricIrreducibleIff]
    [Fact ScaledSystemValid] [Fact ScaledSystemAdmissible] [Fact LevelCompletionGaugeRegularity] [Fact DegreeWellDefined] [Fact ContinuousExtensionProperties] : Fact OrientedCompletionRealizationZeroSet :=
  ⟨extendedEquationZeroRealization_holds⟩
end MonopoleEquations
