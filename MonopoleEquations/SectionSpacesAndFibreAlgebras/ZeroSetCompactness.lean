import MonopoleEquations.SectionSpacesAndFibreAlgebras.ZeroSetSmoothRepresentative
import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetSeminormConvergence
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace ZeroSetRegularity

lemma action_mem_zeroSet {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G} (hv : 𝒢.IsAdmissible) (z : ℝ × X) (g : G) (hz : z ∈ 𝒢.zeroSet) :
    (z.1, 𝒢.action z.1 g z.2) ∈ 𝒢.zeroSet :=
  ⟨hv.act_mem_domain _ _ g hz.1, by rw [hv.equation_act _ _ g hz.1, hz.2, map_zero]⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {J : Set ℝ} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}
variable [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionGlobalAxioms]
  [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap] [Fact RealizationPerturbationAdmissible] [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties]
  [Fact InclusionProperties] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact SecondCountableCompletedLevel] [Fact AtlasShrinkingExists]

lemma isCompact_zeroSetOn_of_isCompact (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (hN : IsEquivariantPointwisePerturbation B N) (O : Set (ℝ × B.configCocycle.smoothSections)) (hO : 𝒟.IsAdmissibleDomain O) :
    ∀ S ⊆ J, IsCompact S → 𝒟.IsCompactModuloGauge N O S → IsCompact ((ℛ.perturbedSystem N O).orbitZeroSetOn S) := by
  intro S hSJ hS hC
  have hV := scaledSystem_isAdmissible hP ℛ
  have hPre := (Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hGood := (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO).2.2
  have hW := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ (ℛ.perturbedSystem N O) hGood.isAdmissible).1
  have hsep := (Fact.out : SecondCountableCompletedLevel) _ ℛ.scaledSystem.configScale hV.config_isAdmissible.hasCompactEmbedding (7 + 1)
  refine (((Fact.out : OrbitZeroSetCompactIffCompactLift) _ _ _ _ _ (ℛ.perturbedSystem N O) hW S hS).2 hsep).1 ?_
  intro z hz
  have hsm : ∀ n, ∃ γ u, ℛ.gaugeSystem.action (z n).1 γ (z n).2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u := fun n =>
    exists_action_eq_smooth_of_mem_zeroSet hP ℛ hN O (z n) (hz n).1
  choose γ u hγu using hsm
  have hZ : ∀ n, ((z n).1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u n)) ∈ (ℛ.perturbedSystem N O).zeroSet := by
    intro n
    have := action_mem_zeroSet hGood.isAdmissible (z n) (γ n) (hz n).1
    rw [← hγu n]
    exact this
  have hZ' := fun n => (mem_zeroSet_iff hP ℛ hN O hO (z n).1 (u n)).1 (hZ n)
  obtain ⟨φ, u', z0, hφ, hz0, hz0S, ht, hCI, hge⟩ :=
    hC.exists_subseq_tendstoInSmoothTopology (fun n => ((z n).1, u n)) (fun n => ⟨(hZ' n).2.1, (hz n).2⟩)
  have hg' : ∀ n, ∃ γ', ℛ.gaugeSystem.action (z (φ n)).1 γ' (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u (φ n))) =
      ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u' n) := fun n => (exists_action_eq_iff_isGaugeEquivalent hP ℛ _ _ _).2 (hge n)
  choose γ' hγ' using hg'
  refine ⟨φ, fun n => γ' n * γ (φ n), (z0.1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) z0.2),
    ⟨(mem_zeroSet_iff hP ℛ hN O hO z0.1 z0.2).2 ⟨hSJ hz0S, hz0, hC.isIrreducible_of_isSolutionInDomain z0 hz0 hz0S⟩, hz0S⟩, hφ, ?_⟩
  have heq : ∀ n, ℛ.gaugeSystem.action (z (φ n)).1 (γ' n * γ (φ n)) (z (φ n)).2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u' n) := by
    intro n
    rw [hPre.action_mul, hγu, hγ']
  have hfun : (fun n => ((z (φ n)).1, (ℛ.perturbedSystem N O).action (z (φ n)).1 (γ' n * γ (φ n)) (z (φ n)).2)) =
      fun n => ((z (φ n)).1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (u' n)) := funext fun n => by
    rw [← heq n]
    rfl
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  have hT : Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z0.1) := ht
  exact Tendsto.congr (fun n => (congrFun hfun n).symm)
    (hT.prodMk_nhds (tendsto_toCompletedLevel_of_smoothConvergence _ ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm K (7 + 1) u' z0.2 hCI))

end ZeroSetRegularity
end MonopoleEquations
