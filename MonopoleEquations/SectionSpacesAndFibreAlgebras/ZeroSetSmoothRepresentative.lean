import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoulombGaugeBootstrap
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ZeroSetGaugeEquivalence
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
variable [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap] [Fact RealizationPerturbationAdmissible]
  [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties] [Fact InclusionProperties]

lemma add_eq_of_add_add_neg_eq_zero {M : Type} [AddCommGroup M] (a b c d e : M) (h : c + a + b + -d = 0) (he : e = d - c) :
    a + b = e := by
  rw [he, ← sub_eq_zero, ← h]; abel

lemma exists_action_eq_smooth_of_mem_zeroSet (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (hN : IsEquivariantPointwisePerturbation B N) (O : Set (ℝ × B.configCocycle.smoothSections)) :
    ∀ z ∈ (ℛ.perturbedSystem N O).zeroSet, ∃ γ u, ℛ.gaugeSystem.action z.1 γ z.2 = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u := by
  intro z hz
  obtain ⟨t, x⟩ := z
  have hz' : ((t, x) ∈ ℛ.gaugeSystem.domain ∩ ℛ.completedDomain O ∧ ℛ.gaugeSystem.fieldEquation t x + ℛ.perturbationTerm N t x = 0) := hz
  have hV := scaledSystem_isAdmissible hP ℛ
  have hPre := (Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hVal := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hlocalSlice := (Fact.out : LevelCompletionLocalSlice) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hPert := ((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN).1
  have hK := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hΩ := hz'.1.1
  rw [ℛ.isLevelCompletion.domain_eq] at hΩ
  obtain ⟨w, ξ, -, -, hδ⟩ := hlocalSlice.1 t x hΩ.2.1 1 one_pos
  obtain ⟨x1, hx1⟩ : ∃ x1, ℛ.gaugeSystem.action t (ℛ.gaugeSystem.expMap ξ) x = x1 := ⟨_, rfl⟩
  rw [hx1] at hδ
  have hF1 : ℛ.gaugeSystem.fieldEquation t x1 + ℛ.perturbationTerm N t x1 = 0 := by
    have e1 := hPre.fieldEquation_action t x (ℛ.gaugeSystem.expMap ξ)
    have e2 : ℛ.perturbationTerm N t (ℛ.gaugeSystem.action t (ℛ.gaugeSystem.expMap ξ) x) = ℛ.gaugeSystem.equationAction (ℛ.gaugeSystem.expMap ξ) (ℛ.perturbationTerm N t x) :=
      hPert.apply_action_eq t x (ℛ.gaugeSystem.expMap ξ) (mem_univ _)
    subst hx1
    calc _ = ℛ.gaugeSystem.equationAction (ℛ.gaugeSystem.expMap ξ) (ℛ.gaugeSystem.fieldEquation t x) + ℛ.gaugeSystem.equationAction (ℛ.gaugeSystem.expMap ξ) (ℛ.perturbationTerm N t x) :=
          congrArg₂ (· + ·) e1 e2
      _ = ℛ.gaugeSystem.equationAction (ℛ.gaugeSystem.expMap ξ) (ℛ.gaugeSystem.fieldEquation t x + ℛ.perturbationTerm N t x) := (map_add (ℛ.gaugeSystem.equationAction (ℛ.gaugeSystem.expMap ξ)) (ℛ.gaugeSystem.fieldEquation t x) (ℛ.perturbationTerm N t x)).symm
      _ = 0 := (congrArg (⇑(ℛ.gaugeSystem.equationAction (ℛ.gaugeSystem.expMap ξ))) hz'.2).trans (map_zero _)
  let g : ∀ m, ℛ.scaledSystem.configScale.CompletedLevel m → ℛ.scaledSystem.equationScale.CompletedLevel m := fun m =>
    superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale m (fun t a y w => N t a y w.snd) t
  have hg : ∀ m, 8 ≤ m → ∀ y, ℛ.scaledSystem.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (ℛ.scaledSystem.configScale.inclusion (m + 1) m y) :=
    fun m hm y => ((Fact.out : SmoothCompositionDifferentiable) X 𝒜 (ConfigurationFibre r s V) B.configCocycle hK.1 (EquationFibre r s V) B.equationCocycle hK.2.1 ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale
      ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ (isFibrewise_perturbation_comp_snd hN) m hm).2.1 t y
  have hBE : CoulombGaugeZeroEquations ℛ.scaledSystem t w g 7 x1 := by
    constructor
    · have eF := ℛ.isLevelCompletion.fieldEquation_eq t x1
      have e' := (congrArg₂ (· + ·) eF.symm
        (rfl : -ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7 (g (7 + 1) x1) = ℛ.perturbationTerm N t x1)).trans hF1
      exact add_eq_of_add_add_neg_eq_zero _ _ _ _ _ e' ((map_sub (ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7) (g (7 + 1) x1)
        (ℛ.scaledSystem.equationScale.toCompletedLevel (7 + 1) (ℛ.scaledSystem.constantTerm t))).trans
          (congrArg (fun v => ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7 (g (7 + 1) x1) - v)
            (inclusion_toCompletedLevel ℛ.scaledSystem.equationScale (Nat.le_succ 7) (ℛ.scaledSystem.constantTerm t))))
    · have hδeq := (hVal.2.2.2.2 t w).2.2.2.2.2.2
      have e1 := (congrArg (fun T => T (x1 - ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) w)) hδeq).symm.trans hδ
      have e2 := (map_sub (ℛ.scaledSystem.configScale.continuousExtension ℛ.scaledSystem.infinitesimalScale (7 + 1) 7 (ℛ.scaledSystem.sliceOperator t w)) x1 (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) w)).symm.trans e1
      exact (sub_eq_zero.1 e2).trans (continuousExtension_toCompletedLevel _ _ _ (isBoundedLinear_gaugeDifferential hV t w 7 le_rfl) w)
  obtain ⟨u, hu⟩ := exists_smooth_of_bootstrapEquation hV t w g hg x1 hBE
  exact ⟨ℛ.gaugeSystem.expMap ξ, u, hx1.trans hu.symm⟩

end ZeroSetRegularity
end MonopoleEquations
