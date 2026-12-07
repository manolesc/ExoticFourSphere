import MonopoleEquations.ProductDecompositionDegree.BlockProjectionNorm
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlockProjectionNorm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isSolution_iff_isPerturbedSolution_of_eqOn_zero {𝒟 : DeformationPath B} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} {t : ℝ} (hN0 : 𝒜.EqOnTargets (N t) 0)
    (hη : 𝒜.EqOnTargets (𝒟.perturbation t) 0) (c : Configuration 𝒜 r s V) :
    (𝒟.metric t).IsSolution (𝒟.coupling t) 0 c ↔ (𝒟.metric t).IsPerturbedSolution (𝒟.coupling t) (𝒟.perturbation t) (N t) c := by
  constructor
  · intro h
    refine ⟨h.isSmoothConfiguration, fun a x hx => ?_⟩
    have e1 := (h.isSolutionOn a).curvatureResidual_eq x hx
    have e2 := (h.isSolutionOn a).chiralOperator_eq_zero x hx
    have hN := hN0 a hx
    have hη' := hη a hx
    simp only [Pi.zero_apply] at e1 hN hη'
    rw [hN, hη', e1, e2, sub_zero, Pi.zero_apply]
    exact WithLp.toLp_zero 2
  · intro h
    refine ⟨h.1, fun a => ⟨h.1.isConnection.smooth a, h.1.isSmoothSection.1 a, fun x hx => ?_, fun x hx => ?_⟩⟩
    · have e := h.2 a x hx
      have hN := hN0 a hx
      have hη' := hη a hx
      simp only [Pi.zero_apply] at hN hη'
      rw [hN, hη'] at e
      have := congrArg WithLp.fst e
      simpa [sub_eq_zero] using this
    · have e := h.2 a x hx
      have hN := hN0 a hx
      simp only [Pi.zero_apply] at hN
      rw [hN] at e
      have := congrArg WithLp.snd e
      simpa using this

end BlockProjectionNorm

set_option maxHeartbeats 1600000 in
open BlockProjectionNorm in
theorem blockNormBoundedBelow_holds [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact DegreeWellDefined] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact CompletedSpaceExtensionExists]
    [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ContinuousExtensionProperties] :
    BlockNormBoundedBelow := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B 𝒟 J ℛ N O t π n hP ht hN hO hN0 hη hOall hblk hsol hdeg
  have hRP := (Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s V P hP B 𝒟 J ℛ N hN
  have hgood : (ℛ.perturbedSystem N O).IsOrientedIndexZero ℛ.referenceOperator := (hRP.2 O hO).2.2
  have hRZ := (Fact.out : RealizationZerosProperties) X 𝒜 r s V P hP B 𝒟 J ℛ N hN O hO
  have hcpt : IsCompact ((ℛ.perturbedSystem N O).orbitZeroSetOn {t}) :=
    (((Fact.out : DegreeWellDefined) _ _ _ _ _ (ℛ.perturbedSystem N O) ℛ.referenceOperator hgood t).2.2.2.1).2 ⟨n, hdeg⟩
  have hW := ((Fact.out : OperationsPreserveAdmissibility) _ _ _ _ _ (ℛ.perturbedSystem N O) hgood.isAdmissible).1
  obtain ⟨K, hKc, hKsub, hKmeet⟩ :=
    (((Fact.out : OrbitZeroSetCompactIffCompactLift) _ _ _ _ _ (ℛ.perturbedSystem N O) hW {t} isCompact_singleton).1).1 hcpt
  have hvalid : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  have hκX : B.configCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).1
  have hL := (Fact.out : CompletedSpaceExtensionExists) X 𝒜 (ConfigurationFibre r s V) B.configCocycle ℛ.scaledSystem.configScale hκX ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm
  obtain ⟨p, hp⟩ := (hL.1 (𝒟.metric t).frameGeometry (7 + 1) (7 + 1)).1 1
  have hppos := ((hL.1 (𝒟.metric t).frameGeometry (7 + 1) (7 + 1)).2 p hp).2
  obtain ⟨T, hT⟩ := (hL.2 (ConfigurationFibre r s V) B.configCocycle ℛ.scaledSystem.configScale hκX ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm).1 (sndProjectionCLM π) (isConstantBundleMap_sndProjectionCLM hblk B)
    (7 + 1) (7 + 1) le_rfl
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) → ℝ, ∀ x, ν x = p (T x) (T x) := ⟨_, fun _ => rfl⟩
  have hνc : Continuous ν := by
    rw [show ν = fun x => p (T x) (T x) from funext hνdef]
    fun_prop
  have hinj : Function.Injective (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1)) :=
    ((Fact.out : ContinuousExtensionProperties) _ ℛ.scaledSystem.configScale _ ℛ.scaledSystem.configScale (7 + 1) (7 + 1)).2.2.2.1
  have hνu : ∀ u : B.configCocycle.smoothSections, ν (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) =
      (𝒟.metric t).frameGeometry.integral fun a x => ‖π ((u.1 a x).snd)‖ ^ 2 := by
    intro u
    obtain ⟨v, hv, hTv⟩ := hT u
    simp only [hνdef, hTv, hp v v, one_mul]
    exact integral_congr_of_eqOnTargets _ fun a x hx => by simp only [hv a hx, inner_sndProjectionCLM_self]
  have hνpos : ∀ u : B.configCocycle.smoothSections, (∃ a, ∃ x ∈ 𝒜.chartTarget a, π ((u.1 a x).snd) ≠ 0) →
      0 < ν (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) := by
    rintro u ⟨a, x, hx, hne⟩
    obtain ⟨v, hv, hTv⟩ := hT u
    simp only [hνdef, hTv]
    apply hppos
    intro h0
    have hv0 : v = 0 := hinj (h0.trans (map_zero _).symm)
    apply hne
    have h1 := hv a hx
    rw [hv0] at h1
    have h2 := congrArg WithLp.snd h1
    simp [sndProjectionCLM_apply] at h2
    exact h2.symm
  have hνinv_s : ∀ t', ∀ g ∈ ℛ.scaledSystem.gaugeGroup, ∀ u : B.configCocycle.smoothSections,
      ν (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (ℛ.scaledSystem.gaugeAction t' g u)) = ν (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) := by
    intro t' g hg u
    obtain ⟨h, hh, hact⟩ := exists_isGauge_snd_act_eq_groupAction hP ℛ.isGeometric t' hg
    rw [hνu, hνu]
    exact integral_congr_of_eqOnTargets _ fun a x hx => by
      simp only [hact u a x hx, norm_apply_groupAction_of_isEquivariantProjection hP hblk (hh.mem_unitary a x hx)]
  have hSV := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ ℛ.scaledSystem hvalid 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion
  have hνinv : ∀ t' (γ : ℛ.gaugeGroup) (u : B.configCocycle.smoothSections),
      ν (ℛ.gaugeSystem.action t' γ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)) = ν (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) := by
    intro t' γ u
    let Φ : ℛ.scaledSystem.algebraScale.CompletedLevel (7 + 2) → ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) := fun w =>
      ℛ.scaledSystem.algebraScale.bilinearExtension ℛ.scaledSystem.configScale ℛ.scaledSystem.configScale (7 + 2) (7 + 1) (7 + 1) ℛ.scaledSystem.configRep w (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) +
      ℛ.scaledSystem.formScale.bilinearExtension ℛ.scaledSystem.algebraScale ℛ.scaledSystem.configScale (7 + 1) (7 + 2) (7 + 1) ℛ.scaledSystem.derivCoupling
        (ℛ.scaledSystem.algebraScale.continuousExtension ℛ.scaledSystem.formScale (7 + 2) (7 + 1) (ℛ.scaledSystem.covDeriv t') w) w
    have hΦ : ∀ γ' : ℛ.gaugeGroup, ℛ.gaugeSystem.action t' γ' (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = Φ (ℛ.gaugeGroupValue γ') := by
      intro γ'
      rw [ℛ.isLevelCompletion.action_eq, ℛ.isLevelCompletion.configurationAction_eq]
    have hΦc : Continuous Φ := by fun_prop
    rw [hΦ]
    refine eq_of_eq_on_image_of_range_eq_closure (ℛ.scaledSystem.algebraScale.toCompletedLevel (7 + 2)) ℛ.scaledSystem.gaugeGroup ℛ.gaugeGroupValue ℛ.isLevelCompletion.range_eq_closure (ν ∘ Φ)
      (fun _ => ν (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)) (hνc.comp hΦc) continuous_const ?_ γ
    intro g hg
    obtain ⟨γ', hγ'⟩ := hSV.1 g hg
    obtain ⟨-, hact, -⟩ := hSV.2.1 g γ' hγ'
    simp only [Function.comp]
    rw [← hγ', ← hΦ, hact, hνinv_s t' g hg]
  have hZinv : ∀ z ∈ (ℛ.perturbedSystem N O).zeroSet, ∀ g, (z.1, ℛ.gaugeSystem.action z.1 g z.2) ∈ (ℛ.perturbedSystem N O).zeroSet := by
    rintro ⟨t', x⟩ ⟨hΩ, hF⟩ g
    refine ⟨hgood.isAdmissible.act_mem_domain t' x g hΩ, ?_⟩
    have := hgood.isAdmissible.equation_act t' x g hΩ
    exact this.trans (by rw [hF, map_zero])
  have hposZ : ∀ z ∈ (ℛ.perturbedSystem N O).zeroSetOn {t}, 0 < ν z.2 := by
    rintro ⟨t', x⟩ ⟨hzZ, hzt⟩
    rw [Set.mem_singleton_iff] at hzt
    obtain ⟨γ, u, hγu⟩ := hRZ.2.1 (t', x) hzZ
    have hZ' : (t', ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N O).zeroSet := hγu ▸ hZinv (t', x) hzZ γ
    obtain ⟨-, hzero, -⟩ := (hRZ.1 t' u).1 hZ'
    simp only at hzt hzero hγu
    rw [hzt] at hzero
    have hsolu := (isSolution_iff_isPerturbedSolution_of_eqOn_zero hN0 hη _).2 hzero.2
    obtain ⟨-, a, y, hy, hne⟩ := hsol _ hsolu
    have hpos := hνpos u ⟨a, y, hy, hne⟩
    have hx : ℛ.gaugeSystem.action t' γ⁻¹ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = x := by
      rw [← hγu]
      refine (hgood.isAdmissible.act_mul t' γ⁻¹ γ x).symm.trans ?_
      rw [inv_mul_cancel]
      exact hgood.isAdmissible.act_one t' x
    show 0 < ν x
    rw [← hx, hνinv]
    exact hpos
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ z ∈ K, m ≤ ν z.2 := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨1, one_pos, fun z hz => by rw [hK] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hK (hνc.comp continuous_snd).continuousOn
      exact ⟨ν z₀.2, hposZ z₀ (hKsub hz₀), fun z hz => hmin hz⟩
  refine ⟨m / 2, half_pos hm0, fun c hc => ?_⟩
  obtain ⟨u, hA, hΦ⟩ := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).2.1 c hc.isSmoothConfiguration
  have hsolu : (𝒟.metric t).IsSolution (𝒟.coupling t) 0 (𝒟.configuration t u.1) :=
    ((@Fact.out HasSmoothOperations _) (𝒟.metric t) (𝒟.coupling t) hP).isSolution_congr hc (fun _ _ _ => rfl) hA hΦ
  have hZ : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ (ℛ.perturbedSystem N O).zeroSet :=
    (hRZ.1 t u).2 ⟨ht, ⟨hOall u, (isSolution_iff_isPerturbedSolution_of_eqOn_zero hN0 hη _).1 hsolu⟩, (hsol _ hsolu).1⟩
  obtain ⟨g, hg⟩ := hKmeet _ ⟨hZ, Set.mem_singleton _⟩
  have h1 : m ≤ ν (ℛ.gaugeSystem.action t g (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u)) := hm _ hg
  rw [hνinv, hνu] at h1
  have h2 : ((𝒟.metric t).frameGeometry.integral fun a x => ‖π ((u.1 a x).snd)‖ ^ 2) =
      (𝒟.metric t).frameGeometry.integral fun a x => ‖π (c.matterField a x)‖ ^ 2 :=
    integral_congr_of_eqOnTargets _ fun a x hx => by
      simp only [show (u.1 a x).snd = c.matterField a x from hΦ a hx]
  linarith

instance instFactBlockNormBoundedBelow
    [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] [Fact DegreeWellDefined] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact CompletedSpaceExtensionExists]
    [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ContinuousExtensionProperties] :
    Fact BlockNormBoundedBelow := ⟨blockNormBoundedBelow_holds⟩
end MonopoleEquations
