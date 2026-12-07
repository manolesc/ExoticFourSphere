import MonopoleEquations.SectionSpacesAndFibreAlgebras.ThickeningChartCongruence
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricPathConvergence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningChartCongr
open ThickeningSmoothConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem gaugeTransformPotential_apply_congr {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

theorem eventually_exists_chart_eqOn_gaugeTransform [Fact TendstoAfterGaugeIsomorphism] [Fact SolutionsNaturalUnderBundleIso] [Fact ThickenedSolutionHasSectionRepresentative] [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles]
    [Fact GeometricSystemCorrespondence] [Fact CurvatureGaugeCovariant] [Fact ContinuousExtensionProperties] [Fact ExistsLevelCompletion] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    (hP : P.IsQuaternionicUnitary) (hstar : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (B₀ : B.EquivalentOffFinite) (𝒟' : DeformationPath B₀.1)
    (hM : 𝒟'.metric = B₀.metric 𝒟.metric) (hc : 𝒟'.coupling = 𝒟.coupling) (hη : 𝒟'.perturbation = 𝒟.perturbation)
    {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (hpx : p.extension.IsAdmissible P) (hp₁ : p.IsAdmissible B₀.1) {b ε δ : ℝ} (hδ : 0 < δ)
    {𝒮 : B₀.1.ScaledSystem} (hgeo : 𝒟'.IsGeometric 𝒮) (h𝒮 : 𝒮.IsAdmissible) {Θ : B₀.1.SectionThickening p.numWords} (hΘ : 𝒟'.IsGeometricThickening p Θ)
    (Rg : ℝ → B₀.1.configCocycle.smoothSections → (B₀.1.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) → Prop)
    (hRg : ∀ t u ξ, (t, u) ∈ 𝒟'.boundedRegion p.extension b δ → (𝒟'.thickenedState t u ξ).IsSolution 𝒟'.metric 𝒟'.coupling 𝒟'.perturbation →
      toExtendedFamily ξ = (𝒟'.thickenedState t u ξ).stabilizedSection 𝒟'.metric → (𝒟'.thickenedState t u ξ).normSq 𝒟'.metric < ε ^ 2 → Rg t u ξ)
    {z₀ : StabilizedConfiguration 𝒜 r s V p.numWords} (ht₀ : z₀.time ∈ Icc (0 : ℝ) 1) {u₀ : B₀.1.configCocycle.smoothSections}
    {ξ₀ : B₀.1.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords} (hEq0 : (𝒟'.thickenedState z₀.time u₀ ξ₀).EqOnTargets z₀)
    (hsec0 : toExtendedFamily ξ₀ = (𝒟'.thickenedState z₀.time u₀ ξ₀).stabilizedSection 𝒟'.metric) (hsec0' : toExtendedFamily ξ₀ = z₀.stabilizedSection 𝒟'.metric)
    {m : ℕ} {D : Set (RealCoordinateSpace m)} {tc : RealCoordinateSpace m → ℝ} {uc : RealCoordinateSpace m → B₀.1.configCocycle.smoothSections}
    {ξc : RealCoordinateSpace m → B₀.1.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords}
    {W : Set (ℝ × 𝒮.configScale.CompletedLevel (7 + 1) × Θ.ExtendedLevel 7)} (hW : W ∈ 𝓝 (z₀.time, 𝒮.configScale.toCompletedLevel (7 + 1) u₀, Θ.toExtendedLevel 7 ξ₀))
    (hWrep : ∀ t' u' ξ', Rg t' u' ξ' → (t', 𝒮.configScale.toCompletedLevel (7 + 1) u', Θ.toExtendedLevel 7 ξ') ∈ W →
      ∃ ζ ∈ D, ∃ g ∈ 𝒮.gaugeGroup, tc ζ = t' ∧ uc ζ = 𝒮.gaugeAction t' g u' ∧ ξc ζ = Θ.extendedGaugeAction g ξ')
    (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (zn : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (hreg : ∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε (Bn n) (zn n))
    (hcv : TendstoModGaugeOffFinite l 𝒟.metric Bn (fun n => (zn n).time) (fun n => (zn n).configuration) B₀ z₀.time z₀.configuration ∅ (fun _ _ _ => 1))
    (hγ : Tendsto (fun n => ((zn n).spinorParameter, (zn n).curvatureParameter)) l (𝓝 (z₀.spinorParameter, z₀.curvatureParameter))) :
    ∀ᶠ n in (l : Filter ι), ∃ ζ ∈ D, ∃ h, IsBundleIsomorphism (Bn n).1 B₀.1 h ∧
      (𝒟'.thickenedState (tc ζ) (uc ζ) (ξc ζ)).EqOnTargets ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) h) := by
  have N := (Fact.out : SolutionsNaturalUnderBundleIso) X 𝒜 r s V P hP B 𝒟 p hp hpx
  obtain ⟨h, hiso, hSc⟩ := (Fact.out : TendstoAfterGaugeIsomorphism) X 𝒜 r s V P hP B 𝒟 hstar ι l Bn (fun n => (zn n).time)
    (fun n => (zn n).configuration) B₀ z₀.time z₀.configuration (fun _ _ _ => 1) (hreg.mono fun n hn => hn.isSolution.isSmoothConfiguration) hcv
  have hex : ∀ n, ∃ (u : B₀.1.configCocycle.smoothSections) (ξ : B₀.1.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords),
      (MemThickenedRegion 𝒟 p b ε (Bn n) (zn n) ∧ IsBundleIsomorphism (Bn n).1 B₀.1 (h n)) →
      (𝒟'.thickenedState (zn n).time u ξ).EqOnTargets ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) (h n)) ∧
      (𝒟'.thickenedState (zn n).time u ξ).IsSolution 𝒟'.metric 𝒟'.coupling 𝒟'.perturbation ∧ toExtendedFamily ξ = (𝒟'.thickenedState (zn n).time u ξ).stabilizedSection 𝒟'.metric ∧
      toExtendedFamily ξ = ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) (h n)).stabilizedSection 𝒟'.metric ∧
      MemThickenedRegion 𝒟 p b ε B₀ (𝒟'.thickenedState (zn n).time u ξ) := by
    intro n
    by_cases hn : MemThickenedRegion 𝒟 p b ε (Bn n) (zn n) ∧ IsBundleIsomorphism (Bn n).1 B₀.1 (h n)
    · obtain ⟨s1, N1⟩ := (N (Bn n) B₀ (h n) hn.2).2.2 (zn n) hn.1.isSolution
      have s1' : ((zn n).gaugeTransform ((Bn n).metric 𝒟.metric) (h n)).IsSolution 𝒟'.metric 𝒟'.coupling 𝒟'.perturbation := by
        rw [hM, hc, hη]; exact s1
      obtain ⟨u, ξ, e0, s2, e1, e2, -⟩ := (Fact.out : ThickenedSolutionHasSectionRepresentative) X 𝒜 r s V P hP B₀.1 𝒟' p hp₁ hpx _ s1'
      obtain ⟨-, -, -, -, -, n6⟩ := N1 (𝒟'.thickenedState (zn n).time u ξ) s2.matterField_mem_smoothSections e0
      exact ⟨u, ξ, fun _ => ⟨e0, s2, e1, e2, n6 b ε hn.1⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hn⟩
  choose u ξ hu using hex
  have hev := (hreg.and hiso).mono fun n hn => hu n hn
  have ht : Tendsto (fun n => (zn n).time) (l : Filter ι) (𝓝 z₀.time) := hcv.tendsto_time
  have hKX := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B₀.1
  have hCX := (Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P hP B₀.1 𝒟' _ B₀.1.configCocycle hKX.1 𝒮.configScale hgeo.configScale_isEquivalentToCoordinateNorm
  have hCY := (Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P hP B₀.1 𝒟' _ B₀.1.equationCocycle hKX.2.1 𝒮.equationScale hgeo.equationScale_isEquivalentToCoordinateNorm
  have hKM : B₀.1.negativeActionCocycle.IsOrthogonalCocycle := (show B₀.1.HasOrthogonalAssociatedCocycles B₀.1.adjointCocycle from (@Fact.out HasAssociatedBundleCocycles _) B₀.1.adjointCocycle hP).negativeActionCocycle_isOrthogonalCocycle
  have hCM := (Fact.out : ScaleConvergenceIffSmoothConvergence) X 𝒜 r s V P hP B₀.1 𝒟' _ B₀.1.negativeActionCocycle hKM Θ.sectionScale hΘ.isEquivalentToCoordinateNorm_sectionScale
  have hcA : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (𝒟'.configuration (zn n).time (u n).1).potential a)
      ((𝒟'.configuration z₀.time u₀.1).potential a) := fun a =>
    tendstoSmoothLocally_congr (hSc a).1 (hev.mono fun n hn => hn.1.2.1 a) (hEq0.2.1 a)
  have hcΦ : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (𝒟'.configuration (zn n).time (u n).1).matterField a)
      ((𝒟'.configuration z₀.time u₀.1).matterField a) := fun a =>
    tendstoSmoothLocally_congr (hSc a).2 (hev.mono fun n hn => hn.1.2.2.1 a) (hEq0.2.2.1 a)
  have hcu : 𝒮.configScale.TendstoInAllNorms (l : Filter ι) u u₀ := by
    refine (hCX.1 ι l u u₀).2 fun a => ?_
    have e : ∀ (w : ConfigurationFibre r s V) (A : CotangentTensor (InfinitesimalGaugeAlgebra r s)), w =
        orthogonalSumProd (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V) (A + w.fst - A) +
        orthogonalSumProd (0 : V →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ContinuousLinearMap.id ℝ V) w.snd := fun w A => by
      rw [add_sub_cancel_left]
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).injective
      ext1 <;> simp [orthogonalSumProd]
    exact tendstoSmoothLocally_congr (tendstoSmoothLocally_add
      (tendstoSmoothLocally_clm_comp (orthogonalSumProd (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V))
        (tendstoSmoothLocally_sub (hcA a) (hCX.2.1 ι l _ _ ht a)))
      (tendstoSmoothLocally_clm_comp (orthogonalSumProd (0 : V →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ContinuousLinearMap.id ℝ V)) (hcΦ a)))
      (.of_forall fun n x _ => e _ _) fun x _ => e _ _
  have hF := fun a => (hCY.1 ι l _ _).1 (tendstoInAllNorms_apply_of_tendsto h𝒮 ht hcu) a
  have hD : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => P.chiralOperator ((𝒟'.metric (zn n).time).frame a)
      ((𝒟'.configuration (zn n).time (u n).1).potential a) ((𝒟'.configuration (zn n).time (u n).1).matterField a))
      (P.chiralOperator ((𝒟'.metric z₀.time).frame a) ((𝒟'.configuration z₀.time u₀.1).potential a) ((𝒟'.configuration z₀.time u₀.1).matterField a)) := fun a => by
    have hDd := fun t (w : B₀.1.configCocycle.smoothSections) x (hx : x ∈ 𝒜.chartTarget a) =>
      (((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo t).2.2.2.2.2.2 w a x hx).1
    exact tendstoSmoothLocally_congr (tendstoSmoothLocally_clm_comp (orthogonalSumSnd (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V) (hF a)) (.of_forall fun n x hx => by
      simp only [hDd _ _ x hx]; rfl) fun x hx => by simp only [hDd _ _ x hx]; rfl
  have hcξ : Θ.sectionScale.TendstoInAllNorms (l : Filter ι) (fun n => (ξ n).1) ξ₀.1 := by
    refine (hCM.1 ι l _ _).2 fun a => tendstoSmoothLocally_congr (hD a) (hev.mono fun n hn x hx => ?_) fun x hx => ?_
    · exact (congrFun (congrFun (congrArg Prod.fst hn.2.2.1) a) x).trans (indicator_of_mem hx _)
    · exact (congrFun (congrFun (congrArg Prod.fst hsec0) a) x).trans (indicator_of_mem hx _)
  have hξ2 : Tendsto (fun n => (ξ n).2) (l : Filter ι) (𝓝 ξ₀.2) := by
    have e2 : ξ₀.2 = (z₀.spinorParameter, z₀.curvatureParameter) := congrArg Prod.snd hsec0'
    rw [e2]
    exact hγ.congr' (hev.mono fun n hn => (congrArg Prod.snd hn.2.2.2.1).symm)
  have hT : Tendsto (fun n => ((zn n).time, 𝒮.configScale.toCompletedLevel (7 + 1) (u n), Θ.toExtendedLevel 7 (ξ n))) (l : Filter ι)
      (𝓝 (z₀.time, 𝒮.configScale.toCompletedLevel (7 + 1) u₀, Θ.toExtendedLevel 7 ξ₀)) :=
    ht.prodMk_nhds ((tendsto_level_of_tendstoInAllNorms hcu _).prodMk_nhds ((tendsto_level_of_tendstoInAllNorms hcξ _).prodMk_nhds hξ2))
  have hI : ∀ᶠ n in (l : Filter ι), (zn n).time ∈ Ioo (-δ) (1 + δ) :=
    ht (Ioo_mem_nhds (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  filter_upwards [hev, hI, hT hW, hiso, hreg] with n hn hIn hWn hison hrn
  obtain ⟨e0, s2, e1, e2, hr⟩ := hn
  have hO := mem_boundedRegion_of_memThickenedRegion 𝒟 B₀ 𝒟' hM hr rfl hIn (fun a x _ => rfl) (fun a x _ => rfl)
  have hnsq : (𝒟'.thickenedState (zn n).time (u n) (ξ n)).normSq 𝒟'.metric < ε ^ 2 := by rw [hM]; exact hr.normSq_lt
  obtain ⟨ζ, hζ, g, hg, et, eu, eξ⟩ := hWrep _ _ _ (hRg _ _ _ hO s2 e1 hnsq) hWn
  obtain ⟨g', hg', hgg'⟩ := (hgeo.mem_gaugeGroup_iff g).1 hg
  have hk : IsBundleIsomorphism B₀.1 B₀.1 g' := ⟨fun a => ⟨hg'.smooth a, hg'.mem_unitary a⟩, hg'.mul_gaugePart_eq⟩
  have hcomp := (N (Bn n) B₀ (h n) hison).2.1 B₀ g' hk
  refine ⟨ζ, hζ, _, hcomp, ?_⟩
  have hGD := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B₀.1 𝒟' 𝒮 hgeo (zn n).time).2.2.2.1 g' g hg' hgg' (u n)
  rw [et, eu, eξ]
  refine ⟨rfl, fun a x hx => ?_, fun a x hx => ?_, congrArg (fun v => v.2.1) e2,
    congrArg (fun v => v.2.2) e2⟩
  · refine (hGD.1 a hx).trans ?_
    refine (gaugeTransformPotential_apply_congr (e0.2.1 a hx)).trans ?_
    rw [hM]
    exact ((Fact.out : CurvatureGaugeCovariant) r s _ _ _ _ ((𝒟.metric (zn n).time).frame_isSmoothOn a) (hrn.isSolution.isSmoothConfiguration.isConnection.smooth a)
      (hison.1 a)).2.2.2.1 _ (hk.1 a) hx
  · refine (hGD.2 a hx).trans ?_
    show P.groupAction (g' a x) ((𝒟'.configuration (zn n).time (u n).1).matterField a x) = P.groupAction (g' a x * h n a x) ((zn n).configuration.matterField a x)
    have e3 : (𝒟'.configuration (zn n).time (u n).1).matterField a x = P.groupAction (h n a x) ((zn n).configuration.matterField a x) := e0.2.2.1 a hx
    rw [e3, hP.groupAction_mul]
    rfl

end ThickeningChartCongr
end MonopoleEquations
