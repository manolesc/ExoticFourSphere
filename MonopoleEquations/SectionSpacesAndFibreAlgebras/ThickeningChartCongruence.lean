import MonopoleEquations.SectionSpacesAndFibreAlgebras.BundleIsoNaturality
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.HomotopySectionPreimage
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningChartCongr

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
theorem integral_congr [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {F H : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, F a x = H a x) :
    G.integral F = G.integral H := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  unfold FiniteAtlas.globalize
  exact h _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem extensionNorm_congr (E : BlockWeightedExtension V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {c c' : Configuration 𝒜 r s V} (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) :
    E.blockSqNorms M c' = E.blockSqNorms M c :=
  funext fun _ => integral_congr _ fun a x hx => by rw [hΦ a hx]

theorem selfDualCurvature_congr_of_eqOnTargets {e : Frame} {A A' : Fin 𝒜.numCharts → GaugePotential r s} (hA : 𝒜.EqOnTargets A' A) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : selfDualFieldStrength e (A' a) x = selfDualFieldStrength e (A a) x := by
  have eA : A' a =ᶠ[𝓝 x] A a := (hA a).eventuallyEq_of_mem (DegreeHomotopyInvariance.chartTarget_mem_nhds hx)
  simp only [selfDualFieldStrength, DegreeHomotopyInvariance.fieldStrength_congr eA]

theorem memThickenedRegion_of_mem_boundedRegion {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (B₀ : B.EquivalentOffFinite) (𝒟' : DeformationPath B₀.1)
    (hM : 𝒟'.metric = B₀.metric 𝒟.metric) (hc : 𝒟'.coupling = 𝒟.coupling) (hη : 𝒟'.perturbation = 𝒟.perturbation)
    (hlev : ∀ t A, (𝒟'.metric t).IsConnection A → TopologicalChargeGE 𝒟 B₀ t A)
    {p : ThickeningChoice 𝒜 r s V} {b ε δ t : ℝ} {u : B₀.1.configCocycle.smoothSections} {ξ : B₀.1.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords}
    (hO : (t, u) ∈ 𝒟'.boundedRegion p.extension b δ) (hs : (𝒟'.thickenedState t u ξ).IsSolution 𝒟'.metric 𝒟'.coupling 𝒟'.perturbation)
    (hn : (𝒟'.thickenedState t u ξ).normSq 𝒟'.metric < ε ^ 2) : MemThickenedRegion 𝒟 p b ε B₀ (𝒟'.thickenedState t u ξ) := by
  obtain ⟨hd, -, hb⟩ := hO
  refine ⟨?_, fun a x hx => (hb a x hx).1, fun a x hx => ?_, ?_, hlev _ _ hs.isSmoothConfiguration.isConnection, ?_⟩
  · rw [← hM, ← hc, ← hη]; exact hs
  · have := (hb a x hx).2
    rw [hM] at this
    exact this
  · rw [← hM]; exact hn
  · have : (t, p.extension.blockSqNorms (𝒟'.metric t) (𝒟'.configuration t u.1)) ∈ p.extension.domain := hd
    rw [hM] at this
    exact this

theorem mem_boundedRegion_of_memThickenedRegion {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (B₀ : B.EquivalentOffFinite) (𝒟' : DeformationPath B₀.1)
    (hM : 𝒟'.metric = B₀.metric 𝒟.metric) {p : ThickeningChoice 𝒜 r s V} {b ε δ t : ℝ} {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (hz : MemThickenedRegion 𝒟 p b ε B₀ z) {u : B₀.1.configCocycle.smoothSections} (ht : z.time = t) (htI : t ∈ Ioo (-δ) (1 + δ))
    (hA : 𝒜.EqOnTargets (𝒟'.configuration t u.1).potential z.configuration.potential) (hΦ : 𝒜.EqOnTargets (𝒟'.configuration t u.1).matterField z.configuration.matterField) :
    (t, u) ∈ 𝒟'.boundedRegion p.extension b δ := by
  refine ⟨?_, htI, fun a x hx => ⟨?_, ?_⟩⟩
  · show (t, p.extension.blockSqNorms (𝒟'.metric t) (𝒟'.configuration t u.1)) ∈ p.extension.domain
    rw [extensionNorm_congr _ _ hΦ, hM, ← ht]
    exact hz.mem_domain
  · rw [hΦ a hx]; exact hz.matterFieldNormLt a x hx
  · rw [selfDualCurvature_congr_of_eqOnTargets hA hx, hM, ← ht]
    exact hz.norm_selfDualFieldStrength_lt a x hx

theorem index_nonneg_of_surjective {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : E →L[ℝ] F} (_hT : IsFiniteIndex T) (hs : Function.Surjective T) : 0 ≤ index T := by
  have hr : (T : E →ₗ[ℝ] F).range = ⊤ := LinearMap.range_eq_top.2 (by simpa using hs)
  unfold index
  rw [hr]
  have : Module.finrank ℝ (F ⧸ (⊤ : Submodule ℝ F)) = 0 := Module.finrank_zero_of_subsingleton
  omega

theorem exists_dist_bound_proj_of_dist_bound {A H1 H2 H3 R1 R2 : Type} [PseudoMetricSpace A] [NormedAddCommGroup H1]
    [NormedSpace ℝ H1] [NormedAddCommGroup H2] [NormedSpace ℝ H2] [NormedAddCommGroup H3]
    [NormedSpace ℝ H3] [NormedAddCommGroup R1] [NormedSpace ℝ R1] [NormedAddCommGroup R2]
    [NormedSpace ℝ R2] {k : ℕ} {D : Set A} {t : A → ℝ} {x : A → H1} {y : A → H2 × R1 × R2}
    {w : A → Fin k → H3 × R1 × R2} {C : NNReal}
    (h : LipschitzOnWith C (fun ζ => (t ζ, x ζ, y ζ, w ζ)) D) :
    ∃ C' : NNReal, LipschitzOnWith C' (fun ζ => (t ζ, (y ζ).2.1, (y ζ).2.2, fun i => (w ζ i).2)) D := by
  let pr3 := (ContinuousLinearMap.snd ℝ H1 ((H2 × R1 × R2) × (Fin k → H3 × R1 × R2))).comp
    (ContinuousLinearMap.snd ℝ ℝ (H1 × (H2 × R1 × R2) × (Fin k → H3 × R1 × R2)))
  let pξ := (ContinuousLinearMap.snd ℝ H2 (R1 × R2)).comp
    ((ContinuousLinearMap.fst ℝ (H2 × R1 × R2) (Fin k → H3 × R1 × R2)).comp pr3)
  let pχ := ContinuousLinearMap.pi fun i : Fin k =>
    (ContinuousLinearMap.snd ℝ H3 (R1 × R2)).comp ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ (H2 × R1 × R2) (Fin k → H3 × R1 × R2)).comp pr3))
  let π := (ContinuousLinearMap.fst ℝ ℝ (H1 × (H2 × R1 × R2) × (Fin k → H3 × R1 × R2))).prod
    (((ContinuousLinearMap.fst ℝ R1 R2).comp pξ).prod (((ContinuousLinearMap.snd ℝ R1 R2).comp pξ).prod pχ))
  exact ⟨_, π.lipschitz.comp_lipschitzOnWith h⟩

theorem iteratedFDerivTwoDistBoundedOnCompacts_clm_comp {A W W' : Type} [PseudoMetricSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] {D : Set A} {U : Set RealFourSpace} (hU : IsOpen U)
    {f : A → RealFourSpace → W} (hf : ∀ ζ ∈ D, ContDiffOn ℝ ∞ (f ζ) U) (L : W →L[ℝ] W') (h : IteratedFDerivTwoDistBoundedOnCompacts D U f) :
    IteratedFDerivTwoDistBoundedOnCompacts D U (fun ζ x => L (f ζ x)) := by
  intro K hK hKc
  obtain ⟨C, hC⟩ := h K hK hKc
  refine ⟨‖L‖ * C, fun ζ hζ ζ' hζ' x hx j hj => ?_⟩
  have e : ∀ η ∈ D, iteratedFDeriv ℝ j (fun x => L (f η x)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f η) x) := fun η hη =>
    L.iteratedFDeriv_comp_left ((hf η hη).contDiffAt (hU.mem_nhds (hK hx))) (by exact_mod_cast le_top)
  rw [e ζ hζ, e ζ' hζ']
  have : L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f ζ) x) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f ζ') x) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f ζ) x - iteratedFDeriv ℝ j (f ζ') x) := by
    ext m; simp
  rw [this, mul_assoc]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hC ζ hζ ζ' hζ' x hx j hj) (norm_nonneg _))

theorem iteratedFDerivTwoDistBoundedOnCompacts_add {A W : Type} [PseudoMetricSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : Set A} {U : Set RealFourSpace} (hU : IsOpen U) {f g : A → RealFourSpace → W} (hf : ∀ ζ ∈ D, ContDiffOn ℝ ∞ (f ζ) U)
    (hg : ∀ ζ ∈ D, ContDiffOn ℝ ∞ (g ζ) U) (h1 : IteratedFDerivTwoDistBoundedOnCompacts D U f) (h2 : IteratedFDerivTwoDistBoundedOnCompacts D U g) :
    IteratedFDerivTwoDistBoundedOnCompacts D U (fun ζ x => f ζ x + g ζ x) := by
  intro K hK hKc
  obtain ⟨C₁, hC₁⟩ := h1 K hK hKc
  obtain ⟨C₂, hC₂⟩ := h2 K hK hKc
  refine ⟨C₁ + C₂, fun ζ hζ ζ' hζ' x hx j hj => ?_⟩
  have e : ∀ η ∈ D, iteratedFDeriv ℝ j (fun x => f η x + g η x) x =
      iteratedFDeriv ℝ j (f η) x + iteratedFDeriv ℝ j (g η) x := fun η hη =>
    iteratedFDeriv_add_apply (((hf η hη).contDiffAt (hU.mem_nhds (hK hx))).of_le (by exact_mod_cast le_top))
      (((hg η hη).contDiffAt (hU.mem_nhds (hK hx))).of_le (by exact_mod_cast le_top))
  rw [e ζ hζ, e ζ' hζ', add_mul]
  calc _ = ‖(iteratedFDeriv ℝ j (f ζ) x - iteratedFDeriv ℝ j (f ζ') x) +
        (iteratedFDeriv ℝ j (g ζ) x - iteratedFDeriv ℝ j (g ζ') x)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hC₁ ζ hζ ζ' hζ' x hx j hj) (hC₂ ζ hζ ζ' hζ' x hx j hj))

section
variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [BorelSpace X]

theorem thickeningOperator_congr [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (M : CompatibleMetric B)
    {c c' : Configuration 𝒜 r s V} (hc : M.IsSmoothConfigurationSection c) (hc' : M.IsSmoothConfigurationSection c') (hA : 𝒜.EqOnTargets c'.potential c.potential)
    (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) (γ : StandardInnerSpace p.numWords) : p.wordCombination M c' γ = p.wordCombination M c γ := by
  funext a x
  have hv : ∀ i, M.wordValue p.shift c' (p.word i) = M.wordValue p.shift c (p.word i) := fun i =>
    (((@Fact.out WordValuesAreSections _) r s V X P 𝒜 B M hP p.shift c hp.1 hc).1 (p.word i) (hp.2.1 i)).2.2.2 c' hc' hA hΦ
  simp only [ThickeningChoice.wordCombination, hv]

theorem thickeningDimension_congr [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) (M : CompatibleMetric B)
    {c c' : Configuration 𝒜 r s V} (hc : M.IsSmoothConfigurationSection c) (hc' : M.IsSmoothConfigurationSection c') (hA : 𝒜.EqOnTargets c'.potential c.potential)
    (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) : p.finrankSpan M c' = p.finrankSpan M c := by
  have hU := thickeningOperator_congr hP hp M hc hc' hA hΦ
  have hT : p.gaugeDifferentialKernel M c' = p.gaugeDifferentialKernel M c := by
    ext α
    simp only [ThickeningChoice.gaugeDifferentialKernel, Set.mem_setOf_eq, hU]
    refine and_congr_right fun _ => forall_congr' fun a => forall₂_congr fun x hx => ?_
    have : codiffSelfDualOperator (M.frame a) (adjointConnection (c'.potential a)) (α.1 a) x = codiffSelfDualOperator (M.frame a) (adjointConnection (c.potential a)) (α.1 a) x := by
      simp only [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, Connection.cotangentTensor, adjointConnection, hA a hx]
    rw [this]
  unfold ThickeningChoice.finrankSpan
  rw [hT]
end

end ThickeningChartCongr
end MonopoleEquations
