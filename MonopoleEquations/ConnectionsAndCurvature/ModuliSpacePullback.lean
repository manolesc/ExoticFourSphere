import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
open scoped ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace ModuliPullback

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {X' : Type} [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] [T2Space X'] [CompactSpace X']
    [IsManifold (𝓡 4) ∞ X']
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B}
    {𝒜' : FiniteAtlas X'} {B' : LiftedPrincipalBundle P 𝒜'} {M' : CompatibleMetric B'}

lemma localNotionsUnivIffAndRestrict_of_fact [h : Fact LocalNotionsUnivIffAndRestrict] : LocalNotionsUnivIffAndRestrict := h.out
lemma pullbackExistsUnique_of_fact [h : Fact PullbackExistsUnique] : PullbackExistsUnique := h.out
lemma pullbackPreservesSolutionsAndInvariants_of_fact [h : Fact PullbackPreservesSolutionsAndInvariants] : PullbackPreservesSolutionsAndInvariants := h.out

def moduliClass (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (c : {c : Configuration 𝒜 r s V // M.IsSolution t 0 c}) : M.UnperturbedModuliSpace t :=
  Quot.mk _ c

lemma isSmoothConfigurationOn_univ_of_isSolution [Fact LocalNotionsUnivIffAndRestrict] {t : GaugeFactor r s → ℝ} (c : {c : Configuration 𝒜 r s V // M.IsSolution t 0 c}) :
    M.IsSmoothConfigurationOn Set.univ c.1 :=
  (localNotionsUnivIffAndRestrict_of_fact M t c.1 c.1).1.mpr c.2.isSmoothConfiguration

lemma exists_isPullback_of_isSolution [Fact PullbackExistsUnique] [Fact PullbackPreservesSolutionsAndInvariants] [Fact LocalNotionsUnivIffAndRestrict] (hV : P.IsQuaternionicUnitary) {f : X → X'}
    {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} (hI : IsometricBundleMap M M' f Set.univ h) (t : GaugeFactor r s → ℝ)
    (c' : {c : Configuration 𝒜' r s V // M'.IsSolution t 0 c}) :
    ∃ c : {c : Configuration 𝒜 r s V // M.IsSolution t 0 c}, IsPullback M 𝒜' f Set.univ h c.1 c'.1 := by
  have hc' := isSmoothConfigurationOn_univ_of_isSolution c'
  obtain ⟨⟨c, hc⟩, -⟩ := pullbackExistsUnique_of_fact hV hI isOpen_univ (Set.mapsTo_univ _ _) c'.1 hc'
  have hs := (pullbackPreservesSolutionsAndInvariants_of_fact hV hI isOpen_univ (Set.mapsTo_univ _ _) hc' hc).1 t
    ((localNotionsUnivIffAndRestrict_of_fact M' t c'.1 c'.1).2.1.mpr c'.2)
  exact ⟨⟨c, (localNotionsUnivIffAndRestrict_of_fact M t c c).2.1.mp hs⟩, hc⟩

def pullbackSolution [Fact PullbackExistsUnique] [Fact PullbackPreservesSolutionsAndInvariants] [Fact LocalNotionsUnivIffAndRestrict] (hV : P.IsQuaternionicUnitary) {f : X → X'}
    {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} (hI : IsometricBundleMap M M' f Set.univ h) (t : GaugeFactor r s → ℝ)
    (c' : {c : Configuration 𝒜' r s V // M'.IsSolution t 0 c}) : {c : Configuration 𝒜 r s V // M.IsSolution t 0 c} :=
  Classical.choose (exists_isPullback_of_isSolution hV hI t c')

lemma pullbackSolution_isPullback [Fact PullbackExistsUnique] [Fact PullbackPreservesSolutionsAndInvariants] [Fact LocalNotionsUnivIffAndRestrict] (hV : P.IsQuaternionicUnitary) {f : X → X'}
    {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} (hI : IsometricBundleMap M M' f Set.univ h) (t : GaugeFactor r s → ℝ)
    (c' : {c : Configuration 𝒜' r s V // M'.IsSolution t 0 c}) :
    IsPullback M 𝒜' f Set.univ h (pullbackSolution hV hI t c').1 c'.1 :=
  Classical.choose_spec (exists_isPullback_of_isSolution hV hI t c')

lemma pullbackSolution_isGaugeEquivalent [Fact PullbackExistsUnique] [Fact PullbackPreservesSolutionsAndInvariants] [Fact LocalNotionsUnivIffAndRestrict] (hV : P.IsQuaternionicUnitary) {f : X → X'}
    {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} (hI : IsometricBundleMap M M' f Set.univ h) (t : GaugeFactor r s → ℝ)
    {c₁ c₂ : {c : Configuration 𝒜' r s V // M'.IsSolution t 0 c}} (h12 : M'.IsGaugeEquivalent c₁.1 c₂.1) :
    M.IsGaugeEquivalent (pullbackSolution hV hI t c₁).1 (pullbackSolution hV hI t c₂).1 := by
  have := (pullbackPreservesSolutionsAndInvariants_of_fact hV hI isOpen_univ (Set.mapsTo_univ _ _) (isSmoothConfigurationOn_univ_of_isSolution c₁)
    (pullbackSolution_isPullback hV hI t c₁)).2.1 _ _ (isSmoothConfigurationOn_univ_of_isSolution c₂) (pullbackSolution_isPullback hV hI t c₂)
    ((localNotionsUnivIffAndRestrict_of_fact M' t c₁.1 c₂.1).2.2.1.mpr h12)
  exact (localNotionsUnivIffAndRestrict_of_fact M t _ _).2.2.1.mp this

def moduliPullback [Fact PullbackExistsUnique] [Fact PullbackPreservesSolutionsAndInvariants] [Fact LocalNotionsUnivIffAndRestrict] (hV : P.IsQuaternionicUnitary) {f : X → X'}
    {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} (hI : IsometricBundleMap M M' f Set.univ h) (t : GaugeFactor r s → ℝ) :
    M'.UnperturbedModuliSpace t → M.UnperturbedModuliSpace t :=
  Quot.lift (fun c' => moduliClass M t (pullbackSolution hV hI t c')) fun _ _ h12 =>
    Quot.sound (pullbackSolution_isGaugeEquivalent hV hI t h12)

lemma moduliPullback_moduliClass [Fact PullbackExistsUnique] [Fact PullbackPreservesSolutionsAndInvariants] [Fact LocalNotionsUnivIffAndRestrict] (hV : P.IsQuaternionicUnitary) {f : X → X'}
    {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} (hI : IsometricBundleMap M M' f Set.univ h) (t : GaugeFactor r s → ℝ)
    (c' : {c : Configuration 𝒜' r s V // M'.IsSolution t 0 c}) :
    moduliPullback hV hI t (moduliClass M' t c') = moduliClass M t (pullbackSolution hV hI t c') := rfl

end ModuliPullback
end MonopoleEquations
