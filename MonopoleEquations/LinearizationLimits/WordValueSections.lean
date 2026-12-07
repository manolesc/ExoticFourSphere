import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueGaugeNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem orthogonalSumMk_zero_zero : (orthogonalSumMk (0 : V) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) : DeformationDomainFiber r s V) = 0 := rfl

theorem shiftedCompositeOperatorInverse_spec [Fact ShiftedInverseCharacterization] (hP : P.IsQuaternionicUnitary) {m : ℝ} {c : Configuration 𝒜 r s V} (hm : 0 < m)
    (hc : M.IsSmoothConfigurationSection c) {f : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hf : B.positiveFieldCocycle.IsSmoothSection f) :
    M.shiftedCompositeOperatorInverse m c.potential f ∈ B.positiveFieldCocycle.smoothSections ∧ M.IsShiftedCompositeOperatorSolution m c.potential f (M.shiftedCompositeOperatorInverse m c.potential f) ∧
      ∀ c' : Configuration 𝒜 r s V, 𝒜.EqOnTargets c'.potential c.potential → M.shiftedCompositeOperatorInverse m c'.potential f = M.shiftedCompositeOperatorInverse m c.potential f := by
  have G := ((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 B M hP m c.potential hm hc.1.isConnection).2 f hf
  exact ⟨G.1.1, G.1, fun c' hA => G.2.1 c'.potential f hA (fun _ _ _ => rfl)⟩

theorem wordValue_spec [Fact ShiftedInverseCharacterization] [Fact SourcesAreSmoothSections] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) {m : ℝ} {c : Configuration 𝒜 r s V}
    (hm : 0 < m) (hc : M.IsSmoothConfigurationSection c) : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
    M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections ∧ B.positiveFieldCocycle.IsSmoothSection (w.sourceTerm P (M.wordValue m c)) ∧
    (w ≠ .field → M.wordValue m c w = M.shiftedCompositeOperatorInverse m c.potential (w.sourceTerm P (M.wordValue m c)) ∧
      M.IsShiftedCompositeOperatorSolution m c.potential (w.sourceTerm P (M.wordValue m c)) (M.wordValue m c w)) ∧
    ∀ c', M.IsSmoothConfigurationSection c' → 𝒜.EqOnTargets c'.potential c.potential → 𝒜.EqOnTargets c'.matterField c.matterField → M.wordValue m c' w = M.wordValue m c w := by
  have O := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B M hP
  have hCA : HasSmoothSectionCalculus := Fact.out (p := HasSmoothSectionCalculus)
  have CA := hCA M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have step : ∀ (w : OperatorWord 𝒜 r s V), w ≠ .field → B.positiveFieldCocycle.IsSmoothSection (w.sourceTerm P (M.wordValue m c)) →
      M.wordValue m c w = M.shiftedCompositeOperatorInverse m c.potential (w.sourceTerm P (M.wordValue m c)) →
      (∀ c', M.IsSmoothConfigurationSection c' → 𝒜.EqOnTargets c'.potential c.potential → 𝒜.EqOnTargets c'.matterField c.matterField →
        M.wordValue m c' w = M.shiftedCompositeOperatorInverse m c'.potential (w.sourceTerm P (M.wordValue m c))) →
      M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections ∧ B.positiveFieldCocycle.IsSmoothSection (w.sourceTerm P (M.wordValue m c)) ∧
      (w ≠ .field → M.wordValue m c w = M.shiftedCompositeOperatorInverse m c.potential (w.sourceTerm P (M.wordValue m c)) ∧
        M.IsShiftedCompositeOperatorSolution m c.potential (w.sourceTerm P (M.wordValue m c)) (M.wordValue m c w)) ∧
      ∀ c', M.IsSmoothConfigurationSection c' → 𝒜.EqOnTargets c'.potential c.potential → 𝒜.EqOnTargets c'.matterField c.matterField → M.wordValue m c' w = M.wordValue m c w := by
    intro w _ hf hv hv'
    have G := shiftedCompositeOperatorInverse_spec M hP hm hc hf
    refine ⟨hv ▸ G.1, hf, fun _ => ⟨hv, hv ▸ G.2.1⟩, fun c' hc' hA hΦ => ?_⟩
    rw [hv' c' hc' hA hΦ, hv]
    exact G.2.2 c' hA
  intro w
  induction w with
  | field =>
    intro _
    have hs : B.positiveFieldCocycle.IsSmoothSection (fun a x => orthogonalSumMk (c.matterField a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) :=
      (hCA M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_pair hc.2.1
        (hCA M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.positiveActionCocycle).isSmoothSection_zero
    refine ⟨⟨hs, fun a x hx => ?_⟩, CA.isSmoothSection_zero, fun h => absurd rfl h, fun c' hc' _ hΦ => ?_⟩
    · show orthogonalSumMk (c.matterField a x) 0 = 0
      rw [hc.2.2 a x hx]; rfl
    · funext a x
      show orthogonalSumMk (c'.matterField a x) 0 = orthogonalSumMk (c.matterField a x) 0
      by_cases hx : x ∈ 𝒜.chartTarget a
      · rw [hΦ a hx]
      · rw [hc'.2.2 a x hx, hc.2.2 a x hx]
  | applyMap o w ih =>
    intro hw
    have hv := (ih hw.2).1
    refine step _ (by simp) ((O.1 o hw.1).2.1 _ hv.1) rfl fun c' hc' hA hΦ => ?_
    show M.shiftedCompositeOperatorInverse m c'.potential (fun a x => o.apply P a x (M.wordValue m c' w a x)) = _
    rw [(ih hw.2).2.2.2 c' hc' hA hΦ]; rfl
  | momentMap w w' ih ih' =>
    intro hw
    refine step _ (by simp) ((O.2.2.2.1 _ _ (ih hw.1).1.1 (ih' hw.2).1.1).1) rfl
      fun c' hc' hA hΦ => ?_
    show M.shiftedCompositeOperatorInverse m c'.potential (fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (M.wordValue m c' w a x).fst
      (M.wordValue m c' w' a x).fst))) = _
    rw [(ih hw.1).2.2.2 c' hc' hA hΦ, (ih' hw.2).2.2.2 c' hc' hA hΦ]; rfl
  | action w w' ih ih' =>
    intro hw
    refine step _ (by simp) ((O.2.2.2.1 _ _ (ih hw.1).1.1 (ih' hw.2).1.1).2) rfl
      fun c' hc' hA hΦ => ?_
    show M.shiftedCompositeOperatorInverse m c'.potential (fun a x => orthogonalSumMk (P.infinitesimalAction (M.wordValue m c' w a x).snd.fst
      (M.wordValue m c' w' a x).fst) 0) = _
    rw [(ih hw.1).2.2.2 c' hc' hA hΦ, (ih' hw.2).2.2.2 c' hc' hA hΦ]; rfl
  | constant b =>
    intro _
    exact step _ (by simp) (O.2.2.2.2.1 b) rfl fun c' _ _ _ => rfl

end WordValueGaugeNaturality

theorem wordValuesAreSections_holds [Fact ShiftedInverseCharacterization] [Fact SourcesAreSmoothSections] [Fact HasSmoothSectionCalculus] : WordValuesAreSections := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP m c hm hc
  refine ⟨WordValueGaugeNaturality.wordValue_spec M hP hm hc, fun p hpm hp γ => ?_⟩
  have e : p.wordCombination M c γ = ∑ i, γ i • M.wordValue p.shift c (p.word i) := by
    funext a x; simp [ThickeningChoice.wordCombination, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [hpm]
  exact (WordValueGaugeNaturality.wordValue_spec M hP hm hc (p.word i) (hp.2.1 i)).1

instance instFactWordValuesAreSections [Fact ShiftedInverseCharacterization] [Fact SourcesAreSmoothSections] [Fact HasSmoothSectionCalculus] :
    Fact WordValuesAreSections := ⟨wordValuesAreSections_holds⟩

end MonopoleEquations
