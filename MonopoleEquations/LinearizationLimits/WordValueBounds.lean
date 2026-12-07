import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueBounds

theorem norm_orthogonalSumMk_zero {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (u : W) :
    ‖orthogonalSumMk u (0 : W')‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]; simp [orthogonalSumMk]

theorem isNormBoundedBy_mono {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W : Type}
    [NormedAddCommGroup W] {u : 𝒜.LocalFamily W} {C C' : ℝ} (h : 𝒜.IsNormBoundedBy u C) (hC : C ≤ C') : 𝒜.IsNormBoundedBy u C' :=
  fun a x hx => (h a x hx).trans hC

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem norm_bilinear_apply_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Q : W →L[ℝ] W →L[ℝ] W)
    {u v : W} {C1 C2 : ℝ} (hu : ‖u‖ ≤ C1) (hv : ‖v‖ ≤ C2) : ‖Q u v‖ ≤ ‖Q‖ * C1 * C2 :=
  (Q.le_opNorm₂ u v).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg Q)) hv
    (norm_nonneg _) (mul_nonneg (norm_nonneg Q) ((norm_nonneg u).trans hu)))

def IsAdmissibleConfiguration (M : ℝ → CompatibleMetric B) (b : ℝ) (t : ℝ) (B' : B.EquivalentOffFinite) (c : Configuration 𝒜 r s V) : Prop :=
  t ∈ Icc (-1 : ℝ) 2 ∧ (B'.metric M t).IsSmoothConfigurationSection c ∧ 𝒜.IsNormBoundedBy c.matterField b ∧ 𝒜.IsNormBoundedBy ((M t).localSelfDualCurvature c.potential) b

def BoundsWordValueAndSource (M : ℝ → CompatibleMetric B) (b m : ℝ) (w : OperatorWord 𝒜 r s V) (C : ℝ) : Prop :=
  ∀ t B' c, IsAdmissibleConfiguration M b t B' c →
    𝒜.IsNormBoundedBy ((B'.metric M t).wordValue m c w) C ∧ 𝒜.IsNormBoundedBy (w.sourceTerm P ((B'.metric M t).wordValue m c)) C

theorem boundsWordValueAndSource_mono {M : ℝ → CompatibleMetric B} {b m : ℝ} {w : OperatorWord 𝒜 r s V} {C C' : ℝ} (h : BoundsWordValueAndSource M b m w C)
    (hC : C ≤ C') : BoundsWordValueAndSource M b m w C' := fun t B' c hc =>
  ⟨isNormBoundedBy_mono (h t B' c hc).1 hC, isNormBoundedBy_mono (h t B' c hc).2 hC⟩

theorem isNormBoundedBy_wordValue_of_sourceTerm [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} {b m : ℝ} (hB : IsLargeShift M b m)
    {w : OperatorWord 𝒜 r s V} (hw : w.IsAdmissible B) {t : ℝ} {B' : B.EquivalentOffFinite} {c : Configuration 𝒜 r s V} (hc : IsAdmissibleConfiguration M b t B' c)
    (hne : (B'.metric M t).wordValue m c w = (B'.metric M t).shiftedCompositeOperatorInverse m c.potential (w.sourceTerm P ((B'.metric M t).wordValue m c)))
    {K : ℝ} (hK : 𝒜.IsNormBoundedBy (w.sourceTerm P ((B'.metric M t).wordValue m c)) K) : 𝒜.IsNormBoundedBy ((B'.metric M t).wordValue m c w) K := by
  have hw' : w.IsAdmissible B'.1 := (((Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M 0) hP).2.1 w hw).1 B'.1 B'.2.1
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hB.1
  have hsm := (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP m c hm0 hc.2.1).1 w hw').2.1
  rw [hne]
  exact hB.2 t hc.1 B' c.potential hc.2.1.1.isConnection hc.2.2.2 _ K hsm hK

theorem exists_boundsWordValueAndSource_subwords [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} {b m : ℝ} (hB : IsLargeShift M b m) :
    ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∃ C, 0 ≤ C ∧ ∀ w' ∈ w.subwords, BoundsWordValueAndSource M b m w' C := by
  have hO := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M 0) hP
  intro w
  induction w with
  | field =>
    intro _
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_singleton] at hw'
    subst hw'
    intro t B' c hc
    refine ⟨fun a x hx => ?_, fun a x hx => ?_⟩
    · show ‖orthogonalSumMk (c.matterField a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))‖ ≤ max b 0
      rw [norm_orthogonalSumMk_zero]; exact (hc.2.2.1 a x hx).trans (le_max_left _ _)
    · show ‖(0 : DeformationDomainFiber r s V)‖ ≤ max b 0
      simp
  | applyMap o w₁ ih =>
    intro hw
    obtain ⟨C1, hC1, hg⟩ := ih hw.2
    have hw1 := hg w₁ (hO.2.2.1 w₁)
    obtain ⟨-, -, ⟨L, Co, -, hLe, hLb⟩, -⟩ := hO.1 o hw.1
    have hK : BoundsWordValueAndSource M b m (.applyMap o w₁) (max Co 0 * C1) := by
      intro t B' c hc
      have hv := (hw1 t B' c hc).1
      have hs : 𝒜.IsNormBoundedBy ((OperatorWord.applyMap o w₁ : OperatorWord 𝒜 r s V).sourceTerm P ((B'.metric M t).wordValue m c)) (max Co 0 * C1) := by
        intro a x hx
        show ‖o.apply P a x ((B'.metric M t).wordValue m c w₁ a x)‖ ≤ max Co 0 * C1
        rw [← hLe]
        exact ((L a x).le_opNorm _).trans (mul_le_mul ((hLb a x hx).trans (le_max_left _ _))
          (hv a x hx) (norm_nonneg _) (le_max_right _ _))
      exact ⟨isNormBoundedBy_wordValue_of_sourceTerm hP hB hw hc rfl hs, hs⟩
    refine ⟨max C1 (max Co 0 * C1), hC1.trans (le_max_left _ _), ?_⟩
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_cons] at hw'
    rcases hw' with rfl | h
    · exact boundsWordValueAndSource_mono hK (le_max_right _ _)
    · exact boundsWordValueAndSource_mono (hg w' h) (le_max_left _ _)
  | momentMap w₁ w₂ ih₁ ih₂ =>
    intro hw
    obtain ⟨C1, hC1, hg1⟩ := ih₁ hw.1
    obtain ⟨C2, hC2, hg2⟩ := ih₂ hw.2
    have hw1 := hg1 w₁ (hO.2.2.1 w₁)
    have hw2 := hg2 w₂ (hO.2.2.1 w₂)
    obtain ⟨Q₁, Q₂, hQ, -⟩ := hO.2.2.2.2.2.1
    have hK : BoundsWordValueAndSource M b m (.momentMap w₁ w₂) (‖Q₁‖ * C1 * C2) := by
      intro t B' c hc
      have hv1 := (hw1 t B' c hc).1
      have hv2 := (hw2 t B' c hc).1
      have hs : 𝒜.IsNormBoundedBy ((OperatorWord.momentMap w₁ w₂ : OperatorWord 𝒜 r s V).sourceTerm P ((B'.metric M t).wordValue m c)) (‖Q₁‖ * C1 * C2) := by
        intro a x hx
        show ‖orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 ((B'.metric M t).wordValue m c w₁ a x).fst
          ((B'.metric M t).wordValue m c w₂ a x).fst))‖ ≤ _
        rw [← (hQ _ _).1]
        exact norm_bilinear_apply_le Q₁ (hv1 a x hx) (hv2 a x hx)
      exact ⟨isNormBoundedBy_wordValue_of_sourceTerm hP hB hw hc rfl hs, hs⟩
    refine ⟨max (max C1 C2) (‖Q₁‖ * C1 * C2), (hC1.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_cons, List.mem_append] at hw'
    rcases hw' with rfl | h | h
    · exact boundsWordValueAndSource_mono hK (le_max_right _ _)
    · exact boundsWordValueAndSource_mono (hg1 w' h) ((le_max_left _ _).trans (le_max_left _ _))
    · exact boundsWordValueAndSource_mono (hg2 w' h) ((le_max_right _ _).trans (le_max_left _ _))
  | action w₁ w₂ ih₁ ih₂ =>
    intro hw
    obtain ⟨C1, hC1, hg1⟩ := ih₁ hw.1
    obtain ⟨C2, hC2, hg2⟩ := ih₂ hw.2
    have hw1 := hg1 w₁ (hO.2.2.1 w₁)
    have hw2 := hg2 w₂ (hO.2.2.1 w₂)
    obtain ⟨Q₁, Q₂, hQ, -⟩ := hO.2.2.2.2.2.1
    have hK : BoundsWordValueAndSource M b m (.action w₁ w₂) (‖Q₂‖ * C1 * C2) := by
      intro t B' c hc
      have hv1 := (hw1 t B' c hc).1
      have hv2 := (hw2 t B' c hc).1
      have hs : 𝒜.IsNormBoundedBy ((OperatorWord.action w₁ w₂ : OperatorWord 𝒜 r s V).sourceTerm P ((B'.metric M t).wordValue m c)) (‖Q₂‖ * C1 * C2) := by
        intro a x hx
        show ‖orthogonalSumMk (P.infinitesimalAction ((B'.metric M t).wordValue m c w₁ a x).snd.fst
          ((B'.metric M t).wordValue m c w₂ a x).fst) 0‖ ≤ _
        rw [← (hQ _ _).2]
        exact norm_bilinear_apply_le Q₂ (hv1 a x hx) (hv2 a x hx)
      exact ⟨isNormBoundedBy_wordValue_of_sourceTerm hP hB hw hc rfl hs, hs⟩
    refine ⟨max (max C1 C2) (‖Q₂‖ * C1 * C2), (hC1.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_cons, List.mem_append] at hw'
    rcases hw' with rfl | h | h
    · exact boundsWordValueAndSource_mono hK (le_max_right _ _)
    · exact boundsWordValueAndSource_mono (hg1 w' h) ((le_max_left _ _).trans (le_max_left _ _))
    · exact boundsWordValueAndSource_mono (hg2 w' h) ((le_max_right _ _).trans (le_max_left _ _))
  | constant k =>
    intro hw
    refine ⟨‖(orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr k)) 0) : DeformationDomainFiber r s V)‖, norm_nonneg _, ?_⟩
    intro w' hw'
    simp only [OperatorWord.subwords, List.mem_singleton] at hw'
    subst hw'
    intro t B' c hc
    have hs : 𝒜.IsNormBoundedBy ((OperatorWord.constant k : OperatorWord 𝒜 r s V).sourceTerm P ((B'.metric M t).wordValue m c))
        ‖(orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr k)) 0) : DeformationDomainFiber r s V)‖ := fun a x _ => le_rfl
    exact ⟨isNormBoundedBy_wordValue_of_sourceTerm hP hB hw hc rfl hs, hs⟩

end WordValueBounds

open WordValueBounds in
theorem wordValuesUniformlyBounded_of_sections [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] : WordValuesUniformlyBounded := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM b m hB w hw
  obtain ⟨C, -, hC⟩ := exists_boundsWordValueAndSource_subwords hP hB w hw
  exact ⟨C, fun t ht B' c hc hΦ hF w' hw' => hC w' hw' t B' c ⟨ht, hc, hΦ, hF⟩⟩

instance instFactWordValuesBounded [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] : Fact WordValuesUniformlyBounded := ⟨wordValuesUniformlyBounded_of_sections⟩

end MonopoleEquations
