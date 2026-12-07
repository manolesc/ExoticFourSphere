import MonopoleEquations.ThinTubeGluing.SolutionCount
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeEquivalenceRelations

theorem admissiblePerturbation_mono_outerRadius {R₁ R₂ R₂' α : ℝ} {e : ℂ → BoundedPolynomialMap} (h : AdmissiblePerturbation R₁ R₂ α e) (hR : R₂ ≤ R₂') :
    AdmissiblePerturbation R₁ R₂' α e :=
  ⟨h.contDiff, fun z hz => h.eq_zero_of_norm_le_or_ge z (hz.imp id (fun h' => hR.trans h')), h.isEquivariant, h.eq_conj_rotation⟩

theorem gaugeEquivalent_trans [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties] {a b c : ℂ → FieldSpace} (ha : ContDiff ℝ ∞ a)
    (hab : GaugeEquivalent a b) (hbc : GaugeEquivalent b c) : GaugeEquivalent a c := by
  obtain ⟨g, hg, rfl⟩ := hab
  obtain ⟨g', hg', rfl⟩ := hbc
  have hGF := (Fact.out : GaugeActionCoordFormulas) branchedCoverMetric Set.univ (Fact.out : BranchedCoverMetricProperties).1 g' hg' a ha.contDiffOn
  refine ⟨g' * g, ⟨hg'.contDiffOn.mul hg.contDiffOn, fun z hz => mul_mem (hg'.mem_unitary z hz) (hg.mem_unitary z hz)⟩, ?_⟩
  funext z
  exact (hGF.2.1 g hg z (Set.mem_univ z)).symm

theorem weightedGaugeEquivalent_symm [Fact WeightedGaugeGroupAction] {y : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} (hc : WeightedConfiguration 0 y c)
    (h : WeightedGaugeEquivalent 0 y c c') : WeightedGaugeEquivalent 0 y c' c := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : WeightedGaugeGroupAction) 0 ⟨le_refl _, zero_le_one⟩ y
  exact ((h8 c hc).2.2.2.2 c' h).2.1

theorem weightedGaugeEquivalent_trans [Fact WeightedGaugeGroupAction] {y : Fin 4 → ℝ} {c c' c'' : ℂ → FieldSpace} (hc : WeightedConfiguration 0 y c)
    (h : WeightedGaugeEquivalent 0 y c c') (h' : WeightedGaugeEquivalent 0 y c' c'') : WeightedGaugeEquivalent 0 y c c'' := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : WeightedGaugeGroupAction) 0 ⟨le_refl _, zero_le_one⟩ y
  exact ((h8 c hc).2.2.2.2 c' h).2.2 c'' h'

theorem card_subtype_sigma_fin_eq_sum_filter (F : Finset (Fin 4 → ℝ)) (m : (Fin 4 → ℝ) → ℕ) (Re : (Fin 4 → ℝ) → Prop)
    [DecidablePred Re] :
    Nat.card {i : (Σ y : F, Fin (m y.1)) // Re i.1.1} = ∑ y ∈ F.filter Re, m y := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma,
    Finset.sum_filter]
  rw [← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

end GaugeEquivalenceRelations
open GaugeEquivalenceRelations

theorem existsModelSolutionList_holds [Fact ExistsPerturbationWithSolutionParity] [Fact UPlaneSolutionNormalForm] [Fact ExponentTypeGaugeInvariant] [Fact ModelSolutionsNormalizable] [Fact SumOddOfInvolutionParity]
    [Fact WeightedGaugeGroupAction] [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties] : ExistsModelSolutionList := by
  classical
  obtain ⟨R0E, hR0E, hE⟩ := (Fact.out : ExistsPerturbationWithSolutionParity) 1 3 le_rfl (by norm_num)
  obtain ⟨δ₀, hδ₀, R0T, hR0T, hT⟩ := (Fact.out : UPlaneSolutionNormalForm) 1 3 le_rfl (by norm_num)
  obtain ⟨R0Z, hR0Z, hZ⟩ := (Fact.out : ModelSolutionsNormalizable)
  refine ⟨δ₀, hδ₀, max R0E (max R0T R0Z), le_trans hR0E (le_max_left _ _), fun R₁ hR₁ => ?_⟩
  have h1E : R0E ≤ R₁ := le_trans (le_max_left _ _) hR₁
  have h1T : R0T ≤ R₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR₁
  have h1Z : R0Z ≤ R₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR₁
  obtain ⟨R₂, N, e, hpert, hl⟩ := hE R₁ h1E
  have hpert' : ∀ j, AdmissiblePerturbation R₁ (max R₁ R₂) (-Real.pi) (e j) :=
    fun j => admissiblePerturbation_mono_outerRadius (hpert j) (le_max_right _ _)
  refine ⟨max R₁ R₂, le_max_left _ _, N, e, hpert', fun ε hε => ?_⟩
  obtain ⟨εT, hεT, hT'⟩ := hT R₁ h1T (max R₁ R₂) N e hpert'
  obtain ⟨εZ, hεZ, hZ'⟩ := hZ R₁ h1Z (max R₁ R₂) (le_max_left _ _) N e hpert'
  obtain ⟨l, hl', m, c, hreg, hodd, hev, hpar, hfin⟩ :=
    hl (min ε (min εT εZ)) (lt_min hε (lt_min hεT hεZ))
  refine ⟨l, lt_of_lt_of_le hl' (min_le_left _ _), fun δ hδ => ?_⟩
  have hlT : ‖l‖ < εT := lt_of_lt_of_le hl' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hlZ : ‖l‖ < εZ := lt_of_lt_of_le hl' (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨F, hmemF⟩ : ∃ F : Finset (Fin 4 → ℝ), ∀ y, y ∈ F ↔ y ∈ positiveClassTypes ∧ m y ≠ 0 :=
    ⟨hfin.toFinset, fun y => by rw [Set.Finite.mem_toFinset]; rfl⟩
  have hY : ∀ i : (Σ y : F, Fin (m y.1)), i.1.1 ∈ positiveClassTypes := fun i => ((hmemF _).1 i.1.2).1
  have hR' : ∀ i : (Σ y : F, Fin (m y.1)), ∃ R', ∀ R ≥ R', ∃ c' zU, WeightedGaugeEquivalent 0 i.1.1 (c i.1.1 i.2) c' ∧
      WeightedConfiguration 0 i.1.1 c' ∧ IsBranchedExtension i.1.1 c' zU ∧ IsNormalizedModelSolution R₁ (max R₁ R₂) (linearCombination l e) i.1.1 δ R zU ∧ DecaysToSeed c' :=
    fun i => hZ' l hlZ i.1.1 (hY i) (c i.1.1 i.2) ((hreg _ (hY i)).boundedWeightedSolution i.2) ((hreg _ (hY i)).regular i.2)
      δ hδ
  choose R' hR' using hR'
  have hRc : ∀ i, R' i ≤ ∑ j, |R' j| := fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |R' j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hcz := fun i => hR' i _ (hRc i)
  choose c' z hcz using hcz
  refine ⟨∑ j, |R' j|, (Σ y : F, Fin (m y.1)), inferInstance, fun i => i.1.1, z, c', ?_⟩
  refine ⟨fun i => ⟨(hcz i).2.2.2.1, (hcz i).2.1, (hcz i).2.2.1, (hcz i).2.2.2.2⟩, ?_, ?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, k⟩ ⟨⟨y', hy'⟩, k'⟩ hU
    have hYy := ((hmemF y).1 hy).1
    have hYy' := ((hmemF y').1 hy').1
    obtain ⟨rfl, hW⟩ := ((Fact.out : ExponentTypeGaugeInvariant) y hYy y' hYy' (c' ⟨⟨y, hy⟩, k⟩) (c' ⟨⟨y', hy'⟩, k'⟩)
      (z ⟨⟨y, hy⟩, k⟩) (z ⟨⟨y', hy'⟩, k'⟩) (hcz ⟨⟨y, hy⟩, k⟩).2.1
      (hcz ⟨⟨y', hy'⟩, k'⟩).2.1 (hcz ⟨⟨y, hy⟩, k⟩).2.2.1 (hcz ⟨⟨y', hy'⟩, k'⟩).2.2.1).1 hU
    have hs := (hreg y hYy).boundedWeightedSolution k
    have hck : WeightedConfiguration 0 y (c y k) := hs.1.weightedConfiguration
    have hck' : WeightedConfiguration 0 y (c y k') := ((hreg y hYy).boundedWeightedSolution k').1.weightedConfiguration
    have h1 := weightedGaugeEquivalent_trans hck (hcz ⟨⟨y, hy⟩, k⟩).1 hW
    have h2 := weightedGaugeEquivalent_symm hck' (hcz ⟨⟨y, hy'⟩, k'⟩).1
    have h3 := weightedGaugeEquivalent_trans hck h1 h2
    have := (hreg y hYy).eq_of_weightedGaugeEquivalent k k' h3
    subst this
    rfl
  · intro h' z' hU hC
    obtain ⟨y, hy, cc, cU', hN, hX, hUE⟩ := hT' l hlT δ₀ le_rfl h' z' hU hC
    obtain ⟨k, hk⟩ := (hreg y hy).exists_weightedGaugeEquivalent cc hN
    have hyF : y ∈ F := (hmemF y).2 ⟨hy, (Fin.pos k).ne'⟩
    have hck : WeightedConfiguration 0 y (c y k) := ((hreg y hy).boundedWeightedSolution k).1.weightedConfiguration
    have hW : WeightedGaugeEquivalent 0 y (c' ⟨⟨y, hyF⟩, k⟩) cc :=
      weightedGaugeEquivalent_trans (hcz ⟨⟨y, hyF⟩, k⟩).2.1 (weightedGaugeEquivalent_symm hck (hcz ⟨⟨y, hyF⟩, k⟩).1) hk
    have hU1 := ((Fact.out : ExponentTypeGaugeInvariant) y hy y hy (c' ⟨⟨y, hyF⟩, k⟩) cc (z ⟨⟨y, hyF⟩, k⟩) cU'
      (hcz ⟨⟨y, hyF⟩, k⟩).2.1 hN.1.weightedConfiguration
      (hcz ⟨⟨y, hyF⟩, k⟩).2.2.1 hX).2 ⟨rfl, hW⟩
    exact ⟨⟨⟨y, hyF⟩, k⟩, gaugeEquivalent_trans (hcz ⟨⟨y, hyF⟩, k⟩).2.2.1.1 hU1 hUE⟩
  · intro Re h00 hRe
    have := (Fact.out : SumOddOfInvolutionParity) m F (F.filter Re) Re hmemF (fun y => by simp [Finset.mem_filter])
      hodd hev hpar h00 hRe
    show Odd (Nat.card {i : (Σ y : F, Fin (m y.1)) // Re i.1.1})
    rwa [card_subtype_sigma_fin_eq_sum_filter]

instance instFactExistsModelSolutionList
    [Fact ExistsPerturbationWithSolutionParity] [Fact UPlaneSolutionNormalForm] [Fact ExponentTypeGaugeInvariant] [Fact ModelSolutionsNormalizable] [Fact SumOddOfInvolutionParity]
    [Fact WeightedGaugeGroupAction] [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties] : Fact ExistsModelSolutionList := ⟨existsModelSolutionList_holds⟩

end MonopoleEquations
