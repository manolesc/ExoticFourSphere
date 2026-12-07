import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace EndpointRegularSolutions

theorem linearCombination_fin_zero (l : RealCoordinateSpace 0) (e : Fin 0 → ℂ → BoundedPolynomialMap) : linearCombination l e = 0 := by
  funext z; simp [linearCombination]

theorem eval_zero (v : MatterSpace) : BoundedPolynomialMap.eval (0 : BoundedPolynomialMap) v = 0 := by
  simp [BoundedPolynomialMap.eval]

theorem perturbedEquations_zero (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) :
    perturbedEquations t m 0 c z = fieldEquations t m c z := by
  simp [perturbedEquations, eval_zero]

theorem eventually_nhdsGT_forall_norm_lt {α : Type} [Norm α] {Q : α → Prop} (h : ∃ ε > 0, ∀ l : α, ‖l‖ < ε → Q l) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l : α, ‖l‖ < δ → Q l := by
  obtain ⟨ε, hε, hQ⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ l hl using hQ l (hl.trans hδ.2)

theorem exists_gauge_eq_seed_of_boundedWeightedSolution [Fact DefectVanishesAtEndpoint] [Fact ZeroDefectIsGaugeSeed] [Fact InterpolatedMetricFamilyProperties]
    (t₀ t' : ℝ) (ht0 : 1 ≤ t₀) (ht' : 2 < t') (y : Fin 4 → ℝ) (hg : AdmissibleExponentsAt 1 y) (R₁ : ℝ) (c : ℂ → FieldSpace)
    (hc : BoundedWeightedSolution t₀ t' 1 y R₁ 0 c) :
    ∃ g, IsSmoothUnitaryGauge puncturedPlane g ∧ (∀ z ∈ puncturedPlane, c z = planarGaugeAction hyperbolicPlaneProductMetric g hyperbolicProductSeed z) ∧ Tendsto g (cocompact ℂ) (𝓝 1) := by
  have hmz : warpedMetric 1 = hyperbolicPlaneProductMetric := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.1
  refine (Fact.out : ZeroDefectIsGaugeSeed) t₀ t' ht0 ht' y c hc.1.weightedConfiguration fun z hz => ⟨?_, ?_⟩
  · have := hc.1.perturbedEquations_eq_zero z hz
    rwa [perturbedEquations_zero, hmz] at this
  · exact (Fact.out : DefectVanishesAtEndpoint) t₀ t' ht0 ht' y c hg hc.1 z hz

theorem finiteRegularSolutionList_seed [Fact DefectVanishesAtEndpoint] [Fact ZeroDefectIsGaugeSeed] [Fact SeedStabilizerIsWeightedGauge] [Fact SeedHasTrivialWeightedKernel] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties]
    (t₀ t' : ℝ) (ht0 : 1 ≤ t₀) (ht' : 2 < t') (hg : AdmissibleExponentsAt 1 0) (R₁ : ℝ) :
    FiniteRegularSolutionList t₀ t' 1 0 R₁ 0 1 (fun _ => hyperbolicProductSeed) := by
  have hmz : warpedMetric 1 = hyperbolicPlaneProductMetric := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.1
  have hS := (Fact.out : SeedReferenceProperties)
  have hE1 := (Fact.out : SeedStabilizerIsWeightedGauge)
  refine ⟨fun _ => ⟨⟨hE1.1, fun z _ => ?_⟩, fun z _ => ?_⟩, fun _ => (Fact.out : SeedHasTrivialWeightedKernel) t₀ t' ht0 ht',
    fun i j _ => Subsingleton.elim i j, fun c' hc' => ⟨0, ?_⟩⟩
  · rw [perturbedEquations_zero, hmz]; exact (hS.2.2.2.2.1 t₀ t' z).1
  · have h3 : ‖basePointSpinor‖ ^ 2 = 3 := hS.2.2.1
    have h0 : 0 ≤ ‖basePointSpinor‖ := norm_nonneg _
    show ‖basePointSpinor‖ ≤ 2
    nlinarith
  · obtain ⟨g, hgG, hgc, hgl⟩ := exists_gauge_eq_seed_of_boundedWeightedSolution t₀ t' ht0 ht' 0 hg R₁ c' hc'
    exact ⟨g, hE1.2 c' g hc'.1.weightedConfiguration hgG hgc hgl, fun z hz => by rw [hmz]; exact hgc z hz⟩

theorem finiteRegularSolutionList_empty_of_exponent_eq_neg_half [Fact DefectVanishesAtEndpoint] [Fact ZeroDefectIsGaugeSeed] [Fact SeedOrbitExponentsNeHalf] [Fact InterpolatedMetricFamilyProperties]
    (t₀ t' : ℝ) (ht0 : 1 ≤ t₀) (ht' : 2 < t') (R₁ : ℝ) (y : Fin 4 → ℝ) (hg : AdmissibleExponentsAt 1 y)
    (hy : y 0 = -1 / 2 ∨ y 1 = -1 / 2) :
    FiniteRegularSolutionList t₀ t' 1 y R₁ 0 0 Fin.elim0 := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun c' hc' => ?_⟩
  exfalso
  obtain ⟨g, hgG, hgc, -⟩ := exists_gauge_eq_seed_of_boundedWeightedSolution t₀ t' ht0 ht' y hg R₁ c' hc'
  have := (Fact.out : SeedOrbitExponentsNeHalf) y c' g hc'.1.weightedConfiguration hgG hgc
  rcases hy with h | h
  · exact this.1 h
  · exact this.2 h

theorem parity_eq_of_finiteRegularSolutionList_zero (par : ℝ → (Fin 4 → ℝ) → ZMod 2) (R₀ : ℝ) (t₀ t' : ℝ)
    (h2 : ∀ τ y, AdmissibleExponentsAt τ y → ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
      (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ l : RealCoordinateSpace N, ‖l‖ < ε →
        ∀ m c, FiniteRegularSolutionList t₀ t' τ y R₁ (linearCombination l e) m c → par τ y = m)
    (τ : ℝ) (y : Fin 4 → ℝ) (hg : AdmissibleExponentsAt τ y) (m : ℕ) (c : Fin m → ℂ → FieldSpace)
    (hF : FiniteRegularSolutionList t₀ t' τ y R₀ 0 m c) : par τ y = m := by
  obtain ⟨ε, hε, h⟩ := h2 τ y hg R₀ le_rfl 0 0 Fin.elim0 (fun j => j.elim0)
  exact h 0 (by simpa using hε) m c (by rwa [linearCombination_fin_zero])

end EndpointRegularSolutions
open EndpointRegularSolutions

theorem existsPerturbationWithSolutionParity_holds [Fact ModTwoSolutionCountInvariant] [Fact SolutionExponentsBounded] [Fact ExponentTypesAndPathsAdmissible] [Fact RegularSolutionListReflectionInvariant] [Fact AdmissiblePerturbationOperations] [Fact DefectVanishesAtEndpoint]
    [Fact ZeroDefectIsGaugeSeed] [Fact SeedOrbitExponentsNeHalf] [Fact SeedStabilizerIsWeightedGauge] [Fact SeedHasTrivialWeightedKernel] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : ExistsPerturbationWithSolutionParity := by
  intro t₀ t' ht0 ht'
  obtain ⟨par, R₀m, hpath, h2, h3⟩ := (Fact.out : ModTwoSolutionCountInvariant) t₀ t' ht0 ht'
  obtain ⟨C, R₀f, -, hflux⟩ := (Fact.out : SolutionExponentsBounded) t₀ t' ht0 ht'
  obtain ⟨hY, hy00, -, hfin, hp00, hpends⟩ := (Fact.out : ExponentTypesAndPathsAdmissible)
  have hPA := (Fact.out : AdmissiblePerturbationOperations)
  have hpar00 : par 0 baseType = 1 := by
    obtain ⟨p, hpg, hpτ0, hpy0, hpτ1, hpy1⟩ := hp00
    have hg : AdmissibleExponentsAt 1 0 := by have := hpg.admissibleAt 1; rwa [hpτ1, hpy1] at this
    have := hpath p hpg
    rw [hpτ0, hpy0, hpτ1, hpy1] at this
    exact this.trans ((parity_eq_of_finiteRegularSolutionList_zero par R₀m t₀ t' h2 1 0 hg 1 _ (finiteRegularSolutionList_seed t₀ t' ht0 ht' hg R₀m)).trans Nat.cast_one)
  have hparE : ∀ y ∈ positiveClassTypes, negLastTwoCoords y = y → y ≠ baseType → par 0 y = 0 := by
    intro y hy hi hne
    obtain ⟨p, hpg, hpτ0, hpy0, hpτ1, hend⟩ := hpends y hy hi hne
    have hg : AdmissibleExponentsAt 1 (p.exponentsAt 1) := by have := hpg.admissibleAt 1; rwa [hpτ1] at this
    have := hpath p hpg
    rw [hpτ0, hpy0, hpτ1] at this
    exact this.trans ((parity_eq_of_finiteRegularSolutionList_zero par R₀m t₀ t' h2 1 (p.exponentsAt 1) hg 0 _
      (finiteRegularSolutionList_empty_of_exponent_eq_neg_half t₀ t' ht0 ht' R₀m _ hg hend)).trans Nat.cast_zero)
  set T := (hfin C).toFinset with hTdef
  have hmemT : ∀ y, y ∈ T ↔ y ∈ positiveClassTypes ∧ |y 2| ≤ C ∧ |y 3| ≤ C := fun y => by
    rw [hTdef, Set.Finite.mem_toFinset]; rfl
  have hiotaT : ∀ y ∈ positiveClassTypes, (negLastTwoCoords y ∈ T ↔ y ∈ T) := by
    intro y hy
    have h2' : negLastTwoCoords y 2 = -y 2 := by simp [negLastTwoCoords]
    have h3' : negLastTwoCoords y 3 = -y 3 := by simp [negLastTwoCoords]
    rw [hmemT, hmemT, h2', h3', abs_neg, abs_neg]
    exact ⟨fun h => ⟨hy, h.2⟩, fun h => ⟨(hY y hy).2.1, h.2⟩⟩
  refine ⟨max (max R₀m R₀f) 2, le_max_right _ _, fun R₁ hR₁ => ?_⟩
  have hRm : R₀m ≤ R₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR₁
  have hRf : R₀f ≤ R₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR₁
  have hR2 : (2 : ℝ) ≤ R₁ := le_trans (le_max_right _ _) hR₁
  obtain ⟨R₂, N, e, hpe, hl3⟩ := h3 0 T (fun y hy => (hY y ((hmemT y).1 hy).1).1) R₁ hRm
  refine ⟨R₂, N, e, hpe, fun ε hε => ?_⟩
  have hpt : ∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (reflectPolynomialMap (e j)) := fun j => (hPA.2.1 R₁ R₂ (e j) hR2 (hpe j)).2
  obtain ⟨εf, hεf, hf⟩ := hflux R₁ hRf R₂ N e hpe
  set S := insert baseType T
  have hSY : ∀ y ∈ S, y ∈ positiveClassTypes := by
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · exact h ▸ hy00
    · exact ((hmemT y).1 h).1
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ l : RealCoordinateSpace N, ‖l‖ < δ → ‖l‖ < ε ∧ ‖l‖ < εf) ∧ ∀ y ∈ S,
      (∀ l : RealCoordinateSpace N, ‖l‖ < δ → ∀ m c, FiniteRegularSolutionList t₀ t' 0 y R₁ (linearCombination l e) m c → par 0 y = m) ∧
      (∀ l : RealCoordinateSpace N, ‖l‖ < δ → ∀ m c, FiniteRegularSolutionList t₀ t' 0 (negLastTwoCoords y) R₁ (linearCombination l fun j => reflectPolynomialMap (e j)) m c →
        par 0 (negLastTwoCoords y) = m) := by
    refine (eventually_nhdsGT_forall_norm_lt ⟨min ε εf, lt_min hε hεf, fun l hl =>
      ⟨hl.trans_le (min_le_left _ _), hl.trans_le (min_le_right _ _)⟩⟩).and ?_
    rw [Filter.eventually_all_finset]
    intro y hy
    have hyY := hSY y hy
    exact (eventually_nhdsGT_forall_norm_lt (h2 0 y (hY y hyY).1 R₁ hRm R₂ N e hpe)).and
      (eventually_nhdsGT_forall_norm_lt (h2 0 (negLastTwoCoords y) (hY _ (hY y hyY).2.1).1 R₁ hRm R₂ N _ hpt))
  obtain ⟨δ, ⟨hδe, hδS⟩, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨l, hl, hFT⟩ := hl3 δ hδpos
  have hex : ∀ y, ∃ p : Σ m, (Fin m → ℂ → FieldSpace),
      (y ∈ positiveClassTypes → FiniteRegularSolutionList t₀ t' 0 y R₁ (linearCombination l e) p.1 p.2) ∧ (y ∉ T → p.1 = 0) := by
    intro y
    by_cases hyT : y ∈ T
    · obtain ⟨m, c, h⟩ := hFT y hyT
      exact ⟨⟨m, c⟩, fun _ => h, fun h' => (h' hyT).elim⟩
    · refine ⟨⟨0, Fin.elim0⟩, fun hyY => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun c' hc' => ?_⟩, fun _ => rfl⟩
      exfalso
      obtain ⟨hb2, hb3⟩ := hf 0 y l c' (hY y hyY).1 (hδe l hl).2 hc'
      exact hyT ((hmemT y).2 ⟨hyY, hb2, hb3⟩)
  choose F hF using hex
  have hpar : ∀ y ∈ S, par 0 y = (F y).1 := fun y hy =>
    (hδS y hy).1 l hl _ _ ((hF y).1 (hSY y hy))
  refine ⟨l, (hδe l hl).1, fun y => (F y).1, fun y => (F y).2, fun y hy => (hF y).1 hy, ?_, ?_, ?_, ?_⟩
  · show Odd (F baseType).1
    rw [← ZMod.natCast_eq_one_iff_odd, ← hpar baseType (Finset.mem_insert_self _ _), hpar00]
  · intro y hy hi hne
    show Even (F y).1
    by_cases hyT : y ∈ T
    · rw [← ZMod.natCast_eq_zero_iff_even, ← hpar y (Finset.mem_insert_of_mem hyT), hparE y hy hi hne]
    · rw [(hF y).2 hyT]; exact ⟨0, rfl⟩
  · intro y hy
    show (F (negLastTwoCoords y)).1 % 2 = (F y).1 % 2
    by_cases hyT : y ∈ T
    · have hiT := (hiotaT y hy).2 hyT
      have h1 := hpar (negLastTwoCoords y) (Finset.mem_insert_of_mem hiT)
      have hτ := (Fact.out : RegularSolutionListReflectionInvariant) 0 ⟨le_rfl, zero_le_one⟩ t₀ t' y R₁ (linearCombination l e) _ _ (by linarith)
        ((hF y).1 hy)
      rw [(hPA.2.2 N e l).2] at hτ
      have h2' := (hδS y (Finset.mem_insert_of_mem hyT)).2 l hl _ _ hτ
      exact (ZMod.natCast_eq_natCast_iff' _ _ 2).1 (h1.symm.trans h2')
    · have hiT : negLastTwoCoords y ∉ T := fun h => hyT ((hiotaT y hy).1 h)
      rw [(hF y).2 hyT, (hF _).2 hiT]
  · refine (hfin C).subset fun y hy => ?_
    obtain ⟨hyY, hm⟩ := hy
    by_contra hc
    exact hm ((hF y).2 fun h => hc ((hmemT y).1 h))

instance instFactSolutionTypesEmpty
    [Fact ModTwoSolutionCountInvariant] [Fact SolutionExponentsBounded] [Fact ExponentTypesAndPathsAdmissible] [Fact RegularSolutionListReflectionInvariant] [Fact AdmissiblePerturbationOperations] [Fact DefectVanishesAtEndpoint]
    [Fact ZeroDefectIsGaugeSeed] [Fact SeedOrbitExponentsNeHalf] [Fact SeedStabilizerIsWeightedGauge] [Fact SeedHasTrivialWeightedKernel] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : Fact ExistsPerturbationWithSolutionParity :=
  ⟨existsPerturbationWithSolutionParity_holds⟩

end MonopoleEquations
